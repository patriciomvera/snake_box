import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s23455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457383) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (node (lf 1646789) (lf 6051252709085342334988) (lf 1646789) (lf 1646789)) (lf 2056363)) (node (node (lf 9597722763) (lf 1135001673023848492) (lf 9597722763) (lf 9597722763)) (node (lf 16040468623) (lf 9372081014206750490710) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297806) (lf 6493974572352735019030) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056419)) (node (node (lf 10268876947) (lf 1106004) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930791) (lf 1022424877485293588) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 972881979022753848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852565098911132447113276)) (node (node (lf 12684894357) (lf 16107421808) (lf 12684894357) (lf 12684894357)) (node (lf 2089151) (lf 1022435874480783408) (lf 2089151) (lf 2089151)) (lf 1144036915261587614) (lf 3522861))) (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 9298140900131284402234) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 8191345237617185357836) (lf 13893197963) (lf 13893197963)) (lf 16175177933)) (node (node (lf 13758734477) (lf 1026919680013271092) (lf 13758734477) (lf 13758734477)) (node (lf 16174686381) (lf 139653412798566) (lf 16174686381) (lf 16174686381)) (node (lf 941365585509941392) (lf 7674728322658879438870) (lf 941365585509941392) (lf 941365585509941392)) (lf 7852564533)) (node (node (lf 7896026202252887867526) (lf 1080983766262743130) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511308765289750364184) (lf 1022438071759241238) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 51133398212635) (lf 8117450202418946539582) (lf 51133398212635) (lf 51133398212635)) (lf 8523849849)) (node (node (lf 88521357582479) (lf 837764094328520748) (lf 88521357582479) (lf 88521357582479)) (node (lf 12752224432) (lf 1022421581634715708) (lf 12752224432) (lf 12752224432)) (lf 13208400242012121219142) (lf 3473723))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 136353133035596) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 7674521155976508391444) (lf 112713566560397) (lf 112713566560397)) (lf 16175194343)) (node (node (lf 5435957261) (lf 102263507550266) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 1022407284762116108) (lf 12282405043) (lf 12282405043)) (node (lf 51132995624981) (lf 7674584212968361459744) (lf 51132995624981) (lf 51132995624981)) (lf 7986798679)) (node (node (lf 14563877015) (lf 1080989263820882020) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 1022424878290599968) (lf 1548349) (lf 1548349)) (lf 9224362949183415074970) (lf 3260685)) (node (node (lf 8191210140627843072142) (lf 138550008840236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412634141899923931268) (lf 1022438074846249028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712081609) (lf 3457359))) (node (node (node (lf 1384583) (lf 139648581017726) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 14362001492) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 7231970434992514236436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 958547)) (node (node (lf 3422724115) (lf 1135019265209892940) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286613) (lf 1022405085873045518) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151174) (lf 8117414159328276348964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712130777)) (node (node (lf 14698373275) (lf 12483543098) (lf 14698373275) (lf 14698373275)) (node (lf 16980091053) (lf 1022439172210409508) (lf 16980091053) (lf 16980091053)) (lf 69825364418639) (lf 3162395)) (node (node (lf 12013838499) (lf 9371927873127721943092) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 5903624713299868942348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 811083) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 15503646887) (lf 138550679928886) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 7231844329804901122060) (lf 1663051) (lf 1663051)) (lf 7584194661)) (node (node (lf 13624270987) (lf 819754097153851444) (lf 13624270987) (lf 13624270987)) (node (lf 855780697633505422) (lf 136354072559706) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843434573) (lf 7674566193072293806102) (lf 62127843434573) (lf 62127843434573)) (lf 1859763)) (node (node (lf 1237015) (lf 14362386518) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1022438071625023508) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900403601495359512) (lf 999920069864292408) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1139548160517701820)) (node (node (lf 14832607393) (lf 1144039660281905252) (lf 14832607393) (lf 14832607393)) (node (lf 12819325087) (lf 1130525564072607792) (lf 12819325087) (lf 12819325087)) (lf 1876195) (lf 3309873))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 136351925076026) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688581) (lf 5903651735997144842254) (lf 51132458688581) (lf 51132458688581)) (lf 15906676909)) (node (node (lf 9961593089371192508422) (lf 1144013270325116980) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686313) (lf 138555109113976) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 6125039693076896153626) (lf 1728595) (lf 1728595)) (lf 16712114357)) (node (node (lf 1677910037) (lf 15301910628) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399027) (lf 1022413882771505178) (lf 34638710399027) (lf 34638710399027)) (node (lf 104576584825608357357961290) (lf 8191327250706466537534) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 211114689265784)) (node (node (lf 87421577519247) (lf 112161729380396) (lf 87421577519247) (lf 87421577519247)) (node (lf 12617908384) (lf 1022435875286089788) (lf 12617908384) (lf 12617908384)) (lf 9076870067985174806694) (lf 3547567))) (node (node (node (lf 1237127) (lf 3309953) (lf 1237127) (lf 1237127)) (node (lf 33538393350157) (lf 117661569302606) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301325) (lf 8191048004439824875540) (lf 121510062301325) (lf 121510062301325)) (lf 17114718439)) (node (node (lf 9731956877) (lf 12483338298) (lf 9731956877) (lf 9731956877)) (node (lf 12550856883) (lf 1022420478901846028) (lf 12550856883) (lf 12550856883)) (node (lf 51133264076821) (lf 792721499105919008) (lf 51133264076821) (lf 51133264076821)) (lf 16712130791)) (node (node (lf 972865490711134356) (lf 1144039658738401380) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 68723570810925) (lf 1022438072430329888) (lf 68723570810925) (lf 68723570810925)) (lf 68725718605909) (lf 3293455)) (node (node (lf 158331889188880) (lf 837768492375031860) (lf 158331889188880) (lf 158331889188880)) (node (lf 1630279) (lf 1022438074980466758) (lf 1630279) (lf 1630279)) (lf 1080990369708572840) (lf 3375445))) (node (node (node (lf 1384581) (lf 819749699107340332) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 16107044948) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945547) (lf 7231979442191768993812) (lf 122609573945547) (lf 122609573945547)) (lf 811059)) (node (node (lf 10403094675) (lf 963883579015348302) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 1022420479036063758) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 7674737337554715590692) (lf 119311441748167) (lf 119311441748167)) (lf 1024123)) (node (node (lf 8043618172539877081226) (lf 1080977170870698062) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980091061) (lf 1022424878693253158) (lf 16980091061) (lf 16980091061)) (lf 122610245099679) (lf 3277089)) (node (node (lf 88253503491431971867082756) (lf 136351522422836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899528773) (lf 7231790286609372577804) (lf 4899528773) (lf 4899528773)) (lf 1958125) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 9298077849736501100602) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 7231916387398939181068) (lf 6107521091) (lf 6107521091)) (lf 8389501029)) (node (node (lf 1155085) (lf 927840488210939956) (lf 1155085) (lf 1155085)) (node (lf 1071961176731336846) (lf 126459138850916) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858317001) (lf 792716001547780118) (lf 114912858317001) (lf 114912858317001)) (lf 8389599349)) (node (node (lf 10256777044238889312262) (lf 1080981567239487574) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1107989974220161190) (lf 1022405086409916438) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136354006221000) (lf 8117450201319434911804) (lf 136354006221000) (lf 136354006221000)) (lf 8523735103)) (node (node (lf 14832607373) (lf 810742496564248620) (lf 14832607373) (lf 14832607373)) (node (lf 17114325175) (lf 124807857881144) (lf 17114325175) (lf 17114325175)) (lf 1876069) (lf 3408183))) (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 9372080998813587701818) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 7674566188674247294990) (lf 44535388872717) (lf 44535388872717)) (lf 9298240007367613317292)) (node (node (lf 7600770206283894702214) (lf 981884783251111990) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686377) (lf 124807724097604) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 8191093043734633545754) (lf 14698602707) (lf 14698602707)) (lf 2023543)) (node (node (lf 2214797333) (lf 16107233392) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 1022438072027676698) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 8191345275000580702288) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3383707)) (node (node (lf 122608365592731) (lf 11543412780) (lf 122608365592731) (lf 122608365592731)) (node (lf 13624729795) (lf 1022424880303865918) (lf 13624729795) (lf 13624729795)) (lf 16175128777) (lf 3162439))) (node (node (node (lf 335889) (lf 112160790323276) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 125358150811726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 7674566191972782178324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2089199)) (node (node (lf 14026940557) (lf 927853682350473292) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1022431474018287628) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 990879885126205472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783959)) (node (node (lf 10671579283) (lf 1144046255673950320) (lf 10671579283) (lf 10671579283)) (node (lf 16980091067) (lf 1022413883442593828) (lf 16980091067) (lf 16980091067)) (lf 14832853197) (lf 3293461)) (node (node (lf 1319071) (lf 9371864822732938641460) (lf 1319071) (lf 1319071)) (node (lf 98530627489893313900199942) (lf 1022438075651555408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 909421) (lf 3359063))) (node (node (node (lf 1384601) (lf 94566926155820) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488437388) (lf 119861129461846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606508239) (lf 7674737328758622568468) (lf 131406606508239) (lf 131406606508239)) (lf 2056437)) (node (node (lf 12013756563) (lf 1026933973664432206) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319574692) (lf 1022435872199081998) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122610110881943) (lf 8117414160427787976742) (lf 122610110881943) (lf 122610110881943)) (lf 2072827)) (node (node (lf 14832378011) (lf 1294420) (lf 14832378011) (lf 14832378011)) (node (lf 12819325111) (lf 1130524463889874982) (lf 12819325111) (lf 12819325111)) (lf 140202699579599) (lf 3260709)) (node (node (lf 125906229436579) (lf 9372080995515052818484) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 6051207673089068548108) (lf 5973286981) (lf 5973286981)) (lf 1941675) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 1026922976333430842) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 8117414146134136815628) (lf 14698520779) (lf 14698520779)) (lf 8389500973)) (node (node (lf 9887797121270329483268) (lf 981883683739484212) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1369121227708629008) (lf 139653278580836) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 132505178595473) (lf 936831191234314262) (lf 132505178595473) (lf 132505178595473)) (lf 8389566565)) (node (node (lf 118208171532435) (lf 14630821978) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 1022424877619511318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006106264) (lf 8117540273311982485564) (lf 136354006106264) (lf 136354006106264)) (lf 1148555360443678910)) (node (node (lf 990895282853200012) (lf 9297969755648862617644) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12819341473) (lf 138003473989688) (lf 12819341473) (lf 12819341473)) (lf 15906676901) (lf 3309881))) (node (node (node (lf 1220741) (lf 3506557) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 119860458373196) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 8117414147233648443406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584211023)) (node (node (lf 3288473615) (lf 1080963975053443126) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 1022399588180606988) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 7969849208440028119066) (lf 14698569875) (lf 14698569875)) (lf 8121147447)) (node (node (lf 5972959257) (lf 16912539772) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 1130500274231050272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 122610245001371) (lf 3326217)) (node (node (lf 7010483411371519295630) (lf 125355869110316) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 55531042086981) (lf 999903577525436478) (lf 55531042086981) (lf 55531042086981)) (lf 16712081637) (lf 3457357))) (node (node (node (lf 79791760605869320014184452) (lf 1294469) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 138552290541646) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 7231862348601457147924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577312605488510795824)) (node (node (lf 7674638256168252850316) (lf 13691297868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 1022439170599796748) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106587159) (lf 8191345248612301635616) (lf 48934106587159) (lf 48934106587159)) (lf 16577650871)) (node (node (lf 12550627475) (lf 11544018988) (lf 12550627475) (lf 12550627475)) (node (lf 12685058221) (lf 1130511269615927332) (lf 12685058221) (lf 12685058221)) (lf 1826911) (lf 3227927)) (node (node (lf 1319057) (lf 12080283700) (lf 1319057) (lf 1319057)) (node (lf 127008023044291) (lf 5903597691702104670220) (lf 127008023044291) (lf 127008023044291)) (lf 892971) (lf 3490135))) (node (node (node (lf 1138699) (lf 11543830572) (lf 1138699) (lf 1138699)) (node (lf 12819243175) (lf 131955757547606) (lf 12819243175) (lf 12819243175)) (node (lf 122609439662223) (lf 6051225692985136201750) (lf 122609439662223) (lf 122609439662223)) (lf 2056439)) (node (node (lf 10182836929063844724740) (lf 1135020364721520718) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098981675319459988) (lf 1022407285298987028) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8191327264458147414166) (lf 8117414165925346115632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072701)) (node (node (lf 12684845197) (lf 14631026778) (lf 12684845197) (lf 12684845197)) (node (lf 1564855) (lf 1022421580829409328) (lf 1564855) (lf 1564855)) (lf 1144036915530088654) (lf 3260711)) (node (node (lf 8412490009117514285188) (lf 12214501430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 7305586270103599759372) (lf 14564270279) (lf 14564270279)) (lf 1958059) (lf 3506533))))) (node (node (node (node (node (lf 90119) (lf 3506535) (lf 90119) (lf 90119)) (node (lf 10846928731713944436742) (lf 126456051843126) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564335817) (lf 6125039685380314759180) (lf 14564335817) (lf 14564335817)) (lf 1663147)) (node (node (lf 10403029131) (lf 1135001673158066220) (lf 10403029131) (lf 10403029131)) (node (lf 12819193999) (lf 125358956118106) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125265038) (lf 720658407509721110) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056403)) (node (node (lf 12147925139) (lf 126452763508820) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930775) (lf 1130511268542185492) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 999903577189630008) (lf 1777753) (lf 1777753)) (lf 1139548161054703836)) (node (node (lf 14832378005) (lf 16644292728) (lf 14832378005) (lf 14832378005)) (node (lf 17114325151) (lf 1022438073504071728) (lf 17114325151) (lf 17114325151)) (lf 1859683) (lf 3211569))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 1384613) (lf 125356808634426) (lf 1384613) (lf 1384613)) (node (lf 14698504387) (lf 5903624714399380570126) (lf 14698504387) (lf 14698504387)) (lf 16175177901)) (node (node (lf 7527046280383705464964) (lf 1080962875541815348) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450153) (lf 136355548954736) (lf 1450153) (lf 1450153)) (node (lf 1080978823360118928) (lf 8191291199919214952470) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7852433461)) (node (node (lf 7896026205551489900678) (lf 1135026961791287386) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94300641405253634983526424) (lf 1130524462816133142) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232909905995) (lf 8191237178713918963774) (lf 52232909905995) (lf 52232909905995)) (lf 8523849841)) (node (node (lf 105014166282391) (lf 102266124582956) (lf 105014166282391) (lf 105014166282391)) (node (lf 12752224416) (lf 1022424880169648188) (lf 12752224416) (lf 12752224416)) (lf 13208400242012121219110) (lf 3506491))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 33538124898317) (lf 138552156323916) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510062301381) (lf 5903651739295679725588) (lf 121510062301381) (lf 121510062301381)) (lf 17114734831)) (node (node (lf 3288604689) (lf 963872583764852794) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 1022408384273760268) (lf 12550840499) (lf 12550840499)) (node (lf 46734814781461) (lf 8191093047033168429088) (lf 46734814781461) (lf 46734814781461)) (lf 7986798647)) (node (node (lf 10805780629) (lf 1135032459349426276) (lf 10805780629) (lf 10805780629)) (node (lf 33539064504365) (lf 1022425977802244128) (lf 33539064504365) (lf 33539064504365)) (lf 9224371956382669815962) (lf 3162383)) (node (node (lf 8191210140077751713934) (lf 139649520484396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026930679425286276) (lf 1130524465903140932) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16712081577) (lf 3211601))) (node (node (node (lf 1646727) (lf 139648581034110) (lf 1646727) (lf 1646727)) (node (lf 130304812884133) (lf 14630469716) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 7969840197942238478356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 958515)) (node (node (lf 5570207763) (lf 1144026464464650316) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 1130491476929937422) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 8191201135623248773156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712114393)) (node (node (lf 120407194820755) (lf 13691502668) (lf 120407194820755) (lf 120407194820755)) (node (lf 2072765) (lf 1022413883576811558) (lf 2072765) (lf 2072765)) (lf 1576312102422495310) (lf 3178785)) (node (node (lf 8338730055520019054755) (lf 125356405981236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 6124985642184786214924) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 811051) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 8486322021408760414342) (lf 139650191573046) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302231115) (lf 7305631306099873546252) (lf 5302231115) (lf 5302231115)) (lf 8389533805)) (node (node (lf 11476885643) (lf 837768495663366196) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369638) (lf 138553095848026) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12396716465226540220488) (lf 6493992586751244533782) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 1728691)) (node (node (lf 10256632912558071889926) (lf 14362402902) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 1130524462681915412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601361141784) (lf 7231979464182001549372) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 9335178535360133824700)) (node (node (lf 12684796045) (lf 1135033560538775654) (lf 12684796045) (lf 12684796045)) (node (lf 17114325179) (lf 124807186710584) (lf 17114325179) (lf 17114325179)) (lf 1892579) (lf 3375413))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 1417387) (lf 138550948364346) (lf 1417387) (lf 1417387)) (node (lf 42336231399437) (lf 6051252710184853962766) (lf 42336231399437) (lf 42336231399437)) (lf 16980484301)) (node (node (lf 10671497359) (lf 1144013270459334708) (lf 10671497359) (lf 10671497359)) (node (lf 11879686289) (lf 139654620758136) (lf 11879686289) (lf 11879686289)) (node (lf 5839167571) (lf 6493974574551758274586) (lf 5839167571) (lf 5839167571)) (lf 16980549861)) (node (node (lf 2214797335) (lf 15301927012) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399003) (lf 1022420479841370138) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608357357961242) (lf 8191291225207982391364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326211)) (node (node (lf 105014032031895) (lf 9371864818334892130348) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 1022438074309378108) (lf 4765294659) (lf 4765294659)) (lf 16175128805) (lf 3227973))) (node (node (node (lf 1368199) (lf 94568604295212) (lf 1368199) (lf 1368199)) (node (lf 33538124849165) (lf 9298122896727891165262) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 6125039689778361270292) (lf 130306155323533) (lf 130306155323533)) (lf 16040911055)) (node (node (lf 11879456911) (lf 12482723847) (lf 11879456911) (lf 11879456911)) (node (lf 12282388643) (lf 1022424876948422668) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 7231916398394055458848) (lf 48933972254741) (lf 48933972254741)) (lf 16712130775)) (node (node (lf 1269787) (lf 1135033558861054054) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 1130524463487221792) (lf 12685107381) (lf 12685107381)) (lf 68725718605901) (lf 3178773)) (node (node (lf 19327623192) (lf 102266661453876) (lf 19327623192) (lf 19327623192)) (node (lf 47834058006599) (lf 1130525565549002822) (lf 47834058006599) (lf 47834058006599)) (lf 1117019166727536808) (lf 3424597))) (node (node (node (lf 1646725) (lf 837764097616855084) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 16643981396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300559) (lf 7969849205141493235732) (lf 114912858300559) (lf 114912858300559)) (lf 679987)) (node (node (lf 14161191059) (lf 981897977524863054) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995749) (lf 1022424877082640398) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 8191291207615796346916) (lf 119311441748119) (lf 119311441748119)) (lf 1040507)) (node (node (lf 10805797013) (lf 1135020366399242318) (lf 10805797013) (lf 10805797013)) (node (lf 16980091053) (lf 1022425978204897318) (lf 16980091053) (lf 16980091053)) (lf 140202699612367) (lf 3293473)) (node (node (lf 88255274414891845003001860) (lf 138550545711156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 8191020978444014092300) (lf 5436416071) (lf 5436416071)) (lf 1941731) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 9371864826031473524794) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 7305703363693911605260) (lf 6107521035) (lf 6107521035)) (lf 7315693645)) (node (node (lf 42334217707533) (lf 98961684070407) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176328683662) (lf 131956697071716) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178595533) (lf 7231916392896497319958) (lf 132505178595533) (lf 132505178595533)) (lf 8121131109)) (node (node (lf 87421443301523) (lf 1117010364258517078) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107989974220161174) (lf 1130491477466808342) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311374549144) (lf 8191237177614407335996) (lf 119311374549144) (lf 119311374549144)) (lf 8523604031)) (node (node (lf 846764701211852940) (lf 8043591158634331406380) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200551833759) (lf 124808529051704) (lf 140200551833759) (lf 140200551833759)) (lf 13134604257418382426180) (lf 3178809))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 1400995) (lf 963882476215369804) (lf 1400995) (lf 1400995)) (node (lf 51132727140365) (lf 8191093037137563779086) (lf 51132727140365) (lf 51132727140365)) (lf 1957999)) (node (node (lf 1187857) (lf 12214902838) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 124809334710364) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 999883785980280858) (lf 14430134467) (lf 14430134467)) (lf 8523817079)) (node (node (lf 3825410069) (lf 16644087928) (lf 3825410069) (lf 3825410069)) (node (lf 94905178115550791936065562) (lf 1022407286104293408) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350219) (lf 8191345279398627213400) (lf 122610379350219) (lf 122610379350219)) (lf 3211529)) (node (node (lf 105014031999119) (lf 117659287601196) (lf 105014031999119) (lf 105014031999119)) (node (lf 8338874188302428700867) (lf 1022431477373730878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175128745) (lf 3260743))) (node (node (node (lf 598033) (lf 113260301967438) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 126457662455886) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 8117288049742616723476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1958095)) (node (node (lf 11879587985) (lf 112159112200268) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 1022435872064864268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632852) (lf 999887084515164192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783927)) (node (node (lf 10671579275) (lf 1135043454465704056) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021045) (lf 124805576065060) (lf 139100906021045) (lf 139100906021045)) (lf 16980353243) (lf 3326229)) (node (node (lf 10805829785) (lf 113261777895476) (lf 10805829785) (lf 10805829785)) (node (lf 127008023060679) (lf 1022438076188426328) (lf 127008023060679) (lf 127008023060679)) (lf 893027) (lf 3408215))) (node (node (node (lf 1646745) (lf 963864887183458348) (lf 1646745) (lf 1646745)) (node (lf 11879669927) (lf 9298140915524447191126) (lf 11879669927) (lf 11879669927)) (node (lf 122609573945487) (lf 8191291198819703324692) (lf 122609573945487) (lf 122609573945487)) (lf 2007267)) (node (node (lf 14161240211) (lf 1080977169192976462) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319574676) (lf 1022438071222370318) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441649815) (lf 8191210143922015158310) (lf 119311441649815) (lf 119311441649815)) (lf 2089211)) (node (node (lf 10403094669) (lf 125354929586260) (lf 10403094669) (lf 10403094669)) (node (lf 1564859) (lf 1130525563401519142) (lf 1564859) (lf 1564859)) (lf 122609976598687) (lf 3309861)) (node (node (lf 99517413531813) (lf 102266795671606) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 6493929530858903093260) (lf 5973352521) (lf 5973352521)) (lf 1958115) (lf 3375461)))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 1144016568389894202) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 8191201122429109239820) (lf 13758980235) (lf 13758980235)) (lf 7315497005)) (node (node (lf 11610988683) (lf 12080685108) (lf 11610988683) (lf 11610988683)) (node (lf 1369155862660448272) (lf 131956831289446) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132505178579145) (lf 8117414151631694954518) (lf 132505178579145) (lf 132505178579145)) (lf 8389566549)) (node (node (lf 118209782210711) (lf 14630838362) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 936831192509579286) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794139) (lf 8191327249606954909756) (lf 1794139) (lf 1794139)) (lf 1148555360443547838)) (node (node (lf 990895282450497676) (lf 9371756731943835041836) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12819243169) (lf 124809468690488) (lf 12819243169) (lf 12819243169)) (lf 16443547813) (lf 3359035))) (node (node (node (lf 1351813) (lf 3539325) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 125358016593996) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 5903633724897170210836) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523735143)) (node (node (lf 5435957263) (lf 1135007170581987382) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 1130485979237498892) (lf 3959873587) (lf 3959873587)) (node (lf 981902380672499858) (lf 8191345245313766752282) (lf 981902380672499858) (lf 981902380672499858)) (lf 8523800679)) (node (node (lf 5973155865) (lf 17046741118) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 124805307629600) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9224371956933029675210) (lf 3178765)) (node (node (lf 8191075032088930599054) (lf 126455380754476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926090784102505085681668) (lf 1022425980218163268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175112361) (lf 3490125))) (node (node (node (lf 1106053) (lf 1294471) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 139651802185806) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 8191093040436098662420) (lf 1695823) (lf 1695823)) (lf 16175177905)) (node (node (lf 1204243) (lf 13691314252) (lf 1204243) (lf 1204243)) (node (lf 33538661834773) (lf 1022398488803180558) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232775720983) (lf 855774093315080228) (lf 52232775720983) (lf 52232775720983)) (lf 2039929)) (node (node (lf 14698111123) (lf 12080889908) (lf 14698111123) (lf 14698111123)) (node (lf 1548469) (lf 1022431475628900388) (lf 1548469) (lf 1548469)) (lf 52232909938767) (lf 3277079)) (node (node (lf 2617548835) (lf 1135006070466052148) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 6493893502061884063756) (lf 127008023109831) (lf 127008023109831)) (lf 909411) (lf 3211609))) (node (node (node (lf 1006739467) (lf 1026915281966759980) (lf 1006739467) (lf 1006739467)) (node (lf 11879637135) (lf 136353804124246) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297862) (lf 6493947550754970746902) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023651)) (node (node (lf 10182981044251920580612) (lf 1135020364855738446) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 1022413882368851988) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 8191345257408394657840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8389566573)) (node (node (lf 14832328845) (lf 1080983767940464730) (lf 14832328845) (lf 14832328845)) (node (lf 12819292319) (lf 1022424879364341808) (lf 12819292319) (lf 12819292319)) (lf 1004422578034032798) (lf 3309863)) (node (node (lf 8412526037914533249156) (lf 117659958689846) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646791) (lf 7674521151578461880332) (lf 1646791) (lf 1646791)) (lf 1859787) (lf 3539301))))) (node (node (node (node (node (lf 155655) (lf 3359083) (lf 155655) (lf 155655)) (node (lf 12282306727) (lf 131953610063926) (lf 12282306727) (lf 12282306727)) (node (lf 1712329) (lf 6493974566855176880140) (lf 1712329) (lf 1712329)) (lf 9224444023323630321834)) (node (node (lf 13624254603) (lf 1144008872278605868) (lf 13624254603) (lf 13624254603)) (node (lf 12819161231) (lf 126458467762266) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092016033906830) (lf 7231844335302459260950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2056371)) (node (node (lf 12147957909) (lf 138547525812308) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 1022431474555158548) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 936857579513495608) (lf 66526426882133) (lf 66526426882133)) (lf 1139548161054703804)) (node (node (lf 12684894349) (lf 16912728188) (lf 12684894349) (lf 12684894349)) (node (lf 105015911309471) (lf 1130524464560963632) (lf 105015911309471) (lf 105015911309471)) (lf 827491) (lf 3244337))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 1450153) (lf 126456320278586) (lf 1450153) (lf 1450153)) (node (lf 14698504331) (lf 8191020979543525720078) (lf 14698504331) (lf 14698504331)) (lf 16980484325)) (node (node (lf 1171471) (lf 1135006071070359604) (lf 1171471) (lf 1171471)) (node (lf 1450129) (lf 138554572243056) (lf 1450129) (lf 1450129)) (node (lf 1080978823360086160) (lf 8191345243114743496726) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16980582645)) (node (node (lf 7896026205551422750854) (lf 1135026961925505114) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511308765289750265880) (lf 1130525562327777302) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232909840411) (lf 7969930293024530235454) (lf 52232909840411) (lf 52232909840411)) (lf 8523817073)) (node (node (lf 105014166282383) (lf 9371783753541599313964) (lf 105014166282383) (lf 105014166282383)) (node (lf 104466222547104) (lf 1022425979681292348) (lf 104466222547104) (lf 104466222547104)) (lf 108203214782563297027211302) (lf 3522875))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 139651667968076) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 6493947549655459119124) (lf 114912724033677) (lf 114912724033677)) (lf 16175194319)) (node (node (lf 5436088337) (lf 981886982274367546) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 1022413881831981068) (lf 12148170915) (lf 12148170915)) (node (lf 51133264076869) (lf 6494001599448057430048) (lf 51133264076869) (lf 51133264076869)) (lf 7986667575)) (node (node (lf 14563877013) (lf 1135032459483644004) (lf 14563877013) (lf 14563877013)) (node (lf 68723570860085) (lf 1022431475360464928) (lf 68723570860085) (lf 68723570860085)) (lf 1810525) (lf 3244303)) (node (node (lf 1318945) (lf 9372080991117006307372) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 1022439174357893188) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1117024664420122824) (lf 3260753))) (node (node (node (lf 1187973) (lf 810742499852582956) (lf 1187973) (lf 1187973)) (node (lf 130303739076749) (lf 15301640276) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 8117414150532183326740) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 974899)) (node (node (lf 1812127763) (lf 1144026464598868044) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 1022407284896333838) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 7231979450987862016036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905708437720)) (node (node (lf 120407194820747) (lf 1144026466142371916) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058221) (lf 124805710282790) (lf 12685058221) (lf 12685058221)) (lf 122610245099727) (lf 3211553)) (node (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 6493920523659648335884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 614443) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3506539) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 9298276005921082507318) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 7674566187574735667212) (lf 6107537483) (lf 6107537483)) (lf 7584194637)) (node (node (lf 13624369291) (lf 918833288956182580) (lf 13624369291) (lf 13624369291)) (node (lf 1071953479747289230) (lf 139652607492186) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12396716465226540220432) (lf 7674584207470803320854) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 9224480056518695862450)) (node (node (lf 10256777027746147745798) (lf 1026938371710943318) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93696104730989123407855638) (lf 1022439171136667668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043081) (lf 7969849227131725791292) (lf 136903762043081) (lf 136903762043081)) (lf 2089087)) (node (node (lf 14832279693) (lf 1144046257351671920) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866527) (lf 104460248924216) (lf 140200551866527) (lf 140200551866527)) (lf 1859779) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 139650460008506) (lf 11611234467) (lf 11611234467)) (node (lf 51132458688525) (lf 6493974567954688507918) (lf 51132458688525) (lf 51132458688525)) (lf 16980484269)) (node (node (lf 10671480971) (lf 918834388467810358) (lf 10671480971) (lf 10671480971)) (node (lf 16174686381) (lf 139654889193596) (lf 16174686381) (lf 16174686381)) (node (lf 6107603027) (lf 720660606532976666) (lf 6107603027) (lf 6107603027)) (lf 16980549813)) (node (node (lf 3825410071) (lf 15436144742) (lf 3825410071) (lf 3825410071)) (node (lf 33539064487963) (lf 1022424877887946778) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825608357357895706) (lf 8191345268403510935620) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3416479)) (node (node (lf 122606218076311) (lf 113261241024556) (lf 122606218076311) (lf 122606218076311)) (node (lf 13356277955) (lf 999902478013808700) (lf 13356277955) (lf 13356277955)) (lf 16711999717) (lf 3260741))) (node (node (node (lf 1630343) (lf 98966650789940) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 119860592590926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 6493974571253223391252) (lf 130305886822541) (lf 130305886822541)) (lf 1958119)) (node (node (lf 14026940559) (lf 12483354682) (lf 14026940559) (lf 14026940559)) (node (lf 12282388627) (lf 1130511268005314572) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 7674638256163890004000) (lf 51132995510293) (lf 51132995510293)) (lf 16712130743)) (node (node (lf 1270046982567772170) (lf 1144040758115811430) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685107373) (lf 1022439171941974048) (lf 12685107373) (lf 12685107373)) (lf 68725718556749) (lf 3195157)) (node (node (lf 19327623184) (lf 9371783757939645825076) (lf 19327623184) (lf 19327623184)) (node (lf 56630687899719) (lf 972891875365814352) (lf 56630687899719) (lf 56630687899719)) (lf 1117024664419893416) (lf 3473749))) (node (node (node (lf 1384593) (lf 918828890909671468) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486540) (lf 16912449620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945543) (lf 8117423157731438084116) (lf 122609573945543) (lf 122609573945543)) (lf 111830139851395718072385586)) (node (node (lf 10403111059) (lf 13825515598) (lf 10403111059) (lf 10403111059)) (node (lf 134702322458773) (lf 1022425976594284558) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 8191345250811324891172) (lf 122610110881991) (lf 122610110881991)) (lf 1007707)) (node (node (lf 10805797005) (lf 117658348077140) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 1022431475763118118) (lf 1564735) (lf 1564735)) (lf 122610245034143) (lf 3178789)) (node (node (lf 99517413499043) (lf 139650057355316) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286983) (lf 5682272791614206427148) (lf 5973286983) (lf 5973286983)) (lf 2056429) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 113262180548666) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 7674638245168773726220) (lf 13893214411) (lf 13893214411)) (lf 7315693613)) (node (node (lf 9887652990688889487364) (lf 98965106884660) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450033) (lf 136354743648356) (lf 1450033) (lf 1450033)) (node (lf 114912858316945) (lf 7305703369191469744150) (lf 114912858316945) (lf 114912858316945)) (lf 8121131093)) (node (node (lf 100615985504407) (lf 1135024762768031830) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107986125593821334) (lf 1022413882503069718) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354006220952) (lf 8191246184813662093372) (lf 136354006220952) (lf 136354006220952)) (lf 115457101795695841518534718)) (node (node (lf 990879889287708812) (lf 98967589650476) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 17114325151) (lf 124809065988152) (lf 17114325151) (lf 17114325151)) (lf 13134604257418382426148) (lf 3227961))) (node (node (node (lf 565253) (lf 3441021) (lf 565253) (lf 565253)) (node (lf 1532075) (lf 13690896460) (lf 1532075) (lf 1532075)) (node (lf 51132458639373) (lf 7674638246268285353998) (lf 51132458639373) (lf 51132458639373)) (lf 7584211047)) (node (node (lf 1140973581) (lf 12214919222) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 1022395190134030348) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8117414153830718210074) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 5972893717) (lf 16644104312) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 1022408385615937568) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 122610379350171) (lf 3227913)) (node (node (lf 122606218043535) (lf 119858310889516) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 972881979761164350) (lf 1613893) (lf 1613893)) (lf 16711999689) (lf 3342663))) (node (node (node (lf 598041) (lf 117658348478550) (lf 598041) (lf 598041)) (node (lf 103915460059301) (lf 131955220676686) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132620) (lf 8191075026037589147668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1974385)) (node (node (lf 14027071633) (lf 963882479369502796) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 1022438071088152588) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 8117414157129253093408) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577781975)) (node (node (lf 12550660251) (lf 1144050653720461432) (lf 12550660251) (lf 12550660251)) (node (lf 12685107373) (lf 1022420480512458788) (lf 12685107373) (lf 12685107373)) (lf 16980353229) (lf 3162391)) (node (node (lf 10805829777) (lf 9371873829932193398836) (lf 10805829777) (lf 10805829777)) (node (lf 118211393151171) (lf 1022439175700070488) (lf 118211393151171) (lf 118211393151171)) (lf 1007725) (lf 3424599))) (node (node (node (lf 1646761) (lf 981879285692973100) (lf 1646761) (lf 1646761)) (node (lf 12819243179) (lf 125358687682646) (lf 12819243179) (lf 12819243179)) (node (lf 122609439695047) (lf 8191345242015231868948) (lf 122609439695047) (lf 122609439695047)) (lf 2007251)) (node (node (lf 7748434236364146507923) (lf 1080977169327194190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1130524462279262222) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976533143) (lf 8191291208715307974694) (lf 122609976533143) (lf 122609976533143)) (lf 2056411)) (node (node (lf 12684845205) (lf 14362591318) (lf 12684845205) (lf 12684845205)) (node (lf 12819325087) (lf 124806381371440) (lf 12819325087) (lf 12819325087)) (lf 140202699579551) (lf 3162407)) (node (node (lf 125906229502117) (lf 112162400469046) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 675616913677795340) (lf 13490512069) (lf 13490512069)) (lf 2056431) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 117660227125306) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 8191237151226128269324) (lf 13893198019) (lf 13893198019)) (lf 16175177957)) (node (node (lf 13758472331) (lf 12080021511) (lf 13758472331) (lf 13758472331)) (node (lf 11216124826914660876304) (lf 136354877866086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178579089) (lf 8191201127926667378710) (lf 132505178579089) (lf 132505178579089)) (lf 8389566517)) (node (node (lf 6715326495144419672198) (lf 1026940570734198874) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279136309) (lf 1022431474689376278) (lf 66524279136309) (lf 66524279136309)) (node (lf 52233044189211) (lf 8191345264005464424508) (lf 52233044189211) (lf 52233044189211)) (lf 1148555359906676926)) (node (node (lf 990895282853150860) (lf 819749695819005996) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12685025441) (lf 138003608223800) (lf 12685025441) (lf 12685025441)) (lf 15369543845) (lf 3391803))) (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 6493929535256949604372) (lf 121510062301387) (lf 121510062301387)) (lf 7449927759)) (node (node (lf 2214731789) (lf 1144014369836744758) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 1022401787203895308) (lf 3691405347) (lf 3691405347)) (node (lf 51133264076883) (lf 6493992592248802672672) (lf 51133264076883) (lf 51133264076883)) (lf 8523800663)) (node (node (lf 10268893333) (lf 17046757502) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 1022420480244023328) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9224371956933029675162) (lf 3195149)) (node (node (lf 8191210140627843104918) (lf 131952938975276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 1022431477776384068) (lf 125907840311491) (lf 125907840311491)) (lf 16711983305) (lf 3408207))) (node (node (node (lf 1187975) (lf 125354929872996) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 9372081009808703979598) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784527) (lf 990873288056438804) (lf 52232238784527) (lf 52232238784527)) (lf 16174948529)) (node (node (lf 1543675923) (lf 1026932874152804428) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 1022399588314824718) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 882795691481956388) (lf 48934106488855) (lf 48934106488855)) (lf 8120901689)) (node (node (lf 12550627467) (lf 1144013272002838580) (lf 12550627467) (lf 12550627467)) (node (lf 16980091061) (lf 1022438072698765348) (lf 16980091061) (lf 16980091061)) (lf 69825364451415) (lf 3293463)) (node (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 5534689831825006821388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 909387) (lf 3227993))) (node (node (node (lf 1812045835) (lf 1035922481221517356) (lf 1812045835) (lf 1812045835)) (node (lf 12819243151) (lf 138552827412566) (lf 12819243151) (lf 12819243151)) (node (lf 8191291231262545068174) (lf 7674539171474529533974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023635)) (node (node (lf 83418980840614172431630340) (lf 119855693643860) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930803) (lf 124804502323220) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076770979996205891734) (lf 990895278289027128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8389566557)) (node (node (lf 14832607387) (lf 15302115428) (lf 14832607387) (lf 14832607387)) (node (lf 17114325175) (lf 1022425978875985968) (lf 17114325175) (lf 17114325175)) (lf 1144036915530088606) (lf 3440941)) (node (node (lf 8412526040113556504708) (lf 9298122883533751631926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 6493947545257412608012) (lf 14027399365) (lf 14027399365)) (lf 1859755) (lf 3408231))))) (node (node (node (node (node (lf 548871) (lf 3391851) (lf 548871) (lf 548871)) (node (lf 15503515811) (lf 136351656640566) (lf 15503515811) (lf 15503515811)) (node (lf 1777865) (lf 720652909951582220) (lf 1777865) (lf 1777865)) (lf 1941613)) (node (node (lf 10403045515) (lf 1144008872412823596) (lf 10403045515) (lf 10403045515)) (node (lf 16040583311) (lf 131956025983066) (lf 16040583311) (lf 16040583311)) (node (lf 1712209) (lf 7305631311597431685142) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 810731505810817156) (lf 139646903238740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307680279) (lf 1022435872601735188) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691760790363645214744) (lf 999913472794427448) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1139548161054572732)) (node (node (lf 14832377997) (lf 17046945918) (lf 14832377997) (lf 14832377997)) (node (lf 140200551866551) (lf 1022439173015715888) (lf 140200551866551) (lf 140200551866551)) (lf 843875) (lf 3260721))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 7305586271203111387150) (lf 1679437) (lf 1679437)) (lf 15906676941)) (node (node (lf 1215980696489771014) (lf 1135006071204577332) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1974449) (lf 139654083887216) (lf 1974449) (lf 1974449)) (node (lf 1080978823225868432) (lf 6051252716781923729434) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16712114405)) (node (node (lf 1253401) (lf 1144034161046044762) (lf 1253401) (lf 1253401)) (node (lf 11511308765289616048152) (lf 1022405086678351898) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 50033349713947) (lf 8117540274411494113342) (lf 50033349713947) (lf 50033349713947)) (lf 8389599345)) (node (node (lf 122606352326799) (lf 918828887621337132) (lf 122606352326799) (lf 122606352326799)) (node (lf 12752126112) (lf 1022431477239513148) (lf 12752126112) (lf 12752126112)) (lf 15503777959) (lf 3350935))) (node (node (node (lf 1171591) (lf 3539327) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 13825114190) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960662733) (lf 7674539170375017906196) (lf 130306960662733) (lf 130306960662733)) (lf 1974511)) (node (node (lf 5436219409) (lf 12482723845) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 124803965452300) (lf 12148170899) (lf 12148170899)) (node (lf 64327672078421) (lf 7674593220167616217120) (lf 64327672078421) (lf 64327672078421)) (lf 17114800375)) (node (node (lf 14563942553) (lf 1144039658604183652) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860077) (lf 1022435873407041568) (lf 68723570860077) (lf 68723570860077)) (lf 51133398294605) (lf 3260687)) (node (node (lf 158331889188880) (lf 100067638165556) (lf 158331889188880) (lf 158331889188880)) (node (lf 1026932878649892996) (lf 1022435875957178438) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1117024664420122792) (lf 3342673))) (node (node (node (lf 1253509) (lf 810742499986800684) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 15435874388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300615) (lf 8191201126827155750932) (lf 114912858300615) (lf 114912858300615)) (lf 811091)) (node (node (lf 10134659219) (lf 963883578881130574) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1022413881966198798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110882003) (lf 8191210142822503530532) (lf 122610110882003) (lf 122610110882003)) (lf 2056315)) (node (node (lf 120409073901723) (lf 13825720398) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100905971885) (lf 1022420480646676518) (lf 139100905971885) (lf 139100905971885)) (lf 140202699612375) (lf 3244321)) (node (node (lf 55528894341157) (lf 131953475846196) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 666609714423037964) (lf 1646665) (lf 1646665)) (lf 109412288176133264657432618) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3539307) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 112162668904506) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 8191093036038052151308) (lf 6107553867) (lf 6107553867)) (lf 7584194605)) (node (node (lf 7453250302387237781643) (lf 918833289090400308) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731369614) (lf 9372081016405773746266) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12396716465226405969936) (lf 7674593214670058078230) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2007157)) (node (node (lf 84023517546404981246148614) (lf 1035945570965700694) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855784546461073558) (lf 1130525562193559572) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762043033) (lf 7969876248729490063420) (lf 136903762043033) (lf 136903762043033)) (lf 8523800639)) (node (node (lf 14832607381) (lf 7527082324569524437036) (lf 14832607381) (lf 14832607381)) (node (lf 12819292319) (lf 124807723647032) (lf 12819292319) (lf 12819292319)) (lf 1859747) (lf 3473717))) (node (node (node (lf 106501) (lf 3375485) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 9371972912422530613306) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140421) (lf 720654009463209998) (lf 51132727140421) (lf 51132727140421)) (lf 15906480301)) (node (node (lf 13892837519) (lf 918834388602028086) (lf 13892837519) (lf 13892837519)) (node (lf 132503030833297) (lf 9372081021903331885156) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 7674566195271317061658) (lf 6107619411) (lf 6107619411)) (lf 16443547829)) (node (node (lf 5972893719) (lf 16107217008) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 1022431474957811738) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584816600607743361050) (lf 8191345269503022563398) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3514795)) (node (node (lf 122606218076303) (lf 963864884029325356) (lf 122606218076303) (lf 122606218076303)) (node (lf 14161584323) (lf 1022439173821022268) (lf 14161584323) (lf 14161584323)) (lf 16712081639) (lf 3342661))) (node (node (node (lf 204817) (lf 98966650806324) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651596) (lf 9298140911126400680014) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 720657307998093332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718415)) (node (node (lf 11879456909) (lf 1080966174076698682) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1022425976460066828) (lf 12550824099) (lf 12550824099)) (node (lf 64327135043605) (lf 936836688792453152) (lf 64327135043605) (lf 64327135043605)) (lf 17114783975)) (node (node (lf 1270064574753816586) (lf 1135039056419192944) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548475) (lf 1130525562998865952) (lf 1548475) (lf 1548475)) (lf 139103053766861) (lf 3277077)) (node (node (lf 158331889188880) (lf 112162266251316) (lf 158331889188880) (lf 158331889188880)) (node (lf 56630687948871) (lf 1022435876628267088) (lf 56630687948871) (lf 56630687948871)) (lf 1117024664285675688) (lf 3490133))) (node (node (node (lf 1646737) (lf 927836090164428844) (lf 1646737) (lf 1646737)) (node (lf 8707709974640019669132) (lf 17046683732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858267791) (lf 8191210134026410508308) (lf 114912858267791) (lf 114912858267791)) (lf 2023669)) (node (node (lf 14161207443) (lf 13825531982) (lf 14161207443) (lf 14161207443)) (node (lf 846776247694688404) (lf 1022431474152505358) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804653084887) (lf 936839987327336486) (lf 135804653084887) (lf 135804653084887)) (lf 1007675)) (node (node (lf 12684894363) (lf 119857371365460) (lf 12684894363) (lf 12684894363)) (node (lf 69823216705591) (lf 1022438072832983078) (lf 69823216705591) (lf 69823216705591)) (lf 140202699612319) (lf 3195173)) (node (node (lf 125905692565667) (lf 9371972909123995729972) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416069) (lf 5903633720499123699724) (lf 5436416069) (lf 5436416069)) (lf 1941707) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 12482936890) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 999876089398886412) (lf 13758980291) (lf 13758980291)) (lf 8389501005)) (node (node (lf 9887797105876965343236) (lf 963869285229969460) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695672337) (lf 138553766936676) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 7674638250666331865110) (lf 132505178595529) (lf 132505178595529)) (lf 8121131061)) (node (node (lf 118208171548823) (lf 1144031962022789206) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974220062870) (lf 1022420479572934678) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117012018962432152) (lf 8117504244514963456060) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1148555360443678942)) (node (node (lf 990895282853200020) (lf 8855247897879028072492) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819341489) (lf 124809334456376) (lf 12819341489) (lf 12819341489)) (lf 107598678076771388835266596) (lf 3277113))) (node (node (node (lf 1155205) (lf 3473789) (lf 1155205) (lf 1155205)) (node (lf 1400971) (lf 117661435084876) (lf 1400971) (lf 1400971)) (node (lf 100344827939109294114947140) (lf 999877188910514190) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523751535)) (node (node (lf 2214731791) (lf 1035927978779656246) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 1022398488668962828) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 8191201130125690634266) (lf 14698569923) (lf 14698569923)) (lf 8121147479)) (node (node (lf 3825475609) (lf 16912523388) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 1022413883174158368) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 122610245066907) (lf 3260681)) (node (node (lf 122608365592719) (lf 9371927868729675431980) (lf 122608365592719) (lf 122608365592719)) (node (lf 55531042054213) (lf 990896378270679102) (lf 55531042054213) (lf 55531042054213)) (lf 16711999657) (lf 3440973))) (node (node (node (lf 598057) (lf 119857371734106) (lf 598057) (lf 598057)) (node (lf 103915728511141) (lf 136353267253326) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 6936714443421567451156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7583965233)) (node (node (lf 14027202705) (lf 981896877879017548) (lf 14027202705) (lf 14027202705)) (node (lf 31339638579221) (lf 1130524462145044492) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 8191201133424225517600) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 14698143899) (lf 1144052852743716988) (lf 14698143899) (lf 14698143899)) (node (lf 16980091067) (lf 1022424878559035428) (lf 16980091067) (lf 16980091067)) (lf 138553297944780) (lf 3211543)) (node (node (lf 1319065) (lf 981883680853753908) (lf 1319065) (lf 1319065)) (node (lf 127007486173379) (lf 1022439175968505948) (lf 127007486173379) (lf 127007486173379)) (lf 893003) (lf 3473751))) (node (node (node (lf 7379454317793767374980) (lf 11543814188) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879669903) (lf 126458199326806) (lf 11879669903) (lf 11879669903)) (node (lf 113813078204559) (lf 5903651740395191353366) (lf 113813078204559) (lf 113813078204559)) (lf 2007219)) (node (node (lf 1220629) (lf 1117005966212005966) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1022405086275698708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 8191345251910836518950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056379)) (node (node (lf 14832328853) (lf 1135024764445753430) (lf 14832328853) (lf 14832328853)) (node (lf 17114325179) (lf 1022420481317765168) (lf 17114325179) (lf 17114325179)) (lf 140202699514015) (lf 3227943)) (node (node (lf 6641602578041397330052) (lf 113261912113206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 7231799293808627335180) (lf 14027399367) (lf 14027399367)) (lf 1958091) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 1384615) (lf 119859250413626) (lf 1384615) (lf 1384615)) (node (lf 14698537163) (lf 8191291194421656813580) (lf 14698537163) (lf 14698537163)) (lf 16980517101)) (node (node (lf 11611021453) (lf 12080701492) (lf 11611021453) (lf 11611021453)) (node (lf 1450157) (lf 138553901154406) (lf 1450157) (lf 1450157)) (node (lf 1080978823360118984) (lf 8191210135125922136086) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 7852564565)) (node (node (lf 7895918115861830975622) (lf 1026940570868416602) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511025036863824265240) (lf 936831194120192022) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51133398278171) (lf 7969876249829001691198) (lf 51133398278171) (lf 51133398278171)) (lf 9408965512754617893054)) (node (node (lf 88521357615247) (lf 100067101294636) (lf 88521357615247) (lf 88521357615247)) (node (lf 104466222547104) (lf 855787289937690684) (lf 104466222547104) (lf 104466222547104)) (lf 9003074083391570215076) (lf 3440955))) (node (node (node (lf 122887) (lf 3383707) (lf 122887) (lf 122887)) (node (lf 26941055131661) (lf 131955086458956) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 675621311724306452) (lf 114912724082829) (lf 114912724082829)) (lf 8523735119)) (node (node (lf 3288473613) (lf 918836587491065914) (lf 3288473613) (lf 3288473613)) (node (lf 3691405331) (lf 1022405085738827788) (lf 3691405331) (lf 3691405331)) (node (lf 51132995625029) (lf 738678303577374752) (lf 51132995625029) (lf 51132995625029)) (lf 8523800631)) (node (node (lf 10805780631) (lf 1035953267547095140) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 1022421579755667488) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9224371956933029609626) (lf 3244301)) (node (node (lf 8191210140627843104910) (lf 136350985551916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 918844288368394372) (lf 1022435875822960708) (lf 918844288368394372) (lf 918844288368394372)) (lf 16711983273) (lf 3440975))) (node (node (node (lf 1253511) (lf 138549069389948) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 981902372551442516) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 7010609506107596963860) (lf 52232104501263) (lf 52232104501263)) (lf 1085498367919390896)) (node (node (lf 1812111379) (lf 1080976069681348684) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 1130485979371716622) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641372183) (lf 7231970443788607258660) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466033208)) (node (node (lf 14698111115) (lf 12215107638) (lf 14698111115) (lf 14698111115)) (node (lf 1548461) (lf 1130524463755657252) (lf 1548461) (lf 1548461)) (lf 69825364451407) (lf 3326231)) (node (node (lf 11476967587) (lf 119858847760436) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 5682263784414951669772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909355) (lf 3277145))) (node (node (node (lf 1812062219) (lf 1080958477495304236) (lf 1812062219) (lf 1812062219)) (node (lf 16040583345) (lf 139652339056726) (lf 16040583345) (lf 16040583345)) (node (lf 8781587041621250719886) (lf 6051252714582900473878) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023603)) (node (node (lf 10182981059645284720644) (lf 1089620) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772796951) (lf 1022420479438716948) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 999902477677985848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8389369917)) (node (node (lf 10805747853) (lf 15436333158) (lf 10805747853) (lf 10805747853)) (node (lf 1564831) (lf 1022431476434206768) (lf 1564831) (lf 1564831)) (lf 1144036915530023070) (lf 3457325)) (node (node (lf 8412526040113757855876) (lf 119858981978166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270277) (lf 7674539165976971395084) (lf 14564270277) (lf 14564270277)) (lf 2056395) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p23455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86401f807b05350bfe5878b0a85370a6c3c487ed0e92029a093c65d0b5e170c34c86110dea195417f85570b220f1c36d866300ee049c0a38141028a1e543c28b0b8dea294e531854d14711e56587878597862e145cc8b4b1616030c529821905361e144118795064a0c9c17d82e31ad62d7a529c6850cf20c5452989f5077227e2587c54b0a9228d2529cb7116460c145cc46638c0217d41e642ff8c0217d424982ff079b011c025828c8797037408642ff8dea1bcc36d8077024e143c0a38141028a15e41f18de9173a2e245a78b25161e2f2c1e583a707520db417f43cb950a29341e78a7085ff0d040188041018608646f486f30dce1bdc6f682ff148e29245298a150a9235741e682bb1b210bfe018840f05fe298450e8a770a9212b435d86631ab60ae46c742ff80820f3c1e58a2514ce36442a482ff1ab937b652d8a7f079e2a826f4c6f31bd237ae6f58a5b0ab629fa6f5c55d0abe29226f4c6f50de6379e5468de3949a15845384b7380b21cd4411878505350ace2d785c30b8217d415382b30cbd25de5458a430a8e29b2159c6790ce21b942fa86010de61bd449c8de30d0617fc1bc837f16e60a34105802b004e25dc1ef857f056637960a0811c96e719e433886e50dea1bcc32a86db019a0a1403b81270a1e051c0a0857d1bca2e745c48b25169e2dcc10c80c3060a0a6c1928dc10f09379637a86f31b172ab44c5ca8b0aba29f24b5cd8b0e790ace4b58501056525de24c80770a1e15f41f0848492d71bd437986830cf215fc1ef8501179625dc4c583cf12d5378e33c86710dca18042fa83a7028e035403b8047051d2a06350881b9052206c33647dd90461f72539c7630e8720ac3a14a5d83921f74527c8230ecd0ace37a86f305662a3c52e855b15010ace52782b314e5293e2ae8561149d1f5e36084e10fae16823e1c7c31bc320b439e4ddf819612026ecc14701a601da48fc347068a21920e2c6f50de619e433885b9152e1b940e2891f0a1e051c6ed8dd9150629d4532855d0a922d3c5a585790926155a6edc5f51bb5247e2dc85f5123e376e153865e923f17042e1865d1bb6035448f4ddd8e7a20b43ab41c58b720714153891f9bba0e9a48ec91f123a01da6eec37f12f9134e3e484d29bb724a449580769bb31bcc54c4949855e01da4a3c947129201da6ebc0cd00ed292e15383a68567157c52542b185660ac403b4dd58542191c14747a58f4a1ea43f54dd38de61b3c32487189b7f36fc38c47d590521f52403c6390912179c40384609ba31ea43d24dcf853e0a2a400c8151001365e377836f1b2d37366aa882e9b8b1bdc6e24dcb819602c26e4c5fb0d0e15026e3c3cf0b41371619b86770e0934f630f870485a3124c23f42cf880201da11cc6f704720cf469e82cf05a236b26a8c6f70e0e1c2433b8d509a771d8c3b0c82b0ec11cde3b4823b8e6e016211cc6f70c0608e411d8d3a9b871d9c6e0c8230f29201e40388330f791e663f687989b7f19fc19b48318c8e197a405c80b0bcd1cb639688309b7b1bdc11a8373067536ee05784809b6f18bc6db4db9845e0d546dbc0a104d91f8641f87e09b6b0f6c69b4db386ae1bdc31585550e111456321871c824b03b409245118a2201cc28a44ff8db2046c18c44f989fe19f427c44218842107401645a58b0e1692402c6d10e2d1cc639888050bcd36c638085e7105e20fc40247e9854e0e92397c72f0fd136be050826e8fc720cc3f14dad884a108c01644178836105c01644a389461f8a6d5c58d0b1e00b26d4c4b10ad2150a6d3c8370f7320543dc4da5895a151c2944da38db2046c1894da1869e0cda6cfc68b0a011ffe41487fe9b3b0d846b147d7900220543eb4d9b8bf217d41b883369b33179c3f388151015365e15d832e9b2b1f8441f882e9b27039c0834999932e266c39189989b230c9402c87970e6f204439b42f98076086c0ee81fa85df0bbc33b82f89b1f04c406f80f9039636363a68d8b905a1d926c4c4b10a79361e05e81c69b0b0b0c19b4d8385820c4a69bc6d71a6d13be27384ef0d1936062d383fb1ae135fe0ee81f89afb088c2e54d7b8c4e18842e4447588ea34d41f183e108da0eb42274d3587ea0fdc227447588ea34d26bcc6f7045e18126b8c04b1ae135de10c831e9aeb08ac3178d73883218123c1c82d0f0535c6105802b07c135be02683fb00ed35b60bf818505ed1dbe416876e9ad3012c6b44d6b8436012c0ee820a9ad3082c00b80768f6320ac3d84d678de61b1c6b246638dd2359c29683310fc2198c398882f0e01359e374879b0f461cc4397882f0fd214ac29686610bae1c026b2c65107021c626b1c6f10c4a1aac3824d6186f20e8a6afc40500ed357634d86eb0d7a12ac6adcd5b0e0220bc398879b102e0cbc2f1866c9ab7174c2ec8d598cda0cbc6abc81b10521e7a0b2c6530909058e0b181650059355641f879a89471cb4420449f893e01bc2514d399a72150a6a9c62d06c209b26a2c5850d4218546a24d518be20cda6a7c6d90d19353637a84190a81352e37a84b10aca107c29d4d498dea12c42b2841f0a85351e420879d90661e726a2c1e70b2d350e15d83329a830b24167820a9a7f1bb425685490a5120f641f883c9a7b1504345833c9a77150469cc4b7097200b269bc58b0c9a08242d44d3587620f922e3c6d30e3d17162e280750b8d) (q (ReplayFast.packedGroup 6 0x334e2aa8702998712bc2a5840d0a51315611285c891fb12b4155c40f0a510aa615582a900ed212626887cb0fc920fe258853a90570ee42c948298c221c0223ec5f708f9208e1d683e0904304dc6c847f5881a1fd240fc6a111f90a6e017829a900f102c403481d8dd2356a3ebc5870fad205637a8d3890231b046e3480b8de636fa23ac04d08e913ae33e84ea879701041e545a18b0e1682404c62f1b5d1fd63768da48b2716142c940f9806203e20f5c03303d507a601981e8877700d41dd4095805e025204bc02f012d02660178098821f0104087410d80820432088c0410221042e020810a81fb00c407e40a7807e029a101c043040503fe01880fe81f700c407d47f18dde350a1e8c04507a1168e2c385a28fa320fc40447c5907e1f423d6c8110f591de640887788ee320443b8474190221d023c3c8110f0d1d1e40887468f6720443e247ab90221eca3d4c8230f551dde41187768eb3208c3ac47818f521e023ecc7f10fb11f3e3f887ce8f771fc43dd47ef902a202a3c6c8290f191f2e41487ca8fdb20a43fa47a78f4e1fba3d7c7a70f5d1f1e3d387c68f6b1e9c3da477b8fda1dea3b9c7ed0ee5205e3f688488eeb20ac3ba466d904219b2407c81f0cd9203640e866c9013205c33645e7901e179a39cc80d0bcd1cce40485e680b31ce402c472b8e660162008c72b00212f2e1dc86130d3e10ec048826f03ca165a197c6ef065d0cd6377833486631bbc19843338dde0cca380c6e90e011c5637587148a5b1bb429645318dda14c2294c6ed0a5114ae376852a8a5f1bb429745958b0a16522cbc5850b2d119e0268466978701246f249038de6240a373c6f30dcd2e760238dca917b124c45e486b8c4221aa5ccc62f1b71049e3788126971308ac6ea45158de614525c2c6f11a792016379880496e30b246cd4b5f8072364a092c04902492d6637a8da8969f1bd46c44b4b8dee3612592c21b1afd2c8e10f8d8096171bcc6b2420b8096082a1f0c04d07c10f9602683e487bf01341ef43dd809a0f721f1c04d07c51c6e379871a8e331bcc38c471d8de61c7238bc6f30e2d1c7e379871e8b8f1bcc2e341f9807607e229fc6f50a7d14f637a853c867f1bdc19f45438dea150a29dc6f50a75150637a85408e0f1bc438341e38b1e078a1d9c58d076516a62c585a8823f012408f412180920482091c049024502c602380b0814700dc05141078072041a08ec049023907de01d81f683ff00ec0ff41fb807607ea0fec03b03f90f0601e83c0877f00f41df43c5807a0f121e1c03d07850f1e01e83c6866f1bdc19b43398dee0ce219dc6f706750cf637b833c8b3f16242cf470b8de21c2a384c6f10e111c1637887048e071bc43814089808e0222510c6e91441293e3748a4e915300ec45448338c4620ca581c6f51b912bd634680f515af17f42fd808f1b552b360ce81970106028a044c0cd08d60222233c46707620f7a044c0890161288637686ef14412a3e30a81e70499293e37686eb151d266e52c856114f9253636584fb0cea1b92493ca590abe2a2a483c1410dc922f63228415090122de6618c5505c6334a454c061003e07ea445c04900960c62435c6450926197a416c6450932197a3cdc6cd038b0454189405b824e01a401d805b007224dc2d7888b038a0d04177886a838b00e401d882d024e24dc2dc8907159a24a4032806900ce16bc0358d6900b60a9c323888b1ace266c14582270c06232445481c511120dbc52741c58d32161430c86e903ce0ae40e2859511fa0dbc3fa883f116e20a43cd88170d7620d4199866d0e02052c28f84a90a8a150445848a98d32161430c86e9117a22a44a682b70d86079c2ca88fd0fea20fc414879b102e20d46a1866d0e02052c28f84a90a8a1504493499b8d321864374836d13352b361538379074e074442c4a4f8c321ba434c899b9192226c0e2c22903ce0ae40e288fc920f20cc43b488b854e191c11a8373051635046d046858d9a1a12435c03700760d04483891f11160d244354907855a09c2275c67509d61b923c5c6990c22161437487f30f1620bc2cb82e9099a1c02481c6c70dcd23f62c287f30b291dfe40a877e91a7103c69f47c1902a1f02460c2d30d191e26354878890e3074442f47f7807200ec416478f8fee20543c74833806e00ec150822b04d520b61ad82ee90331fd4414877c8f2b355c3364789807200ec16082f48537016414d80988dcf190c38c468586f60c42300c37b074d071641f879b065d049e0938037007600f40e286010bfe376c32e826b0dce115c2a2893710ee184401c803b0d0a19c417a88188dcf16bc46c89370c26161437a86f30dce1bdc34c87890f29206634c85850dce226c1a481e70e021e142ca47db902a1fda3cac8c110e2234c483890311fa0d1c114863b081a152c6d847898d32184401c8037007600f42c286e70d0a19c41dc854d0b262b345818b590fea20a441a87010682092c17282f710c902a601f80a88b4318ec2d0473590461cd402c47858fea20a441a4127824e376a3aac82b0ea91e0e41988190cd91d3605784a08e93072452787588e7b030c0e746638fb60ace416874c824f19e433885c1038a0acc09386e4853b1cf43c1829c8b230d144d142ff93360d144d2429b9bc21cca093c65d0dea195409380b301a2033424e855705fe2e145cc8af515ae) (ReplayFast.packedGroup 6 0x3ce22cdc59b05f13d360158027078601cc0834f4b825603943a4810a8cc703ec3318506978703b45e14f4982523d1e06e8e849e8b12942508d8d8c42115a6afc1c91b1a03ea06bc0d71abd3d0e03f80a69cab18b43398e549e8304dc1904f3f810e36aa137c5fd04dd2d4e024804b1cf92bf657c8b5317160b9457e4f3d816e2bba137c26f1cf209b279dcaf7026a2d1a79cc301063d3cde1728e6e960f04e40988b069e6b00ec01b826e9e6702f403e80949cf316242c78e789e63051428c4f2f818e02e45774af99e5e2bfc16f8af89e5f0b841718b549e5b00d40198b569e5702f40628ad09e5300c401a8b009e230fe47884f23817a01f47914f278fde1e841994f258e86029a791c09512d60722790c75502153c7e5c98b8f08622b1a78ec12b02193c6e33d86870b16163427e84fb08da0f7a78cc5890b1e088c0fd4d7f8c260ee46bf4f179682132c5a34f1588e639fa157c2af0cbd3c4e2c4858d07853c462c5858d09da0f82787c4af1c353bf601c8efc9e1b19ec344838f06253c2e1fe83c29e130ff40688445094d3c1e2c4858b00c601842e44f058b12162c03580690b913c0e06884a09e0315844b34de38e1a37ac6f14eff96762ccc1718af69dfb03a40418daa9df716242c58ef980e601c42e44ef78ce61c0a77ac56f13053bce202865d1de3035c2524eef8d561c2a776c15f02b600b2775c64f0aee171a774c55d14393b9e2f485f1051d1f7e1d683c28f5b1eb43ef4b5f827a2d7a772c1dd03ed3b8e111859e9dc3189c1de859e8d271a4c2c94ed38d8e3b4a76fc0cf01ae114a0e1c049008e070a6fec415092637f276ec4190a753b6e0d8857e9c1b0d4c7064ed98d9a0c4a712ccc30a96389276bc58710213b563528b849da70ddc38c4ed18da21c6a767c3db0daa13da766c6af03ea0d641784ecb85920cda764c7ef10193b1e3ed87e69d8b3b0421d4ec38b2610dc760c7bb0ff13afe11181fe9d7b10041e34ebb856e1f423ebc3cf0fad3ae6160868c9d6f08a41974eb58cfe0bc2759c1f50c5209a2758c2c702060bca757c627089e115c06885bf0b7a01da756c4b11c013aae2e1805b00ed3aa64d889b50a922702753c49f094e033424246e18dc61b843464ea585c607a2751c5c91c5e173a22cc4590bde1142750c0f9063e3a7e3cc87508ea70fa41d580fb0ea60eea74ec7750405120e357859e88fb11f42414e9b8c921c7a74cc1df0c093a5e06b84a69d2b042c00782029d27055c29e4e918ca20e5438e47af8bd217dc22a47538f5e1d4a747c2c11ced367e36c811b1b3e13fa746c5ef0c0609a2745c62d08971ab43854317887e112c302430f862e19fc1874e7390022032064c0c91ce503c6078868c9d13135c2894e8781be03ea742c3cb0eae0acc07d4e838012025a3b9c7730ea13a061d688230b5a0f0a734c0f91cd2043239dc07d012a053c3b0873a9cff020406480b09cfb1a2433d83149cf7107c2b685429cf308840fd4e778d9a0c42167c03d059d39d62ce83c69ce702040514e7194ce152454249fd8d721adc4fe47a7817202dc666448d818a02ec616448b8916014c246475f8f4e1d7a411c3f5104539be0ed81e89cdb09640fc4e6b81f239a615987569ccf1ab41a982c30e0a17c419e4e65856e386a173c31d05cd398e1718c069b531a6c6d44e6186720cec33f85f90e31397e3098e3a9cbb103421d4dbf93ce2a4c0f389bc87170e2c6df4e5b81da047a72cc6d3070e1c6272bc62d1cab0d843824e5385920dc419b4db185920dc46d84e5183ce1a842ca4e4f856e206a726c5e50669380e1a68e029c1b1ab43824e0b86ee0d447058e0d0e09392e35286e49c931ad440d4e478d5a0d743824e4585820bc2721c22b04d93906115828e9c7f08ac3024e3d8da62c2a295c4ad0a5538ee1dc85969c731b543464dfd8c9637f22f0c5e10a51387634e86191c3938de363871a9c6b02040164e338ca21c5a718c0a103ea09c2717c6c90b5138b63648e229c2f0dcc70b4e2b853e0e92714c6cb1c45389e3638e2289c714142714e258c2e36ba711c6a90dc90d2e2fc834a9c4304f408e4e1f8e422a8a70ec3490e01386e2c386c3103538665518721154d385e11a834a9c2b0284317822b053e09b239bc737038d384e39a87449c2301d403885189c1f161c3618dca86630aec19841238282048a706c5e90be2202a705c66f0cee1c642fc83369b7f194411a880a86ab0d546df426384c61812704c2b30e55381e0fa86290b3d37de20c8df69c0b05847004e03845e0cda700c4190aa215026ffc1ed04d137f61ed847a86970d2c5a54dfb8d9e192438b4df986e636c26fbc62f014211526fac6a3103537ce1a78dbc9be3008c1694def83c207da11cc161069e08e26f6c693095e14144244ddb8d4a376a6f4c3bb0f5e01626f2c6250d561c0a6edc3630aa61c1a6eac3410e01372e397880e90930ee44244dc98d4a371e20386e49b7f08bc19e477b8ef6080a6dcc28f052208cc10547d5895e141469f84e10faa1f926d8c235066d20ae309882a9093151c42487f49b5f36543804da98c321c026d2c6a905e5368604380b09b370d8c3844d938d8e1c5a6c8c2a51b130a8c03b4d8587023606328871c9aff164c6b4c4d11acb1f3c3fc4d5b86c6358a6abc62b0a9e1c0a6a1c62b0e09350632788049a7b155469cc62b0e11))) (q (ReplayFast.packedGroup 6 0x64e07b809103253fb634f87db105507b621284231b3a00b40f682f09c8b1aa472240d9815603627f5c6150b253b067608e5c9fd312c43464fe78c7a1cc272ec5471cb93f9601583bd07090b36166802c9fab1a547ea4fe38ca6107c302469387721a4a7f0c20906213f7e1dc8ec50d253f7634a83b90d2635966b284d48337135404880f703353f6e06481949f9f3f3c7e04fd98d82206a7ebc7ed0e653f562c386b51f553f4e11387ee9f9f1bbc3f287eb103637442f183349f83151c7e04d99881e14ba35bc547081a36622e3c03b006e099a1c8c6510722171a241cfcf09050ebe1d78fce89c71adc2714fd19c0e3f3e20083be9f9b105422a4029805205a27e5c0f102d135ce3108d729f93151c2cb4e4f8d72393a7e3c0cf014536666cc8fc09f8b186c3f741f383e60bba7e1c4cd18d51106220844d0c093eb60488fac8b2f1a7c1dc85971f8312b4206852e9f7b151c7de4fbf8fa21fca2cbcec70b2d3ef634f8609095a0ee420685931d8e14ba7ddc19d019e2b327dcc1f100593ede0a281069f6b01341ec802c9f67081c75f81e29f6312b42974faf8092011c0e04b9d85162e741494fad8c1e093a7d5c6ed095a1e0a7a8c6c50b0e0f3c7a8880f061213963ec84e49dc702bc0df43858b3e3b8c0fb42c985920e1419f4dbb8ca636ea7d4c2ad0c46197a75ac66f1d6937fe1168dfe823f039c08f4dad8542188c13481e50c221a642ca42c78d160b1c6d685429f4f3e94776853d0a7e12e4212802c9f4b12dc211853a9f471064050862f08ad3e8621184251dda00b408181969e4f3c9c345853a9e4f14fc29d8675096e0bc40f68eec9cb3187c373866f0e0917e63778f26870f39642fc83869f3f1b1c38c4f9b8456188c3024f979a6e0f761fd83dc9f2b1c2438385e90cde1c627c2c3431f093e460ab8542845f18b41178dc49d6f0ae41a18eb68d431a843d087db0b293e1615c8229065e1e843bf8a8f052a0e827a8c5871ea13aae2e08eaa811b17fc04647ad87e21eb2772c3e91dc903ce09680f29abf04c46af4ea182663a823eac6b70fa9201e306880683eb0d940fa474981ca1d22774cee9143d212634f88489b1f00c46c74e31857638c279bc12f1f2103fe09980fe9dd704cc7a7445d8176117221fc12f087d3b861078f369d4b085c7524e8188023a0270fc7231c3d204631e88109daf1b3c7ca43bb84460eea0aec36902b90f0620083c09cdf083c73746938c121a4a137c5eb04dd39b631e8ed69c2b088473647a781761e9a246c0c709191f7e1af8e14879704a41e545a18d7616821fac3f50fbd3b361c98eea9d970ffc7894e9b8d9e3a6a703c6af1c0d119e1fb8466824f17b40934b2580762c92721c653015e0a4a718c22906de0cba046c0f1011a05a21c3c3871d9536761638f848cc704d4331480b8542390a118c36b0e1107d635781f510123b84118822d005a0b1c08182f68d2310642a8853e8c87157c29645d59f3629942ea89b10c32183c5368a690d563e622eacd9d14da182c5348f9714de190c2ea8a17045e0d341bb880a8bab3e7c3d08f9b14ca3674536860b14d20ab47cb8a6f0b7229ac30385ab14ce1ad43488617146a17542e985d91c623b34406832f06da3dec28a8a61095e298c2b789709f3f3674536860b14d23e6c53282ad1f2e29bc2d58a670c2e28d44358a470ba61744400881114c23e763688b0a9d9b0aec15c89f91d9a2762718c341068a38c44ec4f979b3a29b43058a691f3629943908f969b3b3e6c6ce8a649f37181c30a86130c2226c451a8a6d06c2155438447a58f4a0cca7ccc36317093b361608ecc9f2f16e45354f958aea3a6a7c9c22103ed0c2e3c1879106150f8e1fb846d07c53e4626e80e5021d36860668473035e368273ac65308fd1ea62008e74877716740fd4007806a1ea439a8007077512162fc8603090903fe17180fe9f1f0dfc0de4f8d80420f0a7c5ce9f01fd3a5e32e8e969f1319741d440d7844a035a045c08d011618127c3c23300593e16162802c89171f1c2454f8380f6029a7c0c1c91e4b3c943b14f7f88e603342504f7d8c2e10342a584368f5b1eb41dd4f7b8da21b9a0aec555089505660ae81591b553de63108415050222f27bbc40b086d3dd633a867d0dc913ae27c86cb09d613da148c3f707bd0a2614885f905113dce38386a50d5a27a27b8c9670aea29227b7c9610aee2852777c6251ddd380e3928aa486e30b241b88e0288a3114422a86270fbd20fe2b4883e9edb15bc38d4f6b9bc23d72079c3231b86042a078c0f301e13da603d80b5012d1dee3bd875c9eab04ac7aa4f15836a3c5274fce9f064d09c60a3851884cf099c2f882709ecf101c28c47ad8f5a141a7b2c40107853d8e1fd83e09ec30eb41fa83be9ebf030421880969ebb01f404b474982561d240864dc38f321d72431c0b50151071e0e38dc306492186431886100ed145e20185169eb7005400e80769eb307841694f578026006c03b4f5580821cda7a9c40301aa12827a8c7830ffa1692772c045075637a2743c1311d0d0f062ce83c088bb1174054421b84363b92157c623055d3a2e327871e9a831054329847a961f15c46a0436786ce3a2a529c3af078925de5878a5312ed2c3e5878976850309dc14086049cb706b472d443f89ba0432042c0d1087e02140514f4f81be0b8c07c4f398426) (q (ReplayFast.packedGroup 6 0x1c22706c69510552f0e36a83db1d9e2f0c280471d8c9e15dc38e4b4b8e4a289a1a9c353169617c4706507b8c2a1ce283ac2a710d540e62a28de4903320645474e99852a0e9a3c7c72515310ba60f38e510f1e0ba2418c2a71061134e15386470cbe110c21e859f1d320e121c3c695095614143e884d286cf40e43928367070e0d8c6d8836320fa289a777ceef20ca2a4a81aca8715061aac5c24d6586ae40d21b3d0390e4a0d9a445c37b1b450d9e1b39075095a0e1c1b190390d661bac34a888b20f635942c2907f13ce3f7c15c89bd0fa218b43f98ffea0ff0e1c1b1907d86f20a9c1d04d6586c62a4c4be81d106f61fa2445c387111615542a2836720ea12b41b1869505821ab45c282f305e228fc07b81e520f63594549488b86ce41d4256838706c640e434a8eef20ca2a4c44589e71fbe26f4801c62d0e113ffe3ef829f045628fc13486131ffd222e1b190651dde2a4c25682c102ba1ab44458a3f05e61fe41dc854701ee1f3c26a4367a0721c941b3836d070e154c1b18eef20ca2a4c38487070c0e18b435689bd20e6279a445c36320ca3bbc54982c102ba1ab41b48a3f0c0e3ffc178444b84521fba1b3d0390e4a0e1c2a983631dde4194549836713ce0ae438387090cea17bc303862d0a8226f46df814b04520d0c350833286cf154c1b190651dde0d9c16086ad11160da480185ef05e2055c59285410cfa1c6a1b4c369089541ee6ad8386a0eb40e483a90798e4a2a1a83bcdbb0c060a3a83ac38706f241ba839ceb703ce1a82837c36320dd41c615683a0a0df25e4836c1d10fd141a63759068a0d7187c72350698b0e18ec7644fdf85721acc37585850c2a20343ed8e509fbb358c54c41938c1a10342568fbd1fba3f7c0a58192a0730e1c81c837b03a2419e1b183a2a0cb187c38450639a7a291282fc3630d5a1aac4f68a990c2a079c6d98d51148a15142cb50399c7a261a801c3630aa63bbc16086ad20720bcc1789003164a0c3a82dcd550fe5222e25886d90aa60b04356888a8e370b0418846d38aa61ab41b487068c6718fc38a438786f2417c1c38aad0e4a2a9482d8984870f417c369837d0e321c6c6e986330c9e156454f8a59070e40a453e84ab0a0a1f5a1c3d05f20c628ac1a78386a0c7417c369837d0e32193c6e9871b20c62a2c25686ed153e1ad42c38a590d2a27ac4c282b90aea1e0c53e87fd1cd9418e82f837d06b641861d181d11309417e1bc87210e4e38f436d8e1920bb261c82dc1d1149535665da8d58a0b3191c37a86212035415e2d58a98a0ab0d7c15683a4a0a715b47715051854e0a22827cd4b02e23522826c5511db9412e1de83b2a093057c2128542a0770ab43118b89045640ea7f3c5871fcd411e1ad83a2a08b15744ba4fa38aa23e8a821ca5514f22a6c207855b0fab0f3c3ea50418c121fba81fc0ab051140f6369837d0dcd3a4674889ce86ab05841aa42cd85f20a32165c2cb05992d3e0ab8b4e9b5b08ac6d6503b9cfe09b281cc55306cd159e2fb85669d23279c24489d28ebf15bc74845638ebe158a782c41f0ada14fa5a7c569169d120e807848291171bd4445868d0b1a163c5818f051dd940de29d817d0a8540d62a987070cea19dc81a45678962159c2a1503582c2154c19e86030a813f4e30f85530e11047e09e811e97971ee43ed85850c263f4c5e550338b5620ac51150318e4a26f2762c3b913c537b62ae8dec9d1b02bc1444e3b8c260ee430f86f10c8e0a8471f822b08123a3413681e501223b1471d4fbf8b0a184c7df8e3a9acb0ee43098d651c7540be4b183b912f934e62a78d38a05b1c944f348fd8abe23f22f1c6ef0f3a178a80ccb0320321502780cf0112e940ae37a86471ae912ce46485590abe285420a86530965128e25182aa9f3739243cf4f8793be27b42af89d29ef3261c4bc855f12cd249e4938aac8d07191c7cd44f98142066225acf7910d512ce27d84f90d061a1c25a84b3009a3e1a814c6d10ace1c6a1c9c6d307263db2813c5750e35393e4e58e4f13e5409628289b282bb18ac0ae502389360f0a810c6730e09407e2b388048bc7178c3c14f718ab229c44698f70a03b055c348501b883215447008b03203312dc25c8f879f0e18127e6c62109263f3280bc9fb1ffa27da2b8cf7112ce15c44ba4f718aee3dc20cdc4ad1f820ee40a5819b1cb94056249841508a536de150822b1b6d39ae06e81291cd53a2e2bb8e8aa027209475dc6b91d7538fe3168e551c7d0f1e1ff83c6a01b1b44328900c872b0e542bb8e9aa02313bc288500d8aea40327e7c4ad1f9d403e01e803b0b3d3ee62ac852889073ee42414d698d2a0ee46b48692a01b0e5438f4849895a2122805ca0f0a8e287a804c41908a910de41b83b90f7210da724c5871c91401e2fd868c9ff30aec34d8ff8858f0b1416350059b3a1a321dfc5bd077d400e082811e8cd31a6c37484ab1fb1178e2f18669065d400620f853e9ff312ac7fc4fff83ca38ea7fec55b11a514ae2a4852a9f6315247d84ffb8cea15027bbc3b91eed0b262cc863082cf059c164438987120cea7f7c3b91fdd3fe6362881c9fef012c02685a89b3312b46cc4439881a10e27fac6350d6a168a054c0a914e729cc0e44ff381be03e2735ce6b021513963608587081e156c1e784e50e713f662c38fd89f0f08dc7c34ff18d8a206a7f7c4d51cba) (ReplayFast.packedGroup 6 0x736258856517863522008c36700220bf418381cd057a28242b5836713fe14546e98f7b0ab2280c4fd895f0aee27dc20787d4857b004417e81cd060e0aec15e841315150af600882fd057a073418382bf1ba640343938d85150e15dc82142bf8e4e260215ec2bb0d72073418386ef0d2a195428a82bf1ba63dec2ac84ad0826152415e83870aee122c1538410891720d4417881b0fc21782208c1d120aa0e941a08da90e0226ec4d685d11ea10e1e2ac857b12fe0a9c70d886b0fca330c4b142bd92ea29dc7078f70839b0d9c15e83070d2a1ae41b78987155a2a341c384bc8397072c02781cc870f15241538387082236a438089c30c2e1f7c5224411868207441d24387895a0aec37788351c36206c2458aa0860f0d9c183838709ee28244fd84ab0a0a10442b5c7271409104628a8dd30ab215ac501841113ed13de1c3830709ee1d7c4c244f78d2a1bbc15d84f70e4e1d7c4c044f78a2a374c2ac856b0ade25fc4ba89670956138e31e8f50870f0d9c15e830706de2ab453f84bd09560dbc4c382bb0d721bbc34a84e315423f6441a838689c71bbc1c388351036122e2c29056870f0a9c49e893b03a2055c82a83a520b2270c1a08a450a9a36a2183c367060e28241b78985201a2ab2183d029097a0d9c196836f20b90bf600883670d2a28ac4f986e90d72138427b8a1f095a122c28a83871ef6156418382fd143a138c28287c5104a1b7a245c48b145513de24585150ade2582270c57114550a3e32983db02ca121423e8415051e101474b43ff8daa15a4258850109ee045c7b342bd865a2822008c011057a28ac1ff8a1d095614143938721144e28b428a8dd30ab215ac5128a15082318f43eb43ff857a28ac00890290ae10b9e144821f1b710af600883670db61bbc15e841105ce282455686b907fe144453e87250fb22a943cf898503a24154830907d138112fe0e883a287ff0b9c2088aad0e4a2a9425f83ff138112fe1738411155a1c94552836714121ad454f866514b218fc25f8a4309c20d041ad8e3113d61e8418e8b8d210512fe2a884be8d6b10441738aad06ce28242c3863b097e154452186b5068205f47188d490f42420c52c46b585ce10445568725154a13868368984897f2d3c4c242e788220af427082e7097b1b6c3938e1885cf1c8417387d313850b9e1a382e7173e0d6c4f6831d17190ffe1af905503a2413c81d42e78d721bbc34a86db04520d1c197879f1ba21e3440d883b1b5212f425f84c107fe0d6c17389ec87ff34346858c5f07fe3cc2270c41106ce0cb2208c2bd0dde0d9c34a8dd3205210442708a9f14fa27f425587830ffa204452c856b1b09138636d90290a22374c20886ef0d2a138435c87270d6a29e425585050fa21fcc3e4881d137a0d7c68683450dfe279c69384d10aa20ed451f8e071c1a2a4a40ec6ef04520d1c6ac46b58dde138435c90291ba61b9c28a867d0ad615bc35a89590fa70d7c83846b58db6144420886ef0d2a08a41a3832f0f421e7c6e887d9103620ec53b8a491b5218f47e284bd098228dc6868c6b02ea3802270d0291ba610441b38695140627ec35a84ab0a0a1e0c3e98727140a14542ac856b09c20f3c4fb47d98d2a41fa332c4b10aca35240ab8bc28bb708ac75942bd86ce0aec50482bd20520cb63908a0a857b0d9c15d82b9138e0d6c36d851113f614146868727068e1bfc1968a05133e32e469340118022288415e8a2b143e0e1c2b8c72114590e1e2568a2b0d2a374c5128e490fca0e1c245c727144d0e1e7bd8515143a3ff47b742bd857a1ae40088a210d2a0e1c54584ad08262ab43928985154a074482a89c10ae2122c2ed8587176e2a7c49385568bb712b440d879f1c620d041d1448b951612b42454571930a074482a89c104522ab454586b912ee122c28e8927066a3e6c54f448b930a074482a89c1091627ac75b879f1ba2206c42385db0e29122e4c281d106b61fa2209c4ad0d721a546e98a9f1faa1f4c3fe882708262a947fa8b0b1b0a1b442ac8a7d0a0a138c18286de8827374c54f86b91ef6145453e85590a0a13844c283cf0aee29621c3c6b90d2a1c9c3908387154e2a342568549103a0d041a3907113850e1e35c8695057e12b42a4881d06820d1c1c389bd130207447154387895a1a5435c8549103a0d1c1a283411ba63dec2088387132a256c0e8905488231b6c2888587176a141453b43878a2a1564373867f0cde15242568695101e1cbc4698571070e03dc17942bf9ba61ae434a8a87150a3dec28a858714e215642558505101e25e43ec857709c20f3c52642bd802228841b38695141227fc25687270e4228145058dd31ef614545018e490fca405c2bb895e80230d9c6fe86db20220afc15d82bd1456231c46585490e4e1c845138a2d1ba63dec28a8a250a2228742ac85051a4e155c21386650fa61f8c7fe8d3f142a104c20884930022122c69246658a0a156415d86650cd613841e78f6ea0230d9c6fe82b50db628244f985490572271c1ad87270e42281450586e70a2a1bcc7bd866f0cf640444fd85051a4e34341a3832d133e32e665c817120a937f650f82bb13fd249e5568559124e15746fe8a7ca10b0d5c0aa833aa1071bbc1148fc4a10310642a7883e9f8b102c7e2507f895614145da881aa0fb0d047184ecf895a18fc38a88410fc6178c47e83410a8a)))) (q (q (ReplayFast.packedGroup 6 0x440e98a0b07a627fc2568f9d13f614140558a0506c610447ca8d6313ea15146b48a00861b0d8c18643d9853e176a173c0111ab6074c05586db05ce2a6418ecdd30b890b9e18e82e703a602ac00883d91ba60ffa208c3630aaa3e521ffc6db0b890f6625682bb0d2a1bbc35c85850fa21fcc1b18aa70d26418a18ec2e705761ae40e980ab0dde004434a8363063a0f4c5468a831f2a16142aa8a390d261fcc3e88f9d08c90f4e008836303a6154c7ca84bf130d0c761b18aa7150e0c362a98f9483a702ac1b3830d0e4a00441b180111ac602ac34a82e70d66074c54384ad05761bbc0088a930b0a1f443f9831d137a18b47ff431d895a0aec34a86ef0d6616143e887f310361edc3cf86151fbe38c44f3815d147e0ee472f824b1cb9074e055836703a60c363928a0485fb0ffc16282c707b2058a15ec4b11c71074e0088d5b01561c9454982e706de00442a983630e121c1c31686ad20623e144f340ab80220bf405581d3002102ae1b380110a22187c72382e70d2a0c3405589c7133e27fc2568fdf1ab62802055c0111ab602aa0e6c58909a502ae173836f05760c343598367002214440e6861f1c8e1a5415e831d015641bc256838712f90c764f289df13c6273c4ca84ad0c2a10341149068857b0b9c1b7830d0022144430f8e4707a60c74153886b1d7e0af42568a83136a079c66d43d38d661c3430f8e470d2a41d41e9430d80220a3e2a98306839b00446e981cd03a7419c0e88986839b004430f8e4705ce1bbc1b386950d66074c4e382b9039a27fc256828f06c615546b189f514020c2e2c287d10fe620aa0e6c2e706ce00440e98695039a27ec2558553051f187c72389c720ca37941b08a011fbe267a0e6c6db0399074e0088d5b03a60a3c23280111ba60c34173836f05761acc320861f1c8e1bbc34a84130616206c3cf84b31d6e104424984f70a230d8483844f7937226cc6f689a8882311947d48410896727744f18ded054e21ac4e74465895a12ac538441185ce0dbc209831d05761acc208830a88271b6c2888585176a141453a44118dde1a547d5881b104e1e7c36f8eb720490c3636d851105ce0dbc35980110c3e1a542bc8de31a521414538841114910a3e0e986410b16004430f86f1051e107c3028227061a16ac36d851105ce0dbc15d86b30dde1a5420987a10f3e1f6c3ec8a37105629d2209c2e70022365c1a08fd2851f004430f8413054e0a3a209c6db03a61444173836f05761acc320858b00221bbc37884190a9e355c6b990650cea089c1a0853b1b2e15643cf8dd10fb2211c3198a48857b1acc008861f05ce1a54185841105790f4e1b782bb1f0e274c76789de870f1bbc2c287d10cda1fcc6e8882b1d6e26a215eca511fbe26b2147c6410cbe16c41c384a083a7190436a8ff70022187c1b386db054e16ac32f85b10b660e1c0e682bd051e0f4c35980110c3e391c17386950616104447689d314a201dc7ef81d3135a0d841d2441186de0aec2af8ece861741bc00842bd8db60d9c00881cd0c3e19042d586d505ce0dbc15d86b31ba6391c3778695057a0f6c2d4820120de256c4be831d0b0a12b418542bd86de15fc7bc8bb9057a0f4e256906e857b0dbc15d86ef1036210c38a863f12cd073630f82a70c82197c1c385b1039a0a3c1ff90810579073630f85b10c820a9c32f81cd061a12821c3c0d5074d0c362a7830786c64192173c01105ce374c18386db1ab61712183c01105ce0bf61b18e5885cf0d9c0088695145a0bf418382e7061a28742558b4b144a18ec4f989610dd6187c15380ab1c8e21ac4e58a15056e15847a842e7945a0c1c1b3896100221a5450f84ad1696289431d85870dd6187c15386470156197c723849305ce121c7278a15014a1efc2af840f08c50c364b09081169602ae30f82a70c8e197c05582e7080a1d32183c36713e628b44b086eb00221a541838a1f095a0c3450a828f070e2872186ca2d16960c1c50f840f145a157c31f84ad06ce27cc32686eb0d72004434a861f054e0c3432f8e470b56121c4e58a23056e161475d880d101e1fcc3e0872f08c614a405284c517123fac4d1430786ce27cc51686eb00221a541838a1d09560e1e2828b4b061b1ae430f8e470b56272c511831d0b0a404c36f4307945a258400886db051e0ffc84083d316960af630f82bc85fb28b417e8b4a851f15cc057828e85fb28b4375836713e61ae400886950c3e391c4e5831d056e0c1c50f84ad070e0bf451285870c760c2c1868201142a0a9c14480af12c10e1e5168307143e0d9c4f980110c3e391c4e582b70dd61ae436d8511143a3ba43ec85050fca34a43fa857920ea283a186c6eb13e61ae42af87151086210472787e30b0a0aac81c8a2285fb1b543208307143e12b41b389f30022187c72389cb056e0c7437586b90d2a0a9c2d5865f1446121c2c28fab06160bf43c887bd104e0804507830d0dbe0a242d4886b0212140c05283c9142a12cc31f8464860f004430f8367119223343788307054e191c32f840505ce03344b080af094210642a78d57203219d40d7853a815701b40558db8860f0d9c4f980110c3e391c4e5831d0db60c1c2888a1d0a0a3402183c0110db6258484083ff141e3d8415f85ab14460ee42a98d2085fb0d9c4f986951d761fcc81942bf8a8a2d3a15ec641054e197c2d3903f0941) (q (ReplayFast.packedGroup 6 0x153413386110d1e26fc1208701068e179670b8a2884831aa4535826714823fb441b41f38bca09020cdc6a914d621043968267173e1844347867503361c0465c854d1512290470081571305066e354835b14d621043f18267173e184417686ad0d1e1bfc0f98a8911fa295c83a8a8914d621043f188430f9621143dc8557033629020f9c6a914d621143ed826703e61ef452041f38d5224cc49a8b9f0cea38140f98a29068e26fa23bc60308ee0a4a661cb0f14ad32e62a48a6a98d7234c2a48dae98bf15442274b9997321fd25e1c3b91d821f4a5dcc7710f2d1e5637582bb0f2a365a176c2ed0d52387c5cf4b4b86f62d2a176c2ed176f19bc5854bb58aa215ea5cfc6ad0d522aa25cccfed0fcd07ce33a81f31c011f562a687bd0f0a1c021fec4ad1fdd0bb63548aaa85530e0c7b642678d521abc54a80110d5e29920f9c55106b602843ea8fa307fa07cc0ce82ed020a0aa413341f386b6075c0ec81f2971b191c3eb4b8987021b9a5a7c3790cee19bc7f04b4b83a2411a21dc3830dcd0906120843a94ef1fd476387d2949b15446a54a4987f20f82045c08b1f95288620f8164943b154c6cd49fd8d4a334a4f2c1571cf5249e1c1890291970e0c71b48c78d9a1b92415c6a51f311e0e11987d889ff0adc351878287ab046c36c8573015e0e3c0e0882b07aa081427f84fb0d160c4a27fc14700ee0fe4201847c87ab0e3c2b98d9f09fe390c1ea8237059520ae057865301aa034c83b48058aea20123bbc47b08fe02bc2be47598eb21ddc74a48278c3e2096352870281fb04d406f80fc903b1054408c493089d0e2611a815507111ff6257855b05551fa620687ee8fc3189c7f247d98dea3f8a3ebc6f51ae50f661ac83d8882f1af420b47d58aa237da3e9c69f1cbd1f2636890268f8b188480a47bf8de238fa3dec69f10551ede30a8e508f231b34725478f853e0ea23c6c1d10da91d7633385f88e9b1b3c585470986be38aa36fc3830ade145236ac37f0fd1175e20184a0846318b411845d3895a152424587010ba6175c40d87e51a7d1ad620782291d911ace249847a8d43088c177469386c634f2332c3431389190611083a88bc70e0c6e945e18c4a403a2eec35b03ae0d9a2edc15716b2108c2fb86030bde0d6c2b484b1209207441568f35079a37fc1bf81190059059605781648ba30e0c76b45b381ba39a2269c79d0fc6134a294c63b0fdd14460e8837f0ae63b8a282c6f50b1619346ba44d39c9a14c2251c6ef0452183c3f7408981121412241c4830abe128a166c49b0b95064e249883081131c9429485b309a614a46b186f10e4a064c4ec8a690686187c5c289b10ce61444156822b1062191c341837f04d2022416644d38e4a14a426985b38d5a16ca269c72509a6064c53444d389a6064c4d8851106fe25c2269c5291c62358c0c989d909a629922d9c193170a29a22d8c75d021915c6057837f053e194c720456b9ba2211c3d1872f095e157438a85dd0a61159e1bf828a81fb382407e452986c614160c984f98e4229b227bc5e31081134e0f386150d41120e31f855f0e29105e31f85610e290ffe03381051f750ef6310883083e705ac0f98076870f0ea413c83a286cf0a9c1d440ad82a602b40df411982a204640de433b813a106c22a428f8c4e105c147802c861704f4090428f877a113a008c01106c60ffa008c36703260044147838114150a3e1b3819307fe34f44fa8d6314020a3c4ff84ad0dda004434a86b30e4a281430f8e47138e0dcc4f982b906150a3e1b3819307fe0a3c5058d63140234e44fa86130022382c4f9836d0676154c4cf87070d5a41cc4e3428f87fe0d9c0c98725051e281219cc567203d0bf63578482857b15a437a82fd0b160af20c9c19306e6004219bc723150d0b9e00e8336832700441c0801103260dfc173898683270ce4256819305760ffc1b18d3d0d72004434a837f20ca151430f8e471ac60db44b1895b12fa38ec1c3433980220e040c983ff06720d8c269855320f22a32269c01106da1c1c38486ad0c0e18b426984f720e640c44e144f7a05a27b2269cd630f1e3bba19cc3631a7a00441b686950caa0a3c30f9065206a28e472385450c26277c71d90731369064e1ff83631a7a358c5118a0f0672287c80586ed095a134c513819303a22582269cd631446161434a861f1c8e272c75d87f31c190ce61ff8011051e0ce41c18960897b1d8c0e544b383a20ea21ffc011070200441bf83fe882709b47d484051e050e2e1c5832e87ff26143908986871737343804353927a1c8449c433b86be154c8014339969628b2196c55109f108be7da85a880230d9c008822f065a28247058a0b0e4a104c502432d80220cb41a7838a865b0d9c196822f80220d3c117433780be041a117c011071600441ff8351045e0d4c00883ff06a20cdc33b8b85154e350c5228339067617c4382433986a600441ff8351029605845468fbd1fb90cde1a989c300220ffc1a88337067217c40a58161151a417c38243538dd600441ff83510d721a541a984b3095a1c941178d631b66104c4f38a931b7e28fc15b8fbe88270d4420944b380220ffc1a887251aa2154c54384138c3e08d46e2435380220d4c1ff4411855a2e621ffc3d300220a9c1a783a087a712f47018aac85cf1c944c041d38092011c0dc40ab8a3213f2008c2e706ce) (ReplayFast.packedGroup 6 0x57439784130c86295c21c840d20ea290221cc619068e08a4297852d0cc219ac389838a8827058c5518aab0c321a3c514834704521bbc4c181d10daa0d6c4f482b90d3a38741c588370e1e1c4c388848b0cce149c3f7438193060e043ef8a40870307441ac838102c61b5455143dd8ffa295a1c0c9830a960574397836114ae1ff48068a7a86c30e0c38e43558b1616242e542c79c3e188c0ae87bb06be36dc1aa88311482024424386170a9610e215fc6d315510af615f856909621a3c5148935126640740ab8a4114d627945ac86170d36295c2fd8701106e20bc6aa836113d2064c15e82c7153a0f642c3863d0da2420c55589bf0bb6387a1b0c1570ad240743478a290e5a3adc4df900d1556387c1af8412856b1a6c53541cd868e38c20b1c723155505763478a2902c60ad45548e1f155605741a389bf06820a7c1c083a082bb0ad455481631c3e2aac1b089bf04560e042d2820102ba200c3d1868f145207345858dd3065e1ac454e85df0b450d863d1815d0d1e28a4114832f07ba281c718836087bb058c15a8aa91c7a387c55542b58ff20d8c3498d63107d05763478a290576281c0ae8e3d155505763478a29057227a40c982b502c61fe470f8aa91c8e05741ae862514820bc454a81e50fa629aa1b0c1cd1555058e1538361152a1874418840502c626fc11589830ae21f7c2d4416382c62a241b08a951ab62aa42d58a9d07ba27a41ad878d13050f763478a29068e08a42c387a310721bbc15c8e1d0d3a3adc19981cd0a3e2aac35d880e86c30a9c32387f907ba17bc3018831080a125c554906b0b7626fc11883611cae354c21e82690b363c0c235828c892f1fe424b880b137d125e1ee840902c62a2415388390d1e28a411b8347092e168452b886b14810f760b18a8910721fe43478a2907ba290428289bf0b762aa41a385a08b7741ac3db89e88b43184c34c854b0e0114161ee8a410c26058c544864710721fe43df8aa91b5a1a642a58dd487bb058c54482a70d1e28a44358a57081e125c11b87df137d08de2c286ef045241ea0b1c2a70c8e20e43fc868f145224d449986f50a0a26fc11b83dd1482188420c8831093612740b18a950c2a1edc4f4906b15521aa41a386990e023fac2a283b5203205b47a2416387ba290420c823714ae191c4018935126616242d587d7153a08cc7368a7b203e12c455585a10792260c825816287bb08dc52b84970d1e28a428289bf04521bbc30d840b07ba1ce454a85870b562a7224bc63f0c7a2aac3a68a9c846f1a3c5148505137e0a9c41c886b1482186c11b861d0c3e2a545548699068e1f8a11bc2a710d6290428289bf0f461fe449a8933106220b424b896d046608dc5a789e90bba01dc2dd896e969f107c3478a29045224d449982b906860ccc0a588150ada260a4b7c7f9054e21ac41fc83f148125b63ec8589107f2a543de8a6a8a0b1fe4311822b0a0a1f642c48e55152a2aa4405c35f1b5914163238fa9080a08ac31182a7100624d44998a570b5240ac282858d0b1e162454e85cb1cda088c10f8a7b04d60a340b18e7e8b533c0c1af826c88270ab43118d490962150c30185f70832104a1eec5850c26102c39c43b18b520ec41ee47ff86da1c7218ec31d0f931a3c0e68a28863b1f245548e591ac60c723e4c68f145227a415c86ef0d3a1ffc4df8eb70f921e7a3ffc29f07411f2671e8a07161613945448ef51b011bee11181f88a47161c70d85230fdd1bce6e98a9c8d1f260c328c1551be5190e20786428b4b19446e744e58da21b3c53d8f0f1539112e041802c87b31bd47f441cd8de61bbc1b68dd310162a742ac89830b0e15bc3e48577151229ec52b840f095e18f471e8a070576138c34781cd15521bec34c869d0dfa2a544f482ab07b21f9c22589be839b18f41e786c1095e103c2c386ef1cae26fc11481cd0e6613943ff83090b49073672b89bf0c0e1854307861b0e06391c54a8aa3039a2902405c36d1b011cb634e83450572290430b872d0fc71c042a68a6a8e5b0db441b882f0e5a2aac4c181d120a6295c31f840b0c2e1bbc70f9055137e08a48418fe70b0a2a742d58a948e5b20d41b6902914f6260c2b78e9b153a19a453546b38d662c2c55546b3926a24cc82c8e1e8d5b064c01d803905e90af60c982bc85fb109420c82fc85830b04445459398c613346874241882a1aca0c9c193002209021dbc3b70b25090635682410cde2e2453446ad8e5a1ab4536472d8e4e064a38dc3fb07bd1abe0b883a88d530d6c1d445e58832188462f43558c46202a194c44f0322114a120c24103260bb60088a6e8113285c04489f8859b25bc2ae896c82c710640b18b5884cf0dec1d14241832600443568a6d0e42064a102c17b089d066e20c8551107d064e5db86a915560bb435482410c42066c0c98a5683371aa40cd824105da1884357866f0c7e099c1948a0706f22d3c38d8205059a20c2194c6bf0e2a0dbc2f242678d52090433a85590abe4134544424184ce2e7c30886a90d1e29ac52087d50d520ca454489830d520bb4120862304ce2e7c3748a6b148215341ad83550ae2295a1aac40d0c7e23f45e587e686530bb4120862306b62e7c3548a6b148215340cd86e904ce161434786770cea0d54514898313ca176c52b8a7b0c7e102c35e84ab082e2f2c194880c84832e7c3548a6b1482))) (q (ReplayFast.packedGroup 6 0x2ada3afcf1715ed1d7638281890e05192634f86488c6b18d45c041598bfa1a240ac474d8e5a270a39cc2af141515ae2f58830855f15ac15786731f311cce3c082508e5b1edc82d8eb68e3b221444384d28e37101c388c22506a916a62c4858f0b511c3e5ad8ac108622d5a37ecacb08662ef2379cb37048a2cf217fc2ff06920d1c4e646d395922e8c2188ba68c9318443ea415982b20cf2297cb530df90abe5a9856b0cf61a2429782a7055e0e6437942af8ad60a9c36982af0bfa1a242c485eb0ce60bc4729826913e2192451846d38a5e2d4c2b5867b0d12075c38786d306211c3e29782af0bfa17ac1cc8269138619cc34482f113da2bf41a4817f16aa2ddc1238ac88dfb19ec34486f386260c4409f86d38be616242f5858b0cbe101406a821f1d56172a368cb8316ba091c56a452f8ad60d661bc8a4a855f15ac2c4858f055e088415081f8855f0abc2b585f30bd6088c29742af86b215ac01d8b530cf617cc2c485eb0b1e19cc2e085c30df60abc32f8077120e1a3a1acc03b16a615ac359835901aa051c26946b38cf619cc37243598ad616242c78f190cba1bec1ac83a88d5316242c7803b044225240fc44f38b16163427983e08d1f19ec344831304f239f2333c17f02d62b5a324c649138a0d0c5aa46618bd64082324caaf03ce27122b5c6890cf615ac1bc8310806700cc10b8736863b17ec2f5831c8c87101c75145d18b1e16342e8463595f6132c5bd46258bd619cc0c281870e15187e0c3844e80df16242c5806d80de01b42e4461d86462ee473745dd8b16163438d45db8b8a19ec2d0c6730b4117467768b028b7719ec344827d04f60c4212bc5890b1e095c2d4c22103f11696758809b1b551686372840718a9166e0768f3e8ad719ec2c4858b0ce6171410f856a8adf101c2e4456b9b8e17222a9c379074d14c620184a485db0bb40ae452f8cbe14b620283548a4f0f4c555450587a6057227cc01109f113de2018dd689cb00440ae42cb8596353a0eac1d501b1134e2e085c300ed125e2588edc85a319140268047082a0b42245c6490d9e3fda235cdbb05820592222ca790aba2a1a21ec049009a140221cc8f511e600b2209c4b10d960ad21fec0e71c410e4e20a8445075a11fa183cd1118ca132c68c42fd86de3fe20e2c67d0d160dec0e242c78aba12bc2b584d3066a21042ef871485830fdc1f042bf85721a741c542bd83261bd42fd842520090ad637a90070a8505760ae898285531aec38a423186f2360a0b1c4b7097217bc17e415d82c6057415a8aa882bb057454481570461058e0ae8a89055227a415f82bd055227a40b18aa303a20d6c36a42bd82ba1d7c54442a994d60574544815704622aa43478a29068a0af453d83071e0a0b041638a570cfa0d7c4df82a915560e04359872c87033adc6a38416860f0574544868f14520d1415e8a7b0572055c2a285510e5a35747fc8aab0726281a163c15d1512055c1188aa90d1e28a41a282bd14f612ac0e882b91e0a295c1d1836d07062aac35e84f7082d0b060ae8a890d1e28a41a282bd14f60ae40ab8e010a7a2904396856f0a9a357455542318aa628741b185ef1ff61c1a0aec15d0f9e1eec39782c7155229ac1188aa320d627a4351898305820d8c34981d11ac6290454a8fc10c260ff2160c23115460b1c5548545060d08c64c18a6b070229ec1638aa902ba1f3c3dd872f0462281c16089e90d46104c4df860f06c61a4c0e88d6314822a542a38fc107fb052c1fe4413870229ec1638aa91cae19dc44542318d1e28a40e88231045226fc1eec37f0e1108c61188aab0d7e1a3c51482bb0c6e29ac25682c715521bbc1b186931ac6290454a840d0c1a161434f8ec8872b12b46fa438184622aac2ae815d0e5e0e0452087f514d50e061638693155108c61638aa90d1e28a437782310c0e18b4312861f0c5626fc54a8aa3148208a42c2840d0702295c1ee8a7b095e260c7668395140e1ccc15d86c510361a7c53543dd99860e0611885e9070229ec4028982870308c41638aa90c5629040ae872f0ffa151c535432f8b0a4102118c32f137e0e0452b846b058e2aa40ae872f0ffa1514118438186c2260a197c381058e2aa43478a290452391c4f482b90686104c1ee843d14ae10e43cf832f0ffe260a21ec43d08d729ec8068982887b0b1c554815d0e5e1ff42a28d9a88731a3c51486ef0c9e2c3c53d84af10361ac4362871906fa281a209c2c7155210343498a4087bb0b1c554815d0e5e16142c38667152a2a746f28dfb0a8a3ee21c0c2c707022aa21cac6390c6a295c1ca8a9c8703391c4f486a314d50c7604e8456858f260c1ee838106be0c741638aaa863b0e0c18e43dd8d1e28a437789bf068e104c21e8a07057610e4535869b095a36a441a89831c362a741c1815d0e5e1b3c2e88e8b07ba29ea21cc43d140e26fc21c8aa3082618643478a29045211ac290851f13060e0c379868f14520aec37785870c6a1b0c37e8ec888d71a3c514843d140e26fc21c8aa3082618641a382291b0a1a3c51482bb02ba1cbc2ac846b14ae15dc4c1446b881e18e43ae8530887b26fc71e841288731a3c5148229068e104c81e8a07057610e41978dd1107610f46d48a6a887b104c3478a29207a281c15d843904520d1c197879f0dde1bf42728b0a88731f24209ccb902c62a8c555868f1452) (q (ReplayFast.packedGroup 6 0x2d04188831f8e7a2dea188c0d3165a037c5c7813303d603e43a8879901fe1ffa14cc0d3165a037c5c7813303d603e43a8879901fe1ffc78c8b5701a62cb406f8b8f026607ac07c874f0e822dec14c8acb048e025214ccb7b1e322d5c0698b2d01be2e3c09981eb01f21d443cc874f0ee20a64122874c85332e3c0998e6f16d235dc17d81fa812b01f405f809483d72e3c071c2e31e322d5a069cb8f01a62d0407182e102de2e8a071c0d3168203dc2fd86890bd6163c2c6867301c62b2c14c8b5705ea07ac5d1826f0496219c43281711dda2f0422b89931322151c4c7429981a62d0407180f70bfa16242f5858f0fae0a640fe816f04d90a6634480f70ce60bcc0f5c0d30621038e069816d1681034e5c7813301ee038c06180bd016e2dec5658aeb0fae00dc0bc80471b42166c57e8bc51632034c2d940ff8b12162c106821916f6197420285c881c72e3c09981cf171e04cc07b80311562160c2c4858b0eca1d9c3b482b31b821e1c0708b570fae2dec10c80e305aa03e419380050db61cd41f38d7c81c72e3c07b87d716f608642c4858f03fa08f414c40e18ece37043b2876f056604cc018821705c603fc07c8327063e001400780e301c21ae434a873503d207ac3e886150fe60eda1fec6131d850c8e22d83d0862305bc5a0420385ca03e20d5c5fb0bd609740c8844f0191068e37e81a182fa2f0209fcbbd0b12163c06380bb018203145bd8aeb15962d040c28e150c3e2e8c5ab823d1dc1034e26b858b0b1a136c26f8bbf14922eea02ac22501a616242f5858b0ce60d5462a875d1d5500061098201008616242c786650072015409f87d503460c445a080d302861f240d581a106462c643c987970eaa1dd4101800103b608ec5ab82211c2a2b2c05a8aeb008e021c27b8077165a2efc1fb8f3717750c461008665027e068c3ea80550426010c2c4858f064a1e4c3cb8775040600040ed823b16ae02f470a8aca8357199409e8049040204fc0d187d50072034c06b81a083471f5401c867b0d1217ac3398137025a2d0458c80d30092060c5e08703073a0e6c5d183110dfe28342d082fe827f015433280390426010c2fd85fd0b12163c17d830506022c645d8804901ce0ff46d5813f036606ac0478b4115d62cb470a81370f7e3d0c7968e1283432ef434485890b1e19cc0d082d5034603140608b41159638546b640558cca13cc58c83050faa015402983e70cf617cc2fd85890b1619cc3888c550dca19740a28bbd03420fac16a8bbb034617747888dde89e70f9c01c867b0ce6012409e871101ae13cc37246658cf616242c586730fae19941828b190fc60f9c3888c550dca1974279c4f3177a0fac5dd47e38fae19941808bb10fc62d043df8b0116ae0b8c0998f290426010c11d87970fff1f5419347bf816e1efa3fec4f317751f8e3eb866516022d5c1718133042604fc06d87d51d3e03e23ebc6890ce6095c1798e788ccb2c04099821316ae076c17182030eea1e4c18f41a1842639e45ab81db04061dd43c987d716821f240d08b0102660c7a0d0ce7916ae1f5c5a087c90426076c10187750f2608040d08665163204b43ea83228ccb19ec34483fd07360c420d0ce790fae2d043f180e7034219923f1ce7916ae1f5c5a087c90426076c10187750f262c64096831e8faf04dc5ab81db0426080c3ba87930faa0c923e4c2d51cf22d5c17187c88fab1b6c38884070dba2efa332cbbd0bf617ac0bf81830cca2b2c22a8bc116a610cc45741a3977a084c02183230f261e5c3ba82030002076c11d8b5707d600ec1108d6f177504fe17d830506022c645d8813f034604723e4c2df160206045d147bf84fa2baa3a6c1851745187e2fd85eb0c3e032203dcaeb00f602f479281371b0d117603d858b0b1a11744318bbd08b6117c1488bba8e73084c18282028d5b054c6d54667816e030c57346658072199a2edc21f0a5914be15381fb06f20e9c1d083630a5d0abe58a80e715f501e603c836d055e176a330c5f30bfa011c02582928bb717cc2fe85890b1607ec14582a70bb5168633d86730dca051426944c18be617ac32f80d51d5501e639c85890b1601e426082a70b89130603c82a705ff19ec2c4858b0b410ba62c5858f043a082a03cc2af00f20dfc332407980f20ba41ad895c85d3198415b82ff00f20d042c185890b160d3c1af8a31144a28bc4d286e90d3a1b0c30881e7103e1edc17487d10fda20d438084c11435021e01c858f0b1a021c074802c8ccb17cc2fe81fb051519862c4807906be1d3454c45a585760c6e114838a85ff0d8c03c41fb8b16163c18d407985fe2e845c585a5055e1a243398661162e07ec35682f307fa039c0d181b31b562cf45748079026e02dc7c041fb83f627b2330cb8b055e162c2c783050cc107ee157858b0b1e07ec330cb670637087c10541fb97160c6c16a82af0b12163c1828b170cca1984038813d03f62be2332c2d51716039c78c8af88cc304740d581a303662cac59e8ae9016e29cc7a145a58092012c3df42ff8b4a17f42f5866105fe0a7c78c826885ff1a246fc82ff146219944f845a58d1219cc17887c90b1e1624339868905e2169437d45678be617f42b345a58bfa17ac14f826d0d121ab433985a48f930abc2c58d6b0be617f42c4858f00c2011c0fc829f05191efe58b830516cd1eee5658ad30996) (ReplayFast.packedGroup 6 0x82c142831287332cfc599827b166a076c06d8af70d0e1a2458880f5061205e474e8b3d0e96080a0dac723141100060da800086d319ec2f9839b0e310c7e09485b2862b2bf444f4311860a3a82174c45b1bc50b06567845f15b10a660a886ac83f716242c5865d18a906d62c4858d1ec9068e1a3870081ff1bfc59e40f38cbe1712071c6dd02b9034e2f985890bd6162c2e287110cbd01ee02480ed0345001626e874880030004580800500f6135c0798bbf01c613d45dd83ed01fe05dc0c78183031a2cb45d18b41159604e40698f330e7e1f7400740ff80022c0407180e7027a01ec07981fb00722f042e8829881c701ec07981fb0cf617ec34385eb0ce62c6427e80e3036a2f0407f870b12ee113c69a8f1a81ff03cc0718bc100022c0403d81fb036a07ac5a084d702ea062c07f8b2c83f719ec3438049009a13f2079c0f300962da403d800509e22c6433d8689171e0c5418288b481ff2b2c05e874881e701ec00284f1163206d40718bc100022c040a284d70532036c0f58b4101e604ac2d840f380022c0403d800509e22c640718bc1036a07ac5a0814501e617ec2f5879903f625dc2278457171e100c0c5851917461b6c07f41fb80f6001427881fb163107ae2fd85eb0ce607aa14cc0390bd636ac083831d06d225da079c07b000a13c458c81b501c62f040008b01028a00e42fd85890bd6163c2c6867305322e8c3858977089e0c7422b8403005a0344050851901b6040c03b81fd0db608345ab8b8f05be03ca14cc001160206040ba818b16822cb456580bd1e9507ee071810e83d339c454f407b80022c0403d814503f501ee0008b0100f6047c58c80e300722efc0f485d1009a2eec26e897483f70004580807b023e2c64071803903f61744031851283f70004580807b023e2c6407181fb17810986783865d079907ee2fd85eb0ce6144c201844f0e0625da0f5c17f030207ea0f4c001160201ec08f8b1901c62efc5e080050bd6162c4b8897912ea151c26e896308ea2eea071c001160205dc07141b580022c0401c858f0b1a174477680e383062cb40718b4080f700140008b01007217ec34385fd0bd619cc03d8049027a039c72d81b51b56023c04e818d03162f042a081e880f70004580858b0b1e163458c81eb165a01ec0398071028a0f845c78f0d177e2eec10584dd16d20c144fd41eb800a0004580803901d2054c0d886611b5501ee0f58001160217ec2f5867300f6060c0bf8181178207ee22b81e98e1625da03dc1eb00022c042fd85eb0ce62d040718bc100f6062c5d1870b03f607a422789768497011c71a41e99e9604ac00280011602162c1f18bbb03921d243b384dd1b822efc0f486db171e03fe17d812b0b160c1407f8b69064e35ac16f8b5683f700045808039018a030c05b8bbd16f62bac02380d680f72d040028acb017a3d2c5c7830300f606dc5d840e38256038a0f5c0011602146c0ab8b2d160603940c78183031a2e8c5a08acb017a034c39d41e9828a145a0d0c0e71b5504fe2fd85eb1021047609683050e720c943bc8796821f17ac77b4005978a00145e0810f165a14742fd86870a7616242f5858f023a39541b4813e823b17ec2f58005023a115c5e086870a7625da09fc1fd16ae2a0c4ef81e7136904765e280051782043c596851d0bf61a1c29d8001160217ac339818b17461c2c37f8a8a821f0004580810f02e62b2a087c0011602021c5758bc502d62d0422e87430979021e023808681f3162c2c682c0800b0004580800503062d02002c005026e2e3a002c005165a038e0008b01031e06345d18acb1e46034e11e824b04922d5c2d48b7a801f141c0088508800b00040bb8b00800300045c780f70432085c5bd87d716ad00060698bbd171e04cc0008b1901ba003c56580e301f21d3c0028771018e04fc5bd8b690d1e0ba2071cb8f0b12163c16a82e305c22d5c5d1826103f9003e0008b1901ba034c5de8b8f0266030400280f905aa038a002c0dd00822ef45c781330062162c2c6874b0e9e1d5411d83e707d62eec1f084d7021e0bec18281fb16d100060698bbd171e04cc018804903d60a643a78001000a2bac01f872b1bc21dbc08e8b5705c63bac07c8b2d01b6003c0f481a315963da412586fd03422e8a0d1c58f0b1a00dc225411d81a62ef4000803103d62e3c099800515d600fc3958de105321d3c02480f70d12163c2c6867300763c6416a82f301f2036c06f802d165a020c56581a31ed1001614c874f00922e3c099800516ae00ec2cd8b2d01be03e416a8f18800b0a643a7811d16f6034c5de800103d601245c7813300620b8c77580f9165a0014007859b0e5600dc3b78acb048e07a208ec049171e04cc07b87d716ae0b8c77580f9165a036c2cd81a900ce16ec08e4001971e031c05d8b7b15d60004188429981a62ef43b88299018e02ec09f8b7b15d60c4613d8b68853300c40698bbd03d62e3c099823b00862da40028b8f0b120a6417c8b5705c6227214cc0f70d12162c33982d505ea3a8417d8d6a83d70f9c1f983eb0ffa2efa069c0d3165a037c5c7813303d60b5407c87510f3203dc344867305ea0bcc07f858b1d420bec6b58b691e722ec414c839916810a660698b2d01be2e3c0f582d501ee1a2433982f5026603e415987650fae0c7a0f5c0d3165a037c5c7813303d603e415987650532))))) (q (q (q (ReplayFast.packedGroup 6 0x14603d80510125020602a807b0d0e1a2407a80e301022b8405d80b9034a2d12040c6870d1203d40408055009e051c0c38625010e02ec05c819f0806144c26b81fb00022ca45c18afb01ca133474240878d1217f40c2833d0d0e17ec0c385410002051c07185890b1e2b6c57984cd010e38545738f2f0806144c26b8f48810f0004071818715e613340c28ae90c4a00dc344858f0b1a19cc6b6820315c9020602a8037000217ec34385fd0d1216242c7858d0ce6020470a8051028603d40438187030a18946b68541067a069c5788adb15e62ba457284cb04070b9444a89c913ae276c01683470a96026c04e89a6834f015404080510286021c0c38625017607ec0cfc6870bf6150400083b50bd6113c4bb8bd0810f01ec0278001168e2bdc57084cb01ba02ec07d8b450e96021c07c8755087e2d0a0a1c07b02da024e57080bb03f62d12028c58f00aa162470a807b009e0144343868901c603d40b6827d0731020603d8081166e2d1c57b80b9018e03745708b45059a2d0c26e809281030154343868902da03d40718081033e2bc426e8142833f135c05d80b916fe2e0407c84dd16f9050e5738aed02863cba040c053010202e456d80dd01262bc2071c0370b1e1634125409380a600042658662810300041da8b8115f618d406e866280ab01ec0278001076a17f42f58081017e0154071808701f2069c5be8b37162a2e0426e819f0306062457d863504da03743a98093135d067e00083b50bf617ac22b819f170506ae13e8b3e834f07ec07140878cf61a1c04384fc81c7015404080c117262f3c33d86730dca038a02ac081016a03040d38aef008e01ec5a28147017e2dfc2038054834f020405f80b50166100c0d3814703f62b9c02381ab094a09c426980690026082c2b380b0835707ec04080bf016a2b9c16681a7028e100c33d868708e6140428941a7810202fc03d81a583f62cda0cfc435098a28ca0a1c0f9010f0fdc78d408180f62afc00083b50bf61a1c040818302d62b542a081ea81030204567858b0b1a021c56c814301f2067c1f2414380020ed40408acf010e2b6478887bb156e050c55c419f88f22b4405d8ab48287135c06e804f1d09021e55b8081159e2ae403d8abf009e000433d86870d1216242c78559010e135c27d814707f2050c266851915aa06245648da504de16cc0fe82e51581050e7a38ab6810f162c2c68f6281032ae433d86870792020455b80dd010e1564280814309be25d20a1c4df0ab200041d583c900f62afc33d85f30d0e1a24339810905822ad40d2819f0e3e0ad41748078810f020455c8087156a050c56880c7158a09ec5618ab701ba01ec55f8051073a1f5c5638afd0621050e56c807b157e021c55a81a7008e020402780b30cf617cc34085eb1b4211cc05880130286109c0d58403094a2e2480d857e83572ae455b80dd00020ed43dd8752828710147bf4087817602e41018ad081032ae403d8abf0286020426b84df09ba2b645698087156a02ec56884030a25021e26b807b157e17ec34380870356069c5688183018e150456283690af9020600083b50bf617ac040845315a202ec55a80c7158a09ec561807b157e2ae4000818315aa10bc563868f060a27d2040c081156a02e4101c1fb1589020603d8abf00020eac1e48ab9016619ec34386890ce6021c55e80e50212116c0408ad90a020ad40c18001076a17ec2f5845715aa3d4c28e8ad3098a297a040c047007200041da867b0bf61a1c0d381831e8a174420184fd0af501ee03d808103f63caa0d5c2cd159e135c26e8ad30217100c0a28512810301ec06280b300020ed42c4858f006e385417c839b03562d6c023808104f62e9c5b68203040a2cbc08581a1160a0b946c742058b1e162470a8b5b00020ed42fd85eb1dfa2c14770823d040a028a085c0c505f22c7415780c505f201ec1cd8047006e02046d580db04f62db4027810b0612117a101c0c505f200042c7807b0b1238545ad839b04f62db40ed8047006e02046d580db076a06ac027876d0ee21d3c1018b1d067e117a101cba7006e06841018b04867f01441848e9c85f307ec03d4109809e014c08442cd88de0a462c5858d052107ee20281fa8213042408642af8eaa12f2145c77b021504263ad87ab07a101ee06180c50d0e1a24333844b16fe011c04080371b5601ec084828b170605ec0c680f48517030c333844b018a2dfc03d8047006e02046d580db009e000414584cd15f63bf459482af08b611cc2378b8716fa147426f856302190abe06180c516fe000414584c51702100c2668afb028a112c3338047016600dc25284d30a310a2e061844b0cce03145bf854500f604240238037010236ac06d85f30d0e17f434482af059a2e1c6d081b7165203d419f8b79051617f42c485eb0316040c5bb82f906562d4413489c91432079c4d042cd83961d8c3aa8f1d09ae137c07c8b7c855f00dc023867b0d0e39fc2e8847308de38cc5c38501059a01e203dc047006e02046d582af162a01ec59484491d0e0acc3b281ca88932c5403d86890ce619ec3438f15056a011c01b80811b560abc00084cd170611240648e550aad117e13e8bb288bb127403741a180920682225c0c3017a2b121f5c04500862daa1f3ca6907c71c9c53643b7826e2e521cdc0c51e790a1600889d8841719ec344858b0b1e) (q (ReplayFast.packedGroup 6 0x385c00a803703ce226a01bc8ff0b2e246200ac22b10ed004e4648015002622ec1bc8017054e21c41d340178316089a009c015002e19540d386a501c6019c009806900d60d8c38285e90be222cc3c883791ac2144c2e481d11b6a08245ce401786c603740d386a5002e2e1401b887e802b069c10180fb002a00e44408ed510fd00e647f80170d3e16141c882270d7e00e401d8229006e22941a181e70f2a0dac2618c56806f0e4447f81a7007600f43528705170a18ac45188df0686079c1dc8cde802f069c18880e30d4a2e144a0401581f6069c1a08015002e0d8c18840178682089c71887a10fb623fc0d38363129e016c31087bd11c1005607d822706de080c35f82fb11fe069c01b8015002e00f4440839910fe1a9414485af067e0b4c43e85450c760e3c3f987bd10da1f1415a886f10ea12b424140fb840603ec1ae86090c1e0e6207dc20305f6005400b839105a621dc1c882270c6e19541b786bf11fe069c1cd80e30d4a1c1431580fb0e2a2114420879d1d6e22847f6888c81f7069c35287050c5617bc2f585e901c61bc4034806b01f60e7436485c8873b069c352806700d6144c37240fb8ab2069c113806500d61b2c1ec868d0dca13a4253847b01f50e6e1c8822705760dbc47f81a70dd600e401d803d114a1a8c75b8afd0f3e1cb44a186a70b3e16b42f6894b1c3612a4255868d0d9624521c8c03900760bba1aec2270caa0e441ae818a87230d04113863706de080c15d86bf11fe069c375803b007a0e441cc82291c621e843cf8dd1108e1c542ac836312862294353859f0b5a1a8c2f7894b1c36148c254903712450e6644080e310f50e461a0822707220e6443b88ff0d3e1614113836f0d7e08a43ca84ad0e5a229415a889887330dbc446872d10d90e461a0822711fe0ee41b1836a871f23fc34f85850576089c1b786bf034e1bac41e8d550fa21c547188331095612b42ac814b10e6104c43a436b91022294718905b1a890da601d803d069b189c2cf433f834e20cc413888086470dbc1a385a4863738743c28d44863318ac4fe42378e5e08da0c5c18b126d0a2601c803b05110c464a185b9129d0be60d3803b007a08d42dc859f0c5221fa174c1a70b5e2502166c037007a10642a88d8c846b08d443d42c18d7e1e5215ac62b006e00f420c854f08ad0abe1b1878c8523132c69641c38386115a144c35d05dd09c62c28a8084970b8c653423590662502115c34d0285089e0d38d671275082e0be8d48840b12ec460420386be050a0e1c4150949069e27288fe834b184430c887a81ff186418d4019803203fa07dc0fb123102ee34f8d7e810f22442af8898803302ec0d3811b071e156400c80af03a2070200cc08700ee069c05d811b071e00640d583df034906ae104830e834b1b6408d838f0ab214043458da281f7157c47640bb810e01dc2ac839101f6242405d88d9127600dc01e87c5035502ee0438077034e03ec05d8909071e00642ac8391034a238c46e855d0ac2235c4688a21015e0f8410485cf1c860a243c48227045608d414a888d10da059c45f41a5810e01dc05d89090ab20e440d2893b0357158447641a5834e021c03b80190ab2105423585130dae08242e786850cee1b920b3c7b70686206205dc0fb010e01dc2ac839101c602ec48b88d5122a189c80786a7040502ee043807701f6069c2ac80bb0ac2059c2d684e482cf006401d803d09ca1a9c2cf85ef0c4e11ac46840fb834e021c03b80190ab20e447ab8f5b02ce038c0d581a5083e11ac2d685ab038603ec4ab41c39c3e253c3928952834b038c2ac83910386245c48a81a5122216e4101c7211225069607181a4838715641c8893b01c6005c00c856111f21c8c21c85b90e4223da0d5c9090ab20e440d5893a82cf021c03b8559072224ec0b389090357157448c41678ab20e440438077034e06ac49d86eb00320f8451081c311ce2434487840b0772184c2e4883310e6059c7f387f31c1a35144898789112d059e113822902ce230a0e1c5590722021c03b81a7035624ec1c785c90ac223c41dc883310de172c01d803d0f1222440f3871319c906ae213838f003215643268d3704123e5c23b80af1b763a5c14441a7810e216403b41a58e4624520cfc3b91a89062e391892e82870a7c2e340ff810e23fc03b40fb92a21c9c4aa40e38d56178206ec36b045618b479a40bb8ab20e4449d40878ab20e44043893c8127012c02386030bee0a4a043c559010e024c05d838f03860374474855d02ae23aa06ec561121502ee42a856110a5024e026804b0092156436c85010d1612c418c838f10a6157c42b4087809a012c02385590ca61214149838f10b502061d580590f6a3a241e84055843e0fec2d385c880a73a943b98eea809f01ec343868900aa013c588817f02da03d40718add009e02ec05c8b1d03f62c52028c46d0521013e02a807b00020ed42fd85fd0d1217ac339804f02fe05cc0c6818b164e2d243858b3d067a01440298b45089e02ec2178ae101fe284419581aa80a707ec028c055009e05cc03d817f03161a1c2fd818d0a822cdc05c8ae101c6040c78c85eb0ce61c2c5a485fd04d22ccc3798ea8809f015401b807b009e014c000808102da05ec57b8b4901ba133407d874b0f62014459b80b9018e2b845a28047059a368414c8b43169a39fc1d584df0645) (ReplayFast.packedGroup 6 0x38a47168f6308ee1ddc113897108ca25f434f84df0fe61fe441e87cf09aa0ee452282a91479137e34f859489b70b1437d44d39a26319c2658d1a810f289c0438a0e898712d426183cf13f60dbc53f44c393ee0dbc52d44b594060dbc550411d99ea341c675811d194506ae352870706da0e8c0b88df308ee06ac38285e91f3e11e64c3895f06de25820d5cd6310561b346e48479009206aa1a8c4b506a21cb426143518d4a283c1a887050be212cc4b144c39ab628ea25ac0191351089e6f58de683b7157c4d6407580ea01c4289411d83b6047209fc227027e12d20d5c30f0356087c2e441f9858a07e225fc2190e6d0af621182bc85bb382c16e82ec897b19040fc42dd86a21b6c16e8f731c1627b41618e6702ee121216ec3511ac6359470582dd151911e623c83a085bb382c16e8a6e89670dd484242dd89660d4416e86a51a861c1c00c8e0b06e637e46de867f029605c41d289c303ce0c4447284788967382c54c42dd9c160bb216dc22304050b6616d82d905ba319a16dcc5b05b6338a242c35b1b490fb62ae8a8a8517091c79940eb8a8203ac083412f825e0fb426e800e814f161c1e7880680171624353868c801308443ac8745014e0024005828a88f7039426d810c88f31a9437280070745099e0e8826688ef0dfc25f42a98c760aa223ac549081e019c6cc85d90f4911ae23d84051d4d118620284a688bf208c23f444b8dda1fa2224c02703ed0d2e1bb890283b30ddc1a58ed283af07640eb842088731ba42568dcb11a510b61828e6a8027004c2d0429980260a620d0c013034110ae00984f682b3004c0ac442980261742210c01309a50af600982bc8597004c16543d580260f52117c013045d0a3e009828e83db004c0f6441b80263e9a209c0131f410fe60098f2683eb004c0fa43f78026367211cc01304710f9e0098eec87a3004c75743cd802636421e4c01315990ec60098af48563004c158439d802610821cdc0131b550e660098814872b004c6b7402d802600b203bc01300ed0e4633f86e481030fa4040438f8d3220a21c4c6e90ba50dae37683948647186419140178dd2005a1b4c01107cd0476109811c857f0d1415f42c78d7a0b1a1aec6131eed07ce2ec81f281130044044433f8d3631aa071c48901c5059e1148166834718640d1433b8bee0ec20eac2a503a90cd632984768637184c5e143118c263f2217cc0b51f050bde0c98eb085e3064c17842f583260bda179c19305e50ba635d906885a708cc7d940978dda1ada046c1931ad900ee2fd808c801b00d477240078026101c1128dd8800710c4003873f012e000c006803a859b0a7c25942b58e4624e2144c6a50e1509c6392815c84a3105473a40ab8d4a017c026804900c619bc33a80aa846b191c41882a70be20f32115c66f0cea13f209fc86b09261054322858d0b1619ec0008f63076a11ec23f813f04fa1b9c2a8857c844f004c43582250926191420a88bd08f612d406583fb1ade19cc343867b06aa143c48384fa80a7076c029420383260bd20d3ca5d001d069627289708317092404a40b1819602c420a8280828712b435f863706de3eac3368ec91082374438a85250669044609980bd01c2361a07dc0bd1eb9038e205863908c103761098305064a370c08840d79d7e337a043c489142901ae0098d8880d3004c06b40678d3615246d78fb080b7009420d833b1e16115a01dc03508620fbc6f4403985c632f201bc6a50e0900663528e56802f0d2430b858503ce00646a280371c3a20dc3bf80170fdd00de21484350e66179a00cc3490c2e1fcc3fd87ed0e621e0441a8251085a387200bc42b04a1005634d855f18d5004e01b8013002a24ba009c01311fe089c00c80170e4600e40328341072200ec1a48067114500ee47f80130032005c01c806506820e440a187f50fca089c02d86bf0e4612b4375803b10ca0adc138406791fe004c00c8017007201941a083910286069c2dc80dc8073089c00988ff0032005c02d86bf0e46152434d86eb0072237c308883310da0c8c45f8e17111a0adc1a485d280b7005c00c801311fe089c39187f700b622b445c888900ca20cc1a4886880b7005c00c801311fe016c46c80658a921a6c30b8daf0fe9016e1bc80130682050c6d883a1123e0a9c4674017802e004c47f81a7044e019c032806900d6235c2a6805b11621e2444c8723124220cc2dc887501c6247202dc013002e089c17d80fb0e46248200cc013044e1c8c497806900ce0194035801900261be447f81a7106616e4153805b034a03ec25685490316021c459418b906621da043c2270d7e23fc009869b0dd60c8c04382b71c3a20d41388e1b05d224fa043c8c9002e089c1b98e171dce021c057884c81f7004c41981a70b72069400b88ff0d36089c033806500d201ac46b88b110ea24742a683230772231418d8e171131005600986f9002a069a00bc7f7034e080c00b85b9059a037606e801311fe21dc44d88d91252038e1dc831a81bb004c47f854d11b1005e00986f9002d00f61dc854d063500ee0d382f90d4e08d201cc1a70072250446f86a706d100e600986f9034e16e402d862111b900de0098723044d0056310805a8027004c00a834f0712217a00ac0e31252004c1a881a70d4a1c14315838910a2004c1a88d65034e1a94382860706e635442a28dbd0296))) (q (ReplayFast.packedGroup 6 0x7e227dc179074513de51d872d141d137e4b889850a9a258a0e3c0390cae071a216c0390859038607081ce885b32046648cc5085a31321c4c69b0711136e5159073152d134633986890d0e0ec2246c0c309a102e624680b889a72e0c32b8bd0889334ec0a7400b8016088c224424b8496137a235c5b700ed0bae1758dee889f020c051430b9d960bba181c5350aad092e1258cac85df17ac2fd844e84c717ac2fd845683f30bcc0fc82ee81eb1a2434380f4825b0fdc17940e781ce0c2a02fc06300be144a004c30500110106020812c84bf0c0c05f846a83ff08940ff425384a6097c302412989b604a212ac25504c5120611485f886133d6c7ab8168801707847ac800a84bb065412e8196838f071c6284303995631346648cbd00a6331201ccc4d007233220e3cccf05c63302063c137038d008e0118480805f00c401a802f17d102de05b80c6825b01142694129825230ec0968c4e816f030c05b40c7816e031c05f8c0c805300940144301860632641808c8e86070c0c1848cee8903009c0b440f581ea0e6a20ec48108fa10741f0448d8186123205cc0b90919136e09884da89eb037c6af4215842a086465f40b9818e02e20f0c1e103fa163c346421d8096087403b44f39cc63002274c4850cfe388a164cc930862325a12dc25b059104a609981310252320a0ffc04703fd137e63b8ca9085a32b2062c403094d02de05b80bd018a305205bcc050182333205ac0b7185a02d460244db826e04ac61f448d8f4e123461a40b7817a02dc5ed41c38386129a26ac1331f15025663e809517f502e605c8c3085172fec646828b18f90266123809889a700fc61344d1817202fc5ec44bd81da0482138c65504e2149a25dc621103908be11789ec896717ac2fd8452862f0c5c0514033826e00ca084c3ab021111de2728a6882cf3a640b340dd97ce04dc5ee80dd17c511ae6018be117de301c6008129060a084c171861c885730a46178c2b1dd6308a202cc4f18960f6e09680dc80070fbc00143c78ab218ca1c3c5bd0b7e01da1bec5490a5636546d4435186be26a218dc0470855077e0ef81f68623051c28942e18ca61dda16eccb318920b8c65842d99a8e38c2121c2d9136908160dc81bd015e15e206bc2b901ad07fe0658076823b04744c341f38b3a3afa0edc1ab03b607cc1718c73086631d20f9cd090866341a0edcceb086633b20d5cbeb182e0b8c607401986c600620cfc4150c9611fa078c04900960c3a06bc2b713e5025e35d836a811f012c10f80768033376c0478d631506006404780f1012e06ac3968dbd143d006604780191369023e04b8dbd1ac6035c51181db035603c475b87a30e5e035c04783870d4a1c142f48d6315323e7c6c983830ab21fd44b940d783b603c40d586a50e0a181c8398a1703b603c40f3808f070e1a9438285e914ee15646c98a2c811f076c1c3840d0dda03c404786a50e0a181c6b18d43105600640cf81f30b0a079c5138637142e0ee43e9831b0fe61cc41218ebd01ad07ce0ed819f1ac6288a0cfc1ab01e23adc3d1872f0f4208a415c83870d4a1c1430385ef0bd21c1c2a28d631a8620ac3ed840d0dda07cc35184ad0fea23f4174855d033e156453a8a5115220f6c23541f394ca29a431b832e83b70e1c6b1801903e6076c0ff87910a0608120ffc0f1070e07cc0ff81db057200646b189b90b0a0b7435f82e10fea26c2170c7e506d626c216ecb991339076e2ae8019012e076c4ac8511136507fe00c89a283e700646b389c281e3023c00c8995011e277c04b8dbd011e20ac07889e681ef364c2ac8b9881e30e1c0478d6301e2278c04789d90b0a08a4376808f0d4a1c1430385e90e0e1514256869f07723fb43e687e709a21fd428185590f22364c4e389ed0576050a078c08f1395025e0ff814b011e1a9438286070e0e15146b18d43105600641708995139e279c4f1809705ba03c44f640978b0a18dc4ec8fc107720c4404b87e70f7207ca078c0f7011e1a9438285eb0bd21bc407842e1880a07fe352870701ee05dc6b18d43078e140c0a5808f035600640ff835106fa298c17089b486fb06ac3528d430e0e0d4438286070be215146b1801906fa26c45328971096641cc50b437d8d463f0425687e50fd61f2c6e884d1077226e44be8eb70966288a170ca8303ce0ee466f8c5905c23372102c9b9136a21244d841e183c207f20ffc1ff04421aba0d8c57d03620e8a078c6c71f3e0df46c9820501e20e0c2bd81691be213ba102c6c71f3e0e0c58780f102d200940118204880b023c4ef4387811e06ac3528d4306a2273a16cc55d136508be4ef855d13b9049634f86a313dd0476822897881ef1e440a5808f03561a9438285ef0bd2358c6a187071056006436d86e50d621b1c36586c91d7e05dc0b88ebd07460ea413c8c5507f610141b984770eee04942be8227023a021c4b88e9109a60d4416c86a306863f3c4da408f8d4a1c142f885ef0bd2358c383882b05ee03dc1788eb505de0b147118dc902ee04140c1818d0a260ea41c3822518aa3a8c11783950196023a07bcd6300321a9438384db05e6060c25e802b0752088459282f71bb61c142f585e910561bc407b86e1080e12ec2748ea281ef1a9438380191ac6136c17981830752041425e801f00d200ac07b81e51bb606ac38286070bde17a42a28d431c4e) (q (ReplayFast.packedGroup 6 0x29bc1a08da9106e1ee401d89d113aa0d744f7403b86be0d6c1a78a6f0076031650989cd134a00f451740858416352a032c487069e0d7c00c834112ee021451685b914de01944d589b71372185c2068437071d01961ad8a6f003225dc1a08da9106e1ee4032803b03a2259401e898880cb27444f089ef07723df201dc2290c3200ec15f401f869e0d7c1ad801900120d0424f820b1a9625dc061801f144e2a1c4f38a69137a28fc34e82b900ca1c4c07f40c380122a9a005c50f0a1a002c310849d018612c42a884191c0205e422b85b91f1a1082061c86b069e0d7c1a080c3018a16e4210892b11de240448d88790c2a0052062c0190b72108428888fb128a220c4828925119a23f431f840f046d030e1a7835f06b6030c1b683a703a2170c43040c38b8616e4210871d128e22ac39688cc810b0064556403b86da0e9a00fc0191549002e1a7835f06b6006428786cb0a1a00241a086e30016030c11181f31d7e0bac0fb86270b5a0f6400f802707a201dc7db85ff0bee1054042846701aa06540a5803b0c022a9452a8a27150e279c53480d708e9030e00480c303a22602061c00b0dc60d3c1af835b0032143c286800906820e9c1b680c5018616fc2d687e11536031c37a84b11a96125c700815f094a15640a5805d0596281455382a910821e741988a26818f031c24a8931059d031e55386bb14aa289c54389e714d22a942af82b907110316371834d06da0024061400b8dc60d3c1af835b0a1e14340048545088e110c0c48551074e0db406185bf0b5a167c1c2831b1536077c00f8077092a086c1b686e30d960a341bf83790bea281400586c3095225ec4c6848312d1030e51389e7137a1cb4549400986c6002205bc25d1fb50206258903680133e740048271056a143404040998bee17a40bc817d08a9025652d872314b1022e13a827f0c09020628783cc80df0ca42ab400982de0624004404182ba004451a400980120694004850680730d8c2ab400982de05f4004402f9a0a31c41718ce880130ce4004837f0a11002619c800903660e9a004c16f02fa0ce4287816f0a8a195426b818f032204a400480c500de00bc01c8ccd190230146268431063e332c3d481c68073101c17c80d9011d00be26b812900de02dc0e487630eca1d54159802f008231ec61e8c9100723bac3d48c8a80830f2c08680e5188900e61648bf2805f02dc09481c90eca0acc6f087630eaa135c037860d0db60d0432b854b0072310463e8c99051602547f980c70f5208f416a821b060200ba01cc3cb0e92311a017c65703921dac40b8765056637843b18761188231f464c8b1f012a2c6c65080df09ea3fcc03e80c705ae08fc267814f029a050c1c58728801305bc0c7812903221b8c28786cb0db6135c213806f0886020404581bb09ce13b4300835b06be0d3c04c800916723204626800b00720c7a004c041011600bc09480c30012085406687570eb63784159823b08563da460583e9181103361e5810d01ca310a004c6db0436002c0048ae281872c4c6438bef1906321400583e90432110414d409983921d946f082b3019a030c04c800b191631ec61e8eeb192103363b18755079604342bd80e517bd0266061800b01322f745f88bed1e9e2fd2061cadf1ed22aea040c12900de101c32a845f019a0c6c237845b011e083411180c3049610b4040829704bd02060178129010210141e5831f0eae3dac2794081990e020464240c381f602f406180dd17fa30446098bf301be042207dc02f03921d946f0812b01f6324c0408c9482571d8c3aa83cb0af6037207dc09917ee02045fc409981f6026463c406f816e01bc0e487651bc2153c32b812b18f603ec5f9406f816e01bc6448caf0ace3142037c65700de3204655856318090ce60b7817d0aaa05bc00c8557067210ca17cc6db0cae322466783db198d0026094808b00120be4202455582de15543658b0b0865020602280808417082c2ab412b825607243b1857b0eaa0f2c5f2457b8ec61d943aa8de11d060432062c0c5093e03342b981ba8acf30342b1c3cb1bba3d722a7c7630eca1d546f0854b01f631f41e58c468a972ffc5fd80e51e39151e214897682df05bc1b18f9d04e105be0b780191ace10ca001c0c10005016e04e805a813302fc04c425b8cb6096a23dc13908f50b361af82cc8483191412040fd806203f21fcc36507f107b60c981ec8a57296c2448a448a4f091c4cc4525951a1c8c54545238e4629b20dac1b5141514764c289790a9225c228ccaad148a153453743d187a2007c1c2450786c6141a28bc1c11f5e03b401644979a96125c24f416f82de0614246416f82de0604246416f83a205bc0ca4511920224e42a4891a8a1306e427881be8a0f4034138408982ba0224176450194861c8c522416f82de12361bf83a688bf0334298444197de091c63f42f987961d6c3a382f8818f086406342b5856a24f2219c98506131c8c4c342438486270a143c3091a6230842188d2c842b085465e821719910a0e1da8001050e0a0c220424b8496310a184c309183a10bc60f4309886610d4695425582aa05842be419f833e0952098c13118b9095620a87af08be116205ac1ef0b3d022e24680b480cf10340334009980e2f645f78009180501be32b8c4c807700ec111830900de022c12a8599164a190a27ec2c5051e) (ReplayFast.packedGroup 6 0x7e04181c5029e06642ac856d0112007c10483a881b33dd46a6401f832e1e340cc832d0a32007c06e825904ca036200fc0e70e120db40718723003e29a2071ca7d14b2105c42287c110821bac24f8a7d14da29645528a43141227ac35e84ab09fe038c2448bcd09ba2c6a05ac629016908267ba85411a9a10947e341f9855a0ea20e3c0c906fe06e20e2c267029d06be0758419033f10940cf40eb832e15040e28b4b01d5067e7e383a4829f020c0a7857c82a302247ba80cc829f03347ba81a48107020c0d840cf943e28ac2a48a1681170dbc0a7408381061bd429c80cf06ce066c045814d8746055c0ce81050b020ea413e8069054a0532045c3a309ca064c1d486e50116096c75a40cf82ae020c26f83a302ae067407481070b023f3403880730a721bd432983a904fa09e404580cf0c4e11b475140d18b0201c40398379073e0c3c13982091af61f62067c451033d020e041825502e60344067857d0af206bc0a88571038e25dc0fb8b4b011107de24286a109f9071e2b8816f12ee071c28282511d0207340cd41e78a92149454341c7882a191425d847f07ea16ac411414f95160b1c53e40cf81a205cc041815b02ae033c0e3814f0336139424286a103f20b1414784de829f071c06880cf02ae160429c817304aa053c0b7819b039a194c05841e1930e26143918980839327ac4f6872313cd05be0b781e106921642058c1570dea020c226878307ce0e4c0588283073d05be4f589cb068e26520a7c0c9029e066c0e68f611ce9053e0a7816f039207864e08343145507362c984c5099231820e4c54d068a283a0e3c0a102ae137a067c1570b0214e437a90750c8a033c1d4403b89ca00ec50b8347136106960ae84e500d504a64b08985068a256a07dc4e113822a5c39689ea81a306c406880830dea055c0948f891e1203ec0d28233062d06ce7e18d1e834b3e2406880a108c1066e537852314d105be4f5854d139d053e5368a17068a2762067c0cf04a6113a0a6c225072a09420a1ccbb1a66329469780e5087d04ae10d81df1c8504a62388580824b1b2419d410d87fe0e1a084c1931d7103ee0ab841b0b02030e20f841b07ce14dc06140df81a2113a06ec2f11d6a1a2c15e854081b3066404d8dff05ee036401684b70a8103666ff8412810302044bb40cd8a8214f420f8580818f14ac55340c584662e32061c46d076502ee7748a2c816731bc68182e319cd005e3228493002e21aa04bc2e3048e263a042c001086a10bc568408180020ed4050826280df26144ad896112b2186411482be80d713e4537403d88063dfa01dc4e514d90056480892b0772236a005d02f12e1002600c80090a1a002c78980010bf61a1c2c485eb0d960d0400a8939120210f449585590c220ee446d8329092623bc19f891b007615440424015801600f421480090a1a3c4c28786cb00d625dc00086870d0216242f5858b0b1a19cc1af835b056214bc5cb81e108422dbc260801516ba02cc0218b4907be00cc1f48bc8807b002400585f30bf61a1c34486810bd619cc28786cb0a1a063c0be819100de020401e84f107623dfc0ff865e80d717ec2f580971dbe01aa04bc5f30bd6197c22e8eaa810b216c214406f801214340058f130bf617ac287855700de12742104065919a212c427872d10b900ee2b48080801300ec00580010b120024534893115260ee451f803d8aa210a201dc00b001229a4552869b06822a1c2a485891526184438088370fb61624549835f06b626f43db89e6803f153451f4017850211fa005c017054e002a00bc0090016143c28689310799005641684208017359c1a7835f06b60064281800b002a16e41de801f074e0db400b803d007627644d88a170e5a299201dc34f06be0d6c1a080cd00ca00ec1a840658c3208a406c854d0c920afc4f1403d948627ac4e0861b09b5005e1a08a6f155a03140638017135600ee32489b8803f074442d81d6802f049430c822901fe0afc33589d1017627ba00ac34f06be0d6c00c8009002a030c51389e714d22a944de8a3f0d3a15341918a05130207443004015869e0d7c1ad80190012030c51389e714d22a9449889bd0d3a00545268a870a920c8c50283d51301005600489bd0c3229a41a08a55002a2a1c0cd898080170d3c1af835b00320d04243800b003e00ec03280dd0b5e02142dc8977007a27644d88a35142e299453382290c76005a01ec0cd007a26544dc89bb136a0ae42c2838f0d760dac41a403d8dd618641148da9106e20d43dc8097007a2a0c548840d0b0e14a201ec03d07723df44ef4097939e28ec51c8a3d0572161404b40dd890e0d3c1af835b1ea616e406e89d9136228d45238a1714ca08a431f801681bb0d3c1af835b0682033406e89ad06a226e42a6835d1b4e0e3a06ec0d90a9a36a441b87b901ba274c1ae89e281bb1a6c2a68323007a0d6450040d9939e28ec15c81e70f1635540e6835913e9033650789cb134600f451140658076002c00f834f06be0d6c00c80650bae16bc04289c1003227ac5458a4314da28ac54f82b90d461034256861b04520ba2032c03b0016007c1af8019093216e44e086eb069e0d6c00c8a5913d6290c5368a2b152e18fc205861b077208a42c28fd71a8900ee005801f090e0d7c00c8065010a3d4c2dc8a6f155a031c01d89c2818f1534522403b86b6)))) (q (q (ReplayFast.packedGroup 6 0x39b202dc4250846024c0164057803201ba027c63b0b4600ee2558e7280631c8c513402988323632011cd03193e0c14679401f80020ed4259400f84920a740c5400b8802023a002c00f001600041da86730bd61c2c0ac80230532065c0cc8029003e0bbc18e80f907360684081804f02de2ea459e8ba5162e00145954029800200d404f808101362d245e9839b034201ec09c83f102022c840d38f5509ba08341ca8bc8804719cc2f5870b000204742be8baf17ae2f5404080cf1d5213141a38a6c803f25dc0648b4917a62cc40188af300f604e42bc807f08b602a2007c4290017020c00583730745002e0058023032e003c00f82d500da00a400884e500b600ec68c8cd5196a33f409c81cb0ec61d9c3aa8dc108f60c8464d82fb01cd00ee0388d8a803f007c00580230076015c0cb407183ce00a2007c00b032e007c011803b001e01b411380bb1b160d1c2b8824280db002c0cb8103003e008c01d853f03da01c201dc11d2002030a018c1bf03760dec07340238016007c0cb80230062347466b803b05aa01b40e587671b8201c40d286db19fe3d0417d80b880e3065c00f86911f1e03ac073406d8a3a1a4426f403b803e00c466b8d1b001632dc01181970076015e5af8f8e807704e45d6811f193a03944c2898712ea25844ac895b03961a7426c82290ec60b0479040318046002c0cb801f02de0b5401d86db006233646998d090272072c3b187670eaa37047a0832705f6084c0738cf71646050a018c01f00160664011816f0076016c0188a4f12ee3aa4067809d04520d1c53e8aad15162a9435e86370a3a022c19585210e2a2114251832f0b0e2a5c2d681e8806314fc29e90010d220374212816301462c94092806c80470b340fc81e0801f2d7c7c781288017002c0a5802300620b5400780bb048608a401480111b160d1c02b8da919aa33f441781cb1aaa1d9c3f88dc11e81015e6c5802909ca016c0f3400f80620b54011800b149e052c00f80a100e234745d68d1b19ae141475480cf02721b6c1148cff03961d9c6e087dd1e820c9c3f882bb00ae1e7c285800f08ca131c7f840718296008c018807105aa002c00f803b0db602d40a9808b19b234cc68481cb02721d9c6e08f41064e0bec109821719ee33b46b585ad1649022e01d82f71d52033c1a38aad09d204140458a0906f639141d28e8f164a0774034828e81170aec04540b580620784050c05b034901c601882d50046002c00f89771a3a3364699803b02721b6c68481cb0ece37041938f410426086410b82fb19ee33ec6768d6b07fe0a942da821c80b713a41d481050b820ac2018c0230016052c00f816f0062016c05d822f04860ae411483331ba220ec03880a1155a2a3470e854914dd02862228723131501c611384bb0482208c2d781a480b7008c0b7801f1a3a346c66b805b03961d9c36a87dd02de066c28284c50992344c6338b5f016a327202dc02302de007c68e800b0a3900c6011816f0016052c00f8031017608bc12182b904520ccc6e8883b00b638746c5405b801625da018c16f12ee3472014ca6114de1574531402387ba002c0148023006201c4050862f03ea067402d80e9005901c6014811d1fa225e44b18971173225f2018c00b023a007c3ef897702523472005c157003e069400580e30185002e018800b003e0d9c0d28fa502be106c1fb812d05e205cc0f880cd1f4a0f1431880df0f06127c1438a4313520d1c507403186ce002c00f819b017a030c0b7815f083600c403886270f0501c620d841f0a763e940688071039a0c1a038c4b90d16107c083817300e601c422b82d31af503461fa83c309223502018c4df0062034205ec1a502de066c68e8d1b19ae037c264813918ce05cc08f8c1b193a02f40e787670fba02d6740812f1a29002e00f800b02b607b41fc400b803e02d4061841f0a7619d420d822d021204a406c8a5309be002c68840b586ce007c2828fa5083608b408686a703de02d440483be821b3e9406c83c50252037a084c1ef016a20241d740e3883e3dd429d40df9a26066c68e84c51a3503660508fa31e9a0672066cf752099030e7808986803f007c041c01920ca01be0ae82ed0e4a11da00fc01f0afa01bc04181970173039c07140b19386267c1b789a28107007c0d8406f803e099c2be401f803e08e405881970332020c03780e70172022406c81c6817302c400f8083017201be0cc823900de0dec0d7406f832e033408f868b0cfa08c40cb811f06260db4037408387ba02c404180b984720542058c239003e055c2c0878f0172034404480df029a194c0af815b02e602c424281f7058a030a06fc01f02ae02e411c85810f1e0344044836702be037c0ce8105075214e437a82a502120a04086863082130f3429c806907f639d206fcfc70751034623c806e81731e3c0ab858102be14dc1b38239003e02e40b780311a32066c068817318ca194c05884cb1a2103460ab815b033a047c068810681731bd4084819b0d9a1392018c16f1a320f4c66a813905f633f40188c19017a073c3b38dc1064a084c10b8cf104363382018ccd502e6037c0648fc718ca02e468b8c3919f200c41f9803f04322082041c29f0105053e37286a71d7903ae0cc837b033e03aa041c3790749007e00f82390afa0dd41d1401f8106065c0a781c501ce007c071c37f0409) (q (ReplayFast.packedGroup 6 0xc0c780328007000c0098014800717ac339805f0e0a017c34485fd0bd601d4136858f0b121bec17a8007000619ec2f9871700ca01e203ac1870029017e0c480158bd619cc02f87050029019657e815d0e4227aa02fc363002b005401fc003000e19ec2f98717007d0056001801500be001c2c4858b1f12171202fc003002a17cc33d871700f2001c34485890a5a0b6c1d3836d069e0d7c1b1805f0e4203ea02fc00702b900562f985eb0ce6197c00a870506c6005600385f30cf61c5c2824003802a07ec001403f854e1412001c0150006060c009c18900b1000e2f5867300061c1400a800302b2001c2f986890b12162c38d85c50e2219547d4852f07f601642d4803f031a0bc40b7801280b3001c34487d705e6014657e809a80272cf403d80128007064400a8257031e001c38d8002808b04145b1821916c9005600a8183008a0ea2019c0070b12162c2e28f89006501160c78015800e005400fc4071c220d5200ac0150bd6001c2f986890b12162c2e2865f0a5a0bcc1118afd000e026a00ac0070be616242f5858b0b8a197c028819102fa062408180070b1616242e280e50be617ac32f852d044608342ed80cd07d6005400f401381d200041da86d301f2004a019c0070be616242f5858b01e5000e07280e9000e00042c4858b01a617141fd86550a5e00fc0198b45157e038c0808002806700041da807b00261c3c0198f1e803f1a241018eff01f90056000803500f61cda009c0130202073c3b487b3091e0362009c001006a016439b87c7091e2d12003c5fb000e00041da85eb003e004c22b801480271acc0098065003e17ac41280070092018c2c4817f02da2c0c188851109ae2eac5908b09063e0b5417288a916b9007e00385f30bfa098400f403d868e03fa00fc5eb0ce6011438280450bfa1a240098171067a025c00388cd030e007c0c18001076a0bcc3eb826f15fa223c4538867068e1b4a003c05f00ca056400986b3028e001c06a840300ee17ac14485fd0d1201a411182f104d205bc032805f00261acc0a3800700d203542018077043e088c00083b50bd60a2426081c302fe05b40298afd041a1b6c5c5803d15fd014e5d58b83172e2dbc5ae8b0916620914029405f8026001c359814700d2004c0c180650b1e1a241798589030e09bc0fe8afd02b21acc0a3800701aa17ac3398705098214c403a8b0f02de17ac33987050b1e162413781fd16ee2d542938ac8800f004c3598007013a10a403281590d6600041da82ef0bd60a2400985fd0d12162402f82f104d20e841b680b502fe037c04289cf09ee26a206fc5fd0bd609a434482f10be6197c5d58b9709a62d7436882df132d02d62fe85eb04d21a2417885f30cbe00041da82ef15fa25dc5d58b8309a62d741228996813b01940ac80130d66001c04bc0130306061c2c785fd0bd609b42c4868905e607f404b86730e0a05ba04bc68905e609bc00f8001076a2ddc57f8b5515921b4c04b8b8a80cb1acc0048013080e0c42022c189002500f626684d48027019401e86890b12163c0fd8013008a0bc470a801f0169011600986b3003a3edc0328e79002600f418a401380ca07ec359840705fe00f404e8e79002601140a282b0808b00041da82ef0089027634482f305e20514354401380ca19cc0fd82ff007a17ac38286b300020ed42fd80df1dbe114c0098eab028202740bd80f481bf019473c803d0d66037c0a2804595fa011206fc0650d66101c15882fe816b000400ac5890029019601e83a880bf17cc2c485eb0b16197c06f4045800216244ec8ec5139d00f63598009007a05142038512807b011401e86b300be07ec185405f807a1acc004805f0bd620940228257085225dc5598064808b011435980090216041a022c6b3007a041c201800900be144c0a0804500020ed41318179063a03d2022c6b3001200f402f85eb104a151c01e8b830d6600245a480010b1616345248bc907d2011403d8035172e04dc25f40658b062d245cb8b0916ba02d403d80e0807b063c08681fb0d660434004867b0be617f434486810b1217ac0848d930e320db40be80eb032201d4101826b007a0d3c81e843b02460194268403d807a11cc0db8bb482131acc086800901d601d400c819102fa01e4375840300020ed42fd86870b06042408d90370aae1f141138b61169a2e6c586811115b1046e01e84730aa215e203ac5890b1601d42b7410d820e15ac17f41098cf61a04289805f02821342083c6b3080e17cc2f5865f1df60024289403f807e09ec1f54105842608445ba40fd968e2bdc59380e3112603f2081c07b166e02fc55f40cd819a0002080cb33041e2cd207ccb3d02722ea206ec0dd076e2d1a01fc045007e2bb2075c5890b1e3c641b286fa81d300041f783f1179d03965838f3a81c700041da875e81bf088c2b740dd827604e459d40d996da083c5ad40d180c6017425340cf80c601841aa40cd87d20fc45e34029a04600a2064c0090dc9030e15a8930817b0e5427540bb8012253205cc35302b902d605a8137026102d6668813318a502a663a82911a65028e08d837b03810286287850d00ed027e2da846a81370a140ae409384521bbc7f3408f8e5a0db40b3408b838212f40df40838772191c31182a10cbe121c1fe407f89560adc35184e280e30e0c28a406d895e156c15587e71002) (ReplayFast.packedGroup 6 0x15635381930cee368c73b8ed904f601545af847d044e02a204ec08300e9026e01b89bc812b025452a405783a20e9c27584fb003608940ea8394807f015c01f403780ae00da023c057008d025e02b81c8812b015c04a409380ae1402046c05707d9021602b89768107015c4cd408180ae2a5a03ec057154901ee02b8a8a80f3015c504407780ae27aa03ac057155901c602b8a2a80db015c53e406b80ae290a034c05714b1019e02b855680cb015c4e0406380c6019469084c918d1019626584c518d9018e0d98d2680c3161c31d844a800b05d4002405d986e30941718c32809b016c2a1400582ee0012015c02b0781012e0df800080670dbc019404980820e8a00ec01d0179011e0da8a04807f2a843918a9e806f270c39189c0805b1b2c0644029801238a2012c4870cb1004e009803e8043004c04f401d80260282002c0130009006e00980688033004c1e6401780260e7200ac02d0027004c46680250001004e00b88b50026242c0328015123615740308011009624b400c893906de0aec15488430cd2014a00bc37901e10056000837f006d004e000801303a20dfc7d74013802e140c00a801300d60744032870d00c2017401080630172014c00d856500da14d4250816d0b7200a200dc5590afe246c16888db109216e4495401780d60194386804d009208ac05c86cb0dc9004e009801580ca1c3403580c28027011c00981570001004e032870d00c2004c24980471db6005a009c06100ce017403184a108d20344023801b0ae600742b2816900260d3c37b806b00ca1c3418183c905ce064c16180151c5202e2023c047000101b6030805d00c6159475684a0808f011c02481b906da0dec2b9806b0ad2019428888b50d7e246c4778065090612b4029406b80c21a4c0558363170a0342025c05d00c616bc025864b0949019e02e806309421914068404b809a012c71740658022359c49e406180c208d402b80c280c308d4245806100c6359c2e6404183a2000201bc1d102ae074a012c047009207441ba81550371005e025804720a1003e0ba81bc8007013400783e48003015c001896110b6261402980110d36359c4c3803712be11e435f802512b20d1c7188323061237442a2851d09be260442386f5002e00044b383c7083500960088d67130e2614029869b0fbe258c26f87231302049c2dc802512fa102404140378022359c4c3898510b61c8c4c081d706b1000e0298011008200dc1a7800306962602020c011130e01044c0801900d501060088041130a0d3c6de816112f2052c02986f700ca019c4b1841112b20df42ac813f1ef1019e30b806680cb00444c3816112f2014c34d84ad0dd601b44b180650fca385c4ad834912b20dc44af85af1cca25fa036c41112b20d2470b895a800701ac4c389850022014c1bb8f9f03b238dc6e98e610c9e2dc44ad855912fe05844b3895f056e161c361800312f101ae391898480cb052c0b08fc112f1017e03e8448805700ac1dd40598bee14cc6c9401182ba0044029405780a6004400c815c806f00440ae805706ae359418c80371ac625e44b185e901ee25f202bc38d02aa0d5c73040178926188420c85af027e005c2f285651045014e4b880530ca2285a029c05914d2015c4b8805914d2359c02983e302b9016602c878d12e1016602c835b13b1016602c8a6912e20744153848c80b3015c7ce897114c20164534903d13f2017c53386c30b0e0ae437785d5070601c436f81d1124e15dc531905502ba291c25789b10d2e18f435a405f80b229a43678b8880b3359c32a815d12e2014c1b4405794de195402b852280a70e0c2f18361201a0d8c7ca830d14ce291c530854500da298a028c5690aea2a342b98a5b00a205742ac8019155a29bc34d854911a61cbc41c81a3059a270a028c0510aea1b6c157806e80a300442ba806a808b18f42c3840f0dde1864114848101263b24417851f0345010e095821b04423a32020c3571da900ee2c386c1007639b201fc3cd0aa5004e3118012806b34a469184cb18dd00ce16c82a88003000406240178002005a012c0010d05007e0008280802b00042774013800235e2007c0250056108c1cc400d8cee0e42003c517037d000e34d84388003004c00380030852003c0068001076a07aa003c003021e003c0018429001a001c00083b50d1216242c789770102098c37d8185011a0142007c015001a000c00083b5001e0bbc131817f02da061401f400f80062f4c0068007000216242c585c50caa007c0c0816b02fe2cc456a807d001e00cc5e8400f80062eac003858b0b12171432a81fb0a5a2e0c10680bf001d00ce1f88032803f000c5e98b09026a00d456a80070b1616242e286550002000c5e983f1003e010201ac0070b1616242e2800d02da061401a803f8006001c0fd852d0bb6088c0294035801a06142f985eb00b2197a00fc43117a207ec29685db1706083405f801e806710c40608f5f0f86123a006c007019e003200fc00316de010c5c18001006a2dca006c00d002b001c00f400d8006001c00083b50b12162c2c685c5002a109c177849b097607ec2ed83df01ba01140ae801114ce291c01983ab001a0f3c03d87ad168d00ce5e386dd172100560018007021e05742a3800317a61b745cb40038006004e00380ce800717ac3398003031e1c1401f80030306))) (q (q (ReplayFast.packedGroup 5 0x3404b80d7008e01bc0658041052a004c4e18075154e29fc34e86c5002a02bc00d8095004212d42618003008a2a32001c6910006031c01740158d3a08a475b803d0f4215143bf8fad0329004e04b836f00b60054391801313790056036809d13ca0232009c69d0e4600f422285451d25003e004800f00010016000800502820a9c004800f872e01041a0834f038206f41af835b04f6052c0ab830f015e089c006800f00ee019403a806d00d2005c1c0400f801a014c00789c306fa2a32007c30f0e4628141b78022801b28b40188070800b0a9c0378009072e01041a08a4b1eea0034000834f0f360d7c1ad8005009606f413d80af027a044c0078ef91d7e1b2409289071f2219c40298227003e016c3038017012e025419f833700a9003e0208397009602bc13b800906be292c13d835b069e00347ba8295068216b435386e50cf21ac4029800f0026016c0f980348027089c29e804d0a8a078c0f2809d0136014c30c8da9106e1dfc1268229006228b2007c041072e012c057800906b60d3c007834f002e00241af8041072e012c13d835b012e035c05880af04ee02b41a08053012a0e2400e801303ca078c00a804d0fc200e405b401d8812102c7c8801f0c4e28e200bc07100ea0dbc03c401381ae1ba41c48013209a27fc542807f14e1004e30c80a5052a02dc2a28da9106e1dfc3e0824d0bbe08a40438462801f014c04b80950e261a8c06b807514fe2a84374803a800b0024020800b000a0522004c397008200240078001022e06f2007c041072e002402580cb00ba089400e4009854e0024000800b8352001a004c0bb00dd001e1af834f06b601041cb804b02ea03b40a9815702f205f40048d8506820a9c15182a50016022c0398007001e086c0ef80430526089c04c802b050e014c0428a0f00d629144fa82fd146d001e04580731de2129c329841502ca004c14985f10466070c1d680068027022c0398d71040e0f5c003400f812e003c11386531b7611f420e8017040e0cd2007c1db00ad002e15282a702f205f40208115002601bc02c801b0d0a101c463800f0016116202ec2a700dd015e02e81ab116e3da44b581ca801306a40d6839700823b4408b80a301120e5c004805680b702cc04b4059880e0032007c0010cea003c0338f9102fa27940c4818f03221a9c02c86030a36064c33b834f072e0d7c0df8ebf04f6078c02d80db0232064c3538ebf012e018c0d588b705ba017c0e5406380aa02542b080830e4629e202ac09f1385003e35381930cea19bc02080531d260214465834f072e0d7c04b814f00aa018c5af800e80c7018c05487130162027e54c808f1459) (ReplayFast.packedGroup 3 0xec01f400b8e4601c415c803704520a542bc800b0d46014a005c72300da01ec25780370c1e1af431b86eb001202042d6803f0b0e3f64406881300160184049400b8d4e10543f085bd07c2009417040098b0a2a3c3c0866c800f0004002800300820d0403a834f145a01441af89c306b608a44f6869d057201544e18a7f154e01d43058559052a16b455086c1000e29143138053071219a4546877d0ada15441278ef301224022003c0750dd22a9c2ac8e25014e2a342b68094800b359c00840039b0a0a9c0028009072e0d04000834f06be0d6c007800b000e09ec001806f0d0a01640ff40038242039c01380ef1f26)) (q (ReplayFast.packedGroup 2 0x1041a080970d3a0ae40478a930b5a1a9c54d802d0b0e1aec53c85bd003200cc0238115061e014c100804e80130d3c00280410e4601c40048029005a025c353808106be023c01b4009869e1c8c03886eb000a000c14a834106be01b401b835b0d7a08a404b82b9001615b4034805309561a8c00480810b5a) (ReplayFast.packedGroup 1 0x10082000a000c37f0001000e02483a7054e0014037835b00020d3c0038009144e0d7c4de807d0dd600140018559072e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23455 : (runProg 6 (evenMask 217) (s23455,get4 s23455 0) p23455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h92 h96 h106 h112 h116
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R Z5488 u48 48) u112 112),Z917,Z917⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6779,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u65 Z202 65),Z4182,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1165 87),Z5816,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2027,Z7190,Z2027,Z2027⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z467 78),(R (R (R Z4564 u48 48) u106 106) u112 112),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1346,Z6138,Z1346,Z1346⟩,⟨Z2241,(R Z7700 u92 92),Z2241,Z2241⟩,Z3183⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5038 u15 15) u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z6474,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,(R Z2452 u112 112),Z3534⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z5564,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),Z6878,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u78 Z274 78),Z4290,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1212 87),(R (R Z5846 u48 48) u112 112),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2078 u112 112),Z7266,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z2955 57)⟩,⟨⟨Z543,Z4634,Z543,Z543⟩,⟨(R Z1417 u32 32),Z6218,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2304,Z7772,Z2304,Z2304⟩,(R u64 Z3265 64)⟩,⟨⟨Z736,(R Z5105 u106 106),Z736,Z736⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z6534,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,(R Z2634 u52 52),Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3882,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1082,(R (R Z5690 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1957,Z7047,Z1957,Z1957⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z347 4),(R Z4382 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1265 121),Z5974,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2143,Z7405,Z2143,Z2143⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z581 68),Z4678,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,Z6318,Z1500,Z1500⟩,Z2346,Z3376⟩,⟨⟨Z756,(R (R Z5176 u48 48) u112 112),Z756,Z756⟩,⟨Z1761,Z6614,Z1761,Z1761⟩,(R u116 Z2709 116),Z3684⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4118 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1119,Z1119⟩,⟨Z1998,Z7129,Z1998,Z1998⟩,(R u57 Z2917 57)⟩,⟨⟨(R u1 Z395 1),Z4506,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1300,Z6042,Z1300,Z1300⟩,⟨Z2210,Z7527,Z2210,Z2210⟩,(R u116 Z3086 116)⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4972 u15 15) u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1541 96),Z6390,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2418,Z3441⟩,⟨⟨(R u65 Z845 65),Z5396,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z6733,Z1815,Z1815⟩,(R u53 Z2731 53),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z961 87),(R (R Z5492 u48 48) u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1871,Z6785,Z1871,Z1871⟩,(R u53 Z2754 53)⟩,⟨⟨(R u65 Z214 65),Z4254,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1176 87),(R (R Z5820 u48 48) u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2033,Z7196,Z2033,Z2033⟩,(R u121 Z2943 121)⟩,⟨⟨Z493,(R (R Z4594 u48 48) u112 112),Z493,Z493⟩,⟨Z1358,Z6154,Z1358,Z1358⟩,⟨(R Z2267 u48 48),(R Z7727 u92 92),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u78 Z694 78),(R Z5046 u15 15),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u87 Z1593 87),Z6484,(R u87 Z1593 87),(R u87 Z1593 87)⟩,(R u121 (R u117 Z2538 117) 121),Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R (R Z5569 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1929,Z6917,Z1929,Z1929⟩,(R u117 Z2786 117)⟩,⟨⟨(R Z304 u23 23),Z4310,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u96 Z1219 96),(R (R Z5850 u48 48) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2083,Z7294,Z2083,Z2083⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z4650 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1448,Z6246,Z1448,Z1448⟩,⟨Z2316,Z7788,Z2316,Z2316⟩,(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩,⟨⟨Z742,(R (R Z5131 u48 48) u112 112),Z742,Z742⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z6550,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,Z2665,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3891,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R (R Z5718 u48 48) u112 112),Z1090,Z1090⟩,⟨Z1965,Z7065,Z1965,Z1965⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z361 68),(R (R Z4394 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),Z5990,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2149,(R Z7423 u92 92),Z2149,Z2149⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z595 u92 92),Z4692,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1518,Z6334,Z1518,Z1518⟩,Z2354,Z3388⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5330 u106 106),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1765,Z6638,Z1765,Z1765⟩,(R u116 Z2715 116),Z3707⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4130,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1124,Z1124⟩,⟨Z2005,Z7137,Z2005,Z2005⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z418 65),Z4520,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1313,Z6062,Z1313,Z1313⟩,⟨Z2217,Z7546,Z2217,Z2217⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z651,(R Z5008 u15 15),Z651,Z651⟩,⟨(R u78 Z1545 78),Z6418,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2440,Z3472⟩,⟨⟨Z885,(R (R Z5400 u48 48) u112 112),Z885,Z885⟩,⟨(R u4 Z1822 4),Z6740,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2737 117),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5530,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),Z6821,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2758 53)⟩,⟨⟨Z228,Z4270,Z228,Z228⟩,⟨(R u87 Z1180 87),(R (R Z5838 u48 48) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2057,(R Z7227 u92 92),Z2057,Z2057⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z518 u15 15),Z4606,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1389 u92 92),Z6174,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2289 u106 106) u112 112),Z7744,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u78 Z698 78),(R Z5078 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1597 87),(R Z6506 u92 92),(R u87 Z1597 87),(R u87 Z1597 87)⟩,Z2560,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3874,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),Z5586,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,Z6940,Z1937,Z1937⟩,Z2805⟩,⟨⟨Z329,Z4338,Z329,Z329⟩,⟨(R u96 Z1226 96),Z5923,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2121 121),Z7317,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2999⟩,⟨⟨(R u4 Z557 4),(R (R Z4660 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,Z6278,Z1470,Z1470⟩,⟨Z2321,Z7837,Z2321,Z2321⟩,Z3341⟩,⟨⟨Z747,(R (R (R Z5150 u48 48) u106 106) u112 112),Z747,Z747⟩,⟨(R u65 Z1698 65),Z6570,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2698 116),Z3642⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4074 u15 15),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R (R Z5732 u48 48) u112 112),Z1101,Z1101⟩,⟨Z1972,Z7076,Z1972,Z1972⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u68 Z373 68),Z4470,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z6006,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2157,(R Z7440 u92 92),Z2157,Z2157⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z626 78),Z4718,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u96 Z1530 96),Z6354,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u78 Z2383 78),Z3418⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z5362,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1787,Z6658,Z1787,Z1787⟩,(R u53 Z2721 53),Z3716⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4150 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1128,(R (R Z5789 u48 48) u112 112),Z1128,Z1128⟩,⟨Z2011,Z7152,Z2011,Z2011⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z430 65),Z4530,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u92 92),Z6082,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2222,Z7593,Z2222,Z2222⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z682 78),(R (R (R (R Z5014 u15 15) u48 48) u106 106) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1580 96),Z6436,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2444,Z3493⟩,⟨⟨Z899,Z5417,Z899,Z899⟩,⟨(R u4 Z1833 4),Z6750,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2741 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R Z5545 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),Z6844,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2762 53)⟩,⟨⟨(R Z254 u14 14),Z4282,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5842 u48 48) u112 112),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2066,(R Z7242 u92 92),Z2066,Z2066⟩,(R u57 Z2951 57)⟩,⟨⟨Z532,(R (R Z4622 u48 48) u112 112),Z532,Z532⟩,⟨Z1393,Z6202,Z1393,Z1393⟩,⟨(R (R Z2294 u106 106) u112 112),Z7759,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z702 78),Z5086,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1635 96),(R Z6520 u92 92),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u116 Z2599 116),Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3878,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5680 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,Z6997,Z1948,Z1948⟩,(R u53 Z2809 53)⟩,⟨⟨(R u4 Z340 4),Z4354,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),Z5962,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z7365,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z564 4),(R (R Z4668 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,Z6304,Z1496,Z1496⟩,Z2336,Z3359⟩,⟨⟨Z752,(R (R Z5172 u48 48) u112 112),Z752,Z752⟩,⟨Z1729,Z6589,Z1729,Z1729⟩,(R u116 Z2703 116),Z3675⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4094 u15 15) u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,(R (R Z5736 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1976,Z7087,Z1976,Z1976⟩,(R Z2882 u52 52)⟩,⟨⟨Z384,(R (R Z4486 u48 48) u112 112),Z384,Z384⟩,⟨Z1293,Z6018,Z1293,Z1293⟩,⟨Z2193,Z7483,Z2193,Z2193⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4914 u15 15) u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1537 96),Z6372,(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2401,Z3425⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1805,Z6716,Z1805,Z1805⟩,(R u53 Z2725 53),Z3722⟩⟩,⟨⟨⟨Z175,(R (R Z4164 u48 48) u112 112),Z175,Z175⟩,⟨(R u87 Z1160 87),(R (R Z5798 u48 48) u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2021,Z7174,Z2021,Z2021⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z461 u14 14),Z4546,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1340 u92 92),Z6114,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2237,Z7648,Z2237,Z2237⟩,Z3158⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5029 u15 15) u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z6458,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,(R Z2448 u112 112),Z3503⟩,⟨⟨Z913,(R (R (R Z5466 u48 48) u106 106) u112 112),Z913,Z913⟩,⟨(R u68 Z1853 68),Z6757,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2745 117),Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3791,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z938 u23 23),(R (R Z5489 u48 48) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1862 68),Z6780,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u65 Z206 65),Z4184,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1169 87),(R (R Z5817 u48 48) u112 112),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2028,(R Z7191 u92 92),Z2028,Z2028⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z472 78),(R Z4570 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1347,Z6140,Z1347,Z1347⟩,⟨Z2242,(R Z7702 u92 92),Z2242,Z2242⟩,(R Z3205 u128 128)⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5039 u15 15) u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1589 96),Z6478,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2507,Z3546⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R (R Z5566 u48 48) u112 112),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u117 Z1914 117),Z6886,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2783 117)⟩,⟨⟨Z277,Z4298,Z277,Z277⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z5847 u48 48) u112 112),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R Z2080 u112 112),Z7280,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u57 Z2956 57)⟩,⟨⟨Z544,Z4642,Z544,Z544⟩,⟨Z1418,Z6220,Z1418,Z1418⟩,⟨Z2306,Z7773,Z2306,Z2306⟩,(R u64 Z3266 64)⟩,⟨⟨Z737,(R (R Z5108 u48 48) u112 112),Z737,Z737⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),Z6538,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,(R Z2635 u52 52),Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3883,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1084,(R (R Z5691 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1961,Z7053,Z1961,Z1961⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z351 4),Z4386,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z5978,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2145,Z7408,Z2145,Z2145⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z583 68),Z4686,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1505,Z6322,Z1505,Z1505⟩,Z2347,Z3382⟩,⟨⟨Z757,(R (R Z5177 u48 48) u112 112),Z757,Z757⟩,⟨(R Z1762 u106 106),Z6616,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u116 Z2710 116),Z3690⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4120 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1120,(R (R (R Z5761 u48 48) u106 106) u112 112),Z1120,Z1120⟩,⟨Z2001,Z7132,Z2001,Z2001⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z396 1),Z4510,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1302,Z6044,Z1302,Z1302⟩,⟨Z2212,Z7528,Z2212,Z2212⟩,(R u116 Z3092 116)⟩,⟨⟨Z638,(R (R (R Z4995 u15 15) u48 48) u112 112),Z638,Z638⟩,⟨(R u96 (R u78 Z1542 78) 96),Z6402,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,(R (R Z2423 u15 15) u48 48),Z3469⟩,⟨⟨Z859,(R (R Z5397 u48 48) u112 112),Z859,Z859⟩,⟨Z1816,Z6735,Z1816,Z1816⟩,(R u53 Z2732 53),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z967,(R (R Z5493 u48 48) u112 112),Z967,Z967⟩,⟨(R u53 Z1874 53),Z6786,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u65 Z218 65),Z4258,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1177 87),(R (R Z5821 u48 48) u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2051 u48 48),Z7203,(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z514 u15 15),(R (R Z4596 u48 48) u112 112),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1363,Z6156,Z1363,Z1363⟩,⟨(R Z2268 u48 48),Z7733,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3209⟩,⟨⟨(R u78 Z695 78),(R Z5049 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u87 Z1594 87),(R Z6494 u92 92),(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u121 (R u117 Z2544 117) 121),Z3563⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5570 u48 48) u112 112),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1931,Z6932,Z1931,Z1931⟩,(R u117 Z2787 117)⟩,⟨⟨(R u87 Z315 87),Z4312,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u96 Z1222 96),(R (R Z5851 u48 48) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2086 57),Z7295,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z4652 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1450,Z6254,Z1450,Z1450⟩,⟨Z2318,Z7805,Z2318,Z2318⟩,Z3327⟩,⟨⟨Z743,Z5137,Z743,Z743⟩,⟨(R u1 Z1663 1),Z6554,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2693 116),Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4052 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,Z5723,Z1093,Z1093⟩,⟨Z1966,Z7069,Z1966,Z1966⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z366 68),(R (R Z4395 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),Z5998,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z7426,Z2151,Z2151⟩,(R u121 Z3028 121)⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u96 Z1527 96),Z6336,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2356,Z3412⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z5333 u48 48) u112 112),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1770,Z6644,Z1770,Z1770⟩,(R u116 Z2716 116),Z3710⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4134,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R (R (R Z5771 u48 48) u106 106) u112 112),Z1125,Z1125⟩,⟨Z2007,Z7140,Z2007,Z2007⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z422 65),Z4524,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1319,Z6070,Z1319,Z1319⟩,⟨Z2219,Z7554,Z2219,Z2219⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z679 78),(R Z5010 u15 15),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1546 78),Z6422,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2441,Z3473⟩,⟨⟨Z888,(R (R Z5401 u48 48) u112 112),Z888,Z888⟩,⟨(R u4 Z1825 4),Z6745,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2738 117),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z5531,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),Z6822,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2759 53)⟩,⟨⟨Z244,(R Z4275 u106 106),Z244,Z244⟩,⟨(R u87 Z1181 87),(R (R Z5839 u48 48) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2059,Z7230,Z2059,Z2059⟩,(R u57 Z2948 57)⟩,⟨⟨Z520,Z4610,Z520,Z520⟩,⟨(R Z1390 u92 92),Z6176,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2290 u106 106) u112 112),Z7745,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u78 Z699 78),Z5080,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1598,(R Z6510 u92 92),Z1598,Z1598⟩,(R Z2581 u52 52),Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3875,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5663 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1939,Z6956,Z1939,Z1939⟩,Z2806⟩,⟨⟨Z334,(R (R Z4342 u48 48) u112 112),Z334,Z334⟩,⟨(R u96 Z1228 96),Z5939,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),(R Z7350 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z4662 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1472,Z6294,Z1472,Z1472⟩,⟨Z2323,Z7843,Z2323,Z2323⟩,Z3352⟩,⟨⟨Z748,(R (R Z5158 u48 48) u112 112),Z748,Z748⟩,⟨Z1706,Z6578,Z1706,Z1706⟩,(R u116 Z2699 116),Z3647⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4080 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R (R Z5733 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1973,Z7078,Z1973,Z1973⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u68 Z377 68),(R Z4474 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1282,Z6010,Z1282,Z1282⟩,⟨Z2159,(R Z7441 u92 92),Z2159,Z2159⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z627 78),Z4722,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1533,(R Z6358 u92 92),Z1533,Z1533⟩,(R u78 Z2384 78),Z3420⟩,⟨⟨(R u96 Z790 96),(R (R Z5366 u48 48) u112 112),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1799,Z6674,Z1799,Z1799⟩,(R u53 Z2722 53),Z3718⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4154,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1156 87),Z5794,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2012,Z7160,Z2012,Z2012⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z431 65),Z4538,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u92 92),Z6086,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2224,Z7602,Z2224,Z2224⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z683 78),(R (R Z5015 u15 15) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6440,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,Z2445,Z3495⟩,⟨⟨Z901,(R (R Z5424 u48 48) u112 112),Z901,Z901⟩,⟨(R u4 Z1836 4),Z6752,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2742 117),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z5550 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z6845,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u78 Z262 78),(R (R Z4286 u48 48) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5843 u48 48) u112 112),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2068,Z7253,Z2068,Z2068⟩,(R u57 Z2952 57)⟩,⟨⟨Z538,(R (R Z4624 u48 48) u112 112),Z538,Z538⟩,⟨Z1397,Z6209,Z1397,Z1397⟩,⟨Z2295,Z7760,Z2295,Z2295⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z703 78),Z5087,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1640 96),(R Z6522 u92 92),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u116 Z2601 116),Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3879,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5687 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,Z7038,Z1949,Z1949⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z341 4),Z4362,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5964,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u106 106),Z7392,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z4670 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,(R Z6306 u92 92),Z1497,Z1497⟩,Z2342,Z3372⟩,⟨⟨Z753,(R (R Z5173 u48 48) u112 112),Z753,Z753⟩,⟨Z1734,Z6602,Z1734,Z1734⟩,(R u116 Z2705 116),Z3677⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4096 u15 15) u48 48) u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1115,(R (R Z5737 u48 48) u112 112),Z1115,Z1115⟩,⟨Z1977,Z7092,Z1977,Z1977⟩,(R u116 Z2898 116)⟩,⟨⟨Z387,(R (R Z4488 u48 48) u112 112),Z387,Z387⟩,⟨Z1294,Z6030,Z1294,Z1294⟩,⟨Z2196,(R Z7513 u92 92),Z2196,Z2196⟩,Z3052⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4945 u15 15) u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z6378,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,Z2412,Z3427⟩,⟨⟨(R u1 Z814 1),(R Z5380 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,Z6719,Z1808,Z1808⟩,(R u53 Z2726 53),Z3726⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4166,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1161 87),(R (R Z5799 u48 48) u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2024,Z7176,Z2024,Z2024⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z462 u14 14),Z4548,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1341,Z6122,Z1341,Z1341⟩,⟨Z2238,Z7682,Z2238,Z2238⟩,(R u64 Z3169 64)⟩,⟨⟨(R u78 Z687 78),(R Z5032 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1585 96),Z6462,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R Z2449 u112 112),Z3505⟩,⟨⟨Z914,(R (R Z5474 u48 48) u112 112),Z914,Z914⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6758,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u117 Z2747 117),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z948 87),(R (R Z5490 u48 48) u112 112),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6781,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u117 Z2752 117)⟩,⟨⟨(R u65 Z208 65),Z4186,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1172 87),(R (R Z5818 u48 48) u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2029,Z7194,Z2029,Z2029⟩,(R u121 Z2941 121)⟩,⟨⟨(R u78 Z478 78),(R Z4584 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1349,Z6146,Z1349,Z1349⟩,⟨Z2245,(R Z7712 u92 92),Z2245,Z2245⟩,(R Z3206 u128 128)⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5040 u15 15) u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1591,Z6480,Z1591,Z1591⟩,(R u57 (R u53 Z2512 53) 57),Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R Z5567 u48 48) u112 112),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u117 Z1917 117),Z6898,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2784 117)⟩,⟨⟨Z281,Z4306,Z281,Z281⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z5848 u48 48) u112 112),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨(R Z2081 u112 112),Z7287,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 Z2973 121)⟩,⟨⟨Z545,Z4644,Z545,Z545⟩,⟨(R Z1419 u32 32),Z6224,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2310,Z7782,Z2310,Z2310⟩,(R u64 Z3269 64)⟩,⟨⟨Z739,Z5114,Z739,Z739⟩,⟨(R (R u96 Z1656 96) u128 128),Z6542,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2639,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,(R (R Z5692 u48 48) u112 112),Z1087,Z1087⟩,⟨Z1963,Z7056,Z1963,Z1963⟩,(R u117 Z2835 117)⟩,⟨⟨(R u4 Z352 4),Z4390,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),Z5982,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2147,Z7411,Z2147,Z2147⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z587 68),Z4688,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1507,Z6326,Z1507,Z1507⟩,Z2348,Z3385⟩,⟨⟨Z758,Z5192,Z758,Z758⟩,⟨(R Z1763 u106 106),Z6618,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u116 Z2713 116),Z3692⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4126,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1121,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1121,Z1121⟩,⟨Z2002,Z7133,Z2002,Z2002⟩,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z398 1),Z4512,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,Z6046,Z1305,Z1305⟩,⟨Z2215,Z7531,Z2215,Z2215⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z640,(R Z5001 u15 15),Z640,Z640⟩,⟨(R u78 Z1543 78),(R Z6406 u92 92),(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2438,Z3470⟩,⟨⟨Z864,(R (R Z5398 u48 48) u112 112),Z864,Z864⟩,⟨Z1817,Z6736,Z1817,Z1817⟩,(R u53 Z2735 53),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,Z5506,Z970,Z970⟩,⟨(R u53 Z1879 53),Z6787,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2756 53)⟩,⟨⟨(R u65 Z219 65),Z4266,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1178 87),(R (R Z5822 u48 48) u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2054 u48 48),Z7209,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z515 u15 15),Z4598,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1364,Z6158,Z1364,Z1364⟩,⟨Z2276,Z7736,Z2276,Z2276⟩,Z3211⟩,⟨⟨(R u78 Z696 78),(R Z5053 u15 15),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1595,(R Z6497 u92 92),Z1595,Z1595⟩,(R u121 (R u117 Z2550 117) 121),Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R (R Z5571 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1933,Z6934,Z1933,Z1933⟩,(R u117 Z2788 117)⟩,⟨⟨(R u87 Z321 87),Z4322,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u96 Z1223 96),(R (R Z5852 u48 48) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2089 57),(R Z7296 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z4656 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1453,Z6262,Z1453,Z1453⟩,⟨Z2319,Z7812,Z2319,Z2319⟩,Z3331⟩,⟨⟨Z744,(R (R Z5141 u48 48) u112 112),Z744,Z744⟩,⟨(R u65 Z1689 65),Z6557,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2694 116),Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4058 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R (R Z5725 u48 48) u112 112),Z1098,Z1098⟩,⟨Z1969,Z7070,Z1969,Z1969⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R u68 Z367 68),(R (R Z4396 u48 48) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1277 121),Z6000,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2154,Z7428,Z2154,Z2154⟩,(R u121 Z3029 121)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4706,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1528 96),Z6338,(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2365,Z3413⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z5339,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1773,Z6653,Z1773,Z1773⟩,(R u116 Z2717 116),Z3712⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4142,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1126,(R (R (R Z5772 u48 48) u106 106) u112 112),Z1126,Z1126⟩,⟨Z2008,Z7141,Z2008,Z2008⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4526 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1334,Z6074,Z1334,Z1334⟩,⟨Z2220,Z7561,Z2220,Z2220⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z680 78),(R (R Z5012 u15 15) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,Z6426,Z1553,Z1553⟩,Z2442,Z3488⟩,⟨⟨Z895,(R (R Z5402 u48 48) u112 112),Z895,Z895⟩,⟨(R u4 Z1827 4),Z6748,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2739 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z5535 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z6823,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2760 53)⟩,⟨⟨(R Z249 u14 14),(R Z4276 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1182,(R (R Z5840 u48 48) u112 112),Z1182,Z1182⟩,⟨Z2060,Z7231,Z2060,Z2060⟩,(R u57 Z2949 57)⟩,⟨⟨Z525,Z4614,Z525,Z525⟩,⟨(R Z1391 u92 92),Z6186,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2291 u106 106) u112 112),Z7751,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3237⟩,⟨⟨(R u78 Z700 78),(R (R Z5081 u48 48) u112 112),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 Z1599 87),(R Z6514 u92 92),(R u87 Z1599 87),(R u87 Z1599 87)⟩,(R Z2582 u52 52),Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3876,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1942,Z6976,Z1942,Z1942⟩,(R u53 Z2807 53)⟩,⟨⟨(R u4 Z335 4),(R (R Z4344 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,Z5954,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z7358,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z561 4),(R (R Z4664 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1473,Z6298,Z1473,Z1473⟩,Z2325,Z3353⟩,⟨⟨Z749,(R (R Z5165 u48 48) u112 112),Z749,Z749⟩,⟨Z1712,Z6581,Z1712,Z1712⟩,(R u116 Z2700 116),Z3651⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4088 u15 15),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1107,(R (R Z5734 u48 48) u112 112),Z1107,Z1107⟩,⟨Z1974,Z7079,Z1974,Z1974⟩,Z2859⟩,⟨⟨(R u68 Z378 68),Z4478,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,Z6014,Z1288,Z1288⟩,⟨Z2161,Z7449,Z2161,Z2161⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z628 78),Z4726,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u78 Z1534 78),Z6362,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u78 Z2394 78),Z3422⟩,⟨⟨(R u96 Z792 96),Z5372,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1802,Z6678,Z1802,Z1802⟩,(R u53 Z2723 53),Z3719⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4158,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1157 87),(R (R Z5796 u48 48) u112 112),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2014,Z7167,Z2014,Z2014⟩,(R u121 Z2933 121)⟩,⟨⟨Z436,Z4540,Z436,Z436⟩,⟨(R Z1338 u92 92),Z6088,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2233,Z7620,Z2233,Z2233⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5022 u15 15) u48 48) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1582 96),(R Z6450 u92 92),(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2446,Z3498⟩,⟨⟨Z908,(R (R Z5447 u48 48) u112 112),Z908,Z908⟩,⟨(R u68 Z1848 68),(R Z6753 u92 92),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2743 117),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R Z5552 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),Z6860,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u78 Z263 78),(R (R Z4287 u48 48) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1208 u32 32),(R (R Z5844 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2072,Z7254,Z2072,Z2072⟩,(R u57 Z2953 57)⟩,⟨⟨Z540,Z4626,Z540,Z540⟩,⟨Z1398,Z6210,Z1398,Z1398⟩,⟨Z2299,Z7763,Z2299,Z2299⟩,(R Z3261 u128 128)⟩,⟨⟨(R u78 Z704 78),(R Z5092 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 Z1646 96),(R Z6524 u92 92),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u116 Z2602 116),Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R (R Z5688 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1952,Z7041,Z1952,Z1952⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z345 4),Z4366,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),Z5966,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2137,Z7399,Z2137,Z2137⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4672 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,Z6310,Z1498,Z1498⟩,Z2344,Z3373⟩,⟨⟨Z754,(R (R Z5174 u48 48) u112 112),Z754,Z754⟩,⟨Z1744,Z6606,Z1744,Z1744⟩,(R u116 Z2706 116),Z3682⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4100 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,Z5752,Z1116,Z1116⟩,⟨Z1986,(R Z7124 u92 92),Z1986,Z1986⟩,(R u116 Z2904 116)⟩,⟨⟨(R u1 Z389 1),Z4490,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,Z6034,Z1296,Z1296⟩,⟨Z2198,(R Z7514 u92 92),Z2198,Z2198⟩,(R u64 Z3071 64)⟩,⟨⟨(R u78 Z633 78),(R Z4951 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1539 96),Z6386,(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2413,Z3428⟩,⟨⟨(R u65 Z840 65),(R (R Z5383 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z6731,Z1813,Z1813⟩,(R u53 Z2728 53),Z3727⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4170,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1163 87),(R (R Z5800 u48 48) u112 112),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2025,Z7182,Z2025,Z2025⟩,(R u121 Z2937 121)⟩,⟨⟨Z464,(R Z4558 u106 106),Z464,Z464⟩,⟨Z1342,(R Z6126 u92 92),Z1342,Z1342⟩,⟨Z2239,(R Z7693 u92 92),Z2239,Z2239⟩,(R u64 Z3170 64)⟩,⟨⟨(R u78 Z688 78),(R (R (R Z5036 u15 15) u48 48) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1586 96),Z6466,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R Z2450 u112 112),Z3530⟩,⟨⟨Z915,Z5479,Z915,Z915⟩,⟨(R u68 Z1857 68),Z6767,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2748 117),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3803,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z956 87),(R (R Z5491 u48 48) u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z6782 u92 92),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,Z2753⟩,⟨⟨(R u65 Z212 65),Z4188,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1175 87),(R (R Z5819 u48 48) u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2030,Z7195,Z2030,Z2030⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z490 u106 106),(R Z4586 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1353,Z6150,Z1353,Z1353⟩,⟨(R Z2264 u48 48),(R Z7720 u92 92),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u78 Z693 78),(R (R (R Z5041 u15 15) u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1592,Z6482,Z1592,Z1592⟩,(R u57 (R u53 Z2518 53) 57),Z3548⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5568 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1924,Z6910,Z1924,Z1924⟩,(R u117 Z2785 117)⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4308,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z5849 u48 48) u112 112),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R Z2082 u112 112),Z7293,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z2974 121)⟩,⟨⟨Z546,Z4646,Z546,Z546⟩,⟨(R Z1420 u32 32),Z6234,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2313,Z7787,Z2313,Z2313⟩,(R u64 Z3275 64)⟩,⟨⟨Z740,(R Z5128 u106 106),Z740,Z740⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z6546,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,(R u116 Z2649 116),Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3886,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R (R (R Z5710 u48 48) u106 106) u112 112),Z1088,Z1088⟩,⟨Z1964,Z7062,Z1964,Z1964⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R u4 Z353 4),(R (R Z4393 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R Z5986 u92 92),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2148,Z7417,Z2148,Z2148⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z590 68),Z4690,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1509,Z6330,Z1509,Z1509⟩,Z2353,Z3386⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5320 u48 48) u112 112),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1764 u106 106),Z6634,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u116 Z2714 116),Z3696⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4128,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1123,Z1123⟩,⟨Z2004,Z7134,Z2004,Z2004⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z415 65),Z4518,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1311,Z6054,Z1311,Z1311⟩,⟨Z2216,Z7536,Z2216,Z2216⟩,Z3105⟩,⟨⟨Z641,(R (R (R Z5005 u15 15) u48 48) u112 112),Z641,Z641⟩,⟨Z1544,Z6410,Z1544,Z1544⟩,Z2439,Z3471⟩,⟨⟨Z882,(R (R Z5399 u48 48) u112 112),Z882,Z882⟩,⟨Z1818,(R Z6737 u92 92),Z1818,Z1818⟩,(R u53 Z2736 53),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3809,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R (R Z5525 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z6803,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2757 53)⟩,⟨⟨Z225,Z4268,Z225,Z225⟩,⟨(R u87 Z1179 87),Z5837,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2056 u48 48),Z7221,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z2946⟩,⟨⟨Z517,Z4602,Z517,Z517⟩,⟨(R Z1388 u92 92),Z6160,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2278,Z7743,Z2278,Z2278⟩,(R u64 Z3218 64)⟩,⟨⟨(R u78 Z697 78),Z5076,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u87 Z1596 87),(R Z6502 u92 92),(R u87 Z1596 87),(R u87 Z1596 87)⟩,(R u121 (R u117 Z2551 117) 121),Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3873,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),Z5576,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1935,(R Z6935 u92 92),Z1935,Z1935⟩,(R u117 Z2789 117)⟩,⟨⟨(R u87 Z327 87),Z4324,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1224,Z5862,Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z7301,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z4658 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,Z6270,Z1469,Z1469⟩,⟨Z2320,Z7827,Z2320,Z2320⟩,Z3337⟩,⟨⟨Z746,(R Z5148 u106 106),Z746,Z746⟩,⟨(R u65 Z1694 65),Z6558,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2697 116),Z3641⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4060 u15 15),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1100,Z5730,Z1100,Z1100⟩,⟨Z1971,(R Z7071 u92 92),Z1971,Z1971⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z372 68),Z4406,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z6002,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2156,(R Z7438 u92 92),Z2156,Z2156⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4714,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6340,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,Z2382,Z3417⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5356 u48 48) u112 112),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1782,Z6654,Z1782,Z1782⟩,(R u116 Z2718 116),Z3713⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4146,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1127,(R (R (R Z5773 u48 48) u106 106) u112 112),Z1127,Z1127⟩,⟨Z2010,Z7142,Z2010,Z2010⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4528 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1335 u92 92),Z6078,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2221,(R Z7582 u92 92),Z2221,Z2221⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z681 78),(R (R Z5013 u15 15) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1566,Z6434,Z1566,Z1566⟩,Z2443,Z3489⟩,⟨⟨Z897,Z5407,Z897,Z897⟩,⟨(R u4 Z1831 4),Z6749,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2740 117),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R Z6836 u92 92),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z250 u14 14),Z4278,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1198,(R (R Z5841 u48 48) u112 112),Z1198,Z1198⟩,⟨Z2062,Z7232,Z2062,Z2062⟩,(R u57 Z2950 57)⟩,⟨⟨Z526,Z4618,Z526,Z526⟩,⟨(R Z1392 u92 92),Z6194,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2293 u112 112),Z7755,(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z701 78),Z5084,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 Z1634 96),(R Z6518 u92 92),(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2585,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3877,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5673 u48 48) u112 112),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1945,(R Z6989 u92 92),Z1945,Z1945⟩,(R u53 Z2808 53)⟩,⟨⟨(R u4 Z339 4),Z4350,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),Z5958,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z7359,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z4666 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,Z6302,Z1495,Z1495⟩,Z2334,Z3355⟩,⟨⟨Z751,Z5171,Z751,Z751⟩,⟨Z1726,Z6585,Z1726,Z1726⟩,(R u116 Z2701 116),Z3674⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4092 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1113,(R (R Z5735 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1975,Z7085,Z1975,Z1975⟩,(R u64 Z2879 64)⟩,⟨⟨(R u68 Z379 68),Z4482,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1291,Z6016,Z1291,Z1291⟩,⟨Z2189,Z7450,Z2189,Z2189⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z629 78),Z4730,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u78 Z1536 78),Z6370,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R (R Z2395 u106 106) u112 112),Z3424⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z5374 u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1803,Z6690,Z1803,Z1803⟩,(R u53 Z2724 53),Z3721⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4162 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1158 87),(R (R Z5797 u48 48) u112 112),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2016,Z7173,Z2016,Z2016⟩,(R u121 Z2934 121)⟩,⟨⟨Z440,Z4542,Z440,Z440⟩,⟨Z1339,Z6110,Z1339,Z1339⟩,⟨Z2236,Z7627,Z2236,Z2236⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z685 78),(R Z5027 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 Z1583 96),Z6454,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2447,Z3501⟩,⟨⟨Z911,(R (R Z5457 u48 48) u112 112),Z911,Z911⟩,⟨(R u68 Z1851 68),Z6756,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2744 117),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R (R Z5559 u48 48) u112 112),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u117 Z1911 117),Z6871,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2781 117)⟩,⟨⟨(R u78 Z268 78),(R (R Z4288 u48 48) u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R Z5845 u48 48) u112 112),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R Z2077 u112 112),Z7262,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u57 Z2954 57)⟩,⟨⟨Z541,Z4628,Z541,Z541⟩,⟨(R Z1415 u32 32),Z6211,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2302,Z7771,Z2302,Z2302⟩,Z3263⟩,⟨⟨Z733,(R (R Z5095 u48 48) u112 112),Z733,Z733⟩,⟨(R u96 (R Z1653 u92 92) 96),Z6533,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,Z2611,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1079,(R (R Z5689 u48 48) u112 112),Z1079,Z1079⟩,⟨Z1954,(R Z7042 u92 92),Z1954,Z1954⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z346 4),Z4374,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1251 57),Z5970,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2141,(R Z7400 u92 92),Z2141,Z2141⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z577 68),Z4674,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,Z6314,Z1499,Z1499⟩,Z2345,Z3375⟩,⟨⟨Z755,(R (R Z5175 u48 48) u112 112),Z755,Z755⟩,⟨(R Z1760 u106 106),Z6610,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u116 Z2707 116),Z3683⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4114 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,(R Z5753 u106 106),Z1118,Z1118⟩,⟨Z1995,Z7128,Z1995,Z1995⟩,(R Z2909 u128 128)⟩,⟨⟨(R u1 Z392 1),Z4498,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1299,Z6036,Z1299,Z1299⟩,⟨Z2207,Z7523,Z2207,Z2207⟩,(R Z3076 u52 52)⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4959 u15 15) u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z6388,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,Z2415,Z3430⟩,⟨⟨(R u65 Z843 65),(R (R Z5390 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z6732,Z1814,Z1814⟩,(R u53 Z2729 53),Z3729⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4174,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1164 87),(R (R Z5801 u48 48) u112 112),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2026,Z7188,Z2026,Z2026⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4562 u48 48) u106 106) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1344,Z6130,Z1344,Z1344⟩,⟨Z2240,(R Z7694 u92 92),Z2240,Z2240⟩,(R u64 Z3174 64)⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5037 u15 15) u48 48) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u87 Z1587 87) 96),Z6470,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,(R Z2451 u112 112),Z3531⟩,⟨⟨Z916,(R (R Z5481 u48 48) u112 112),Z916,Z916⟩,⟨(R u68 Z1859 68),Z6773,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2749 117),Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23455 ok23455)
