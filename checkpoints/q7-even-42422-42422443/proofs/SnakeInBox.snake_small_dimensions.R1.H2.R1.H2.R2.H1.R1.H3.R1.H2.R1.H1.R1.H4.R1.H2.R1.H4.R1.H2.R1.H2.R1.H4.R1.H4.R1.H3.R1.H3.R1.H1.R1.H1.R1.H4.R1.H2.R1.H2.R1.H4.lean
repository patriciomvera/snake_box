import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s23159 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8926396470) (lf 90119) (lf 90119)) (node (lf 10625473221738958618640) (lf 963883575726948406) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 47834057990211) (lf 990868890144440332) (lf 47834057990211) (lf 47834057990211)) (lf 16040911023)) (node (node (lf 13624254603) (lf 810734797835190300) (lf 13624254603) (lf 13624254603)) (node (lf 12550774955) (lf 125352647983204) (lf 12550774955) (lf 12550774955)) (node (lf 114912858267791) (lf 6789140490831622602772) (lf 114912858267791) (lf 114912858267791)) (lf 3293443)) (node (node (lf 12013756563) (lf 102263037575196) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1022425977399590938) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270018969750) (lf 7010483408616565243930) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3473751)) (node (node (lf 18143888236557) (lf 8486529181489698734110) (lf 18143888236557) (lf 18143888236557)) (node (lf 368669) (lf 127558583386206) (lf 368669) (lf 368669)) (node (lf 108203214782563847118798918) (lf 8117540271112959230008) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 117653515763717))) (node (node (node (lf 1597603) (lf 116557158711372) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 954865383906115642) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 5903651735997144842254) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1859795)) (node (node (lf 43433863667727) (lf 927836086473162780) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739076749) (lf 1022421578413490188) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448465) (lf 8117504222524730900500) (lf 14027448465) (lf 14027448465)) (lf 3195157)) (node (node (lf 47832447049751) (lf 1026937269984591900) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 1022408385884373028) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832722075) (lf 990876586725834778) (lf 14832722075) (lf 14832722075)) (lf 3211625)) (node (node (lf 6241361941) (lf 1026915281496997932) (lf 6241361941) (lf 6241361941)) (node (lf 8523341855) (lf 8117234002149041668108) (lf 8523341855) (lf 8523341855)) (node (lf 62129454227529) (lf 891820484667686980) (lf 62129454227529) (lf 62129454227529)) (lf 86870478733342))) (node (node (node (lf 1171591) (lf 116557293158484) (lf 1171591) (lf 1171591)) (node (lf 127004935774371) (lf 126452159529036) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270277) (lf 8117423154432903200782) (lf 14564270277) (lf 14564270277)) (lf 16443416757)) (node (node (lf 1140973581) (lf 95665028186140) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155307) (lf 1022425976594284558) (lf 105015240155307) (lf 105015240155307)) (node (lf 51133264076821) (lf 7010483406417541988374) (lf 51133264076821) (lf 51133264076821)) (lf 3260709)) (node (node (lf 3825410071) (lf 8322416668) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 1022421580829409328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364353055) (lf 855771896439357472) (lf 69825364353055) (lf 69825364353055)) (lf 3391869)) (node (node (lf 34636696870927) (lf 963865985285799982) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819218590) (lf 693631314737446924) (lf 12819218590) (lf 12819218590)) (lf 1941675) (lf 94566926090284))) (node (node (node (lf 1384581) (lf 126451354222599) (lf 1384581) (lf 1384581)) (node (lf 7046832169) (lf 113258154393678) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114947140) (lf 675621314274443284) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2007225)) (node (node (lf 14026940557) (lf 113254932594716) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 1044959918052671508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834291348) (lf 7674701301061115166742) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3547567)) (node (node (lf 12416458905) (lf 837756399626174494) (lf 12416458905) (lf 12416458905)) (node (lf 104466155454634) (lf 1022438074846249028) (lf 104466155454634) (lf 104466155454634)) (node (lf 1859779) (lf 7010591507102250238000) (lf 1859779) (lf 1859779)) (lf 95666437472284)) (node (node (lf 105014166282383) (lf 954862084565925940) (lf 105014166282383) (lf 105014166282383)) (node (lf 13624729795) (lf 7010591487311040937996) (lf 13624729795) (lf 13624729795)) (lf 8389501005) (lf 95666572230702)))) (node (node (node (node (lf 548883) (lf 8926494774) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 1035945568885194806) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 666610816484802574) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13577312605488510992464)) (node (node (lf 11476885643) (lf 927828389891653660) (lf 11476885643) (lf 11476885643)) (node (lf 11745452171) (lf 126452293828710) (lf 11745452171) (lf 11745452171)) (node (lf 936862535504150670) (lf 7231952420594004721684) (lf 936862535504150670) (lf 936862535504150670)) (lf 3211529)) (node (node (lf 46732801187861) (lf 126450682920988) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 1022407286104293408) (lf 12550840499) (lf 12550840499)) (node (lf 1549287205854838808) (lf 720660609083113498) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3227993)) (node (node (lf 51129237069845) (lf 1035914784170360862) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389042205) (lf 7010402336126691033100) (lf 8389042205) (lf 8389042205)) (node (lf 131407277777095) (lf 8117450202418946539582) (lf 131407277777095) (lf 131407277777095)) (lf 126450682527749))) (node (node (node (lf 172037) (lf 8926494796) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 1035930177198932026) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 6493974567954688507918) (lf 7047028807) (lf 7047028807)) (lf 2007157)) (node (node (lf 96217938927759) (lf 94565516541980) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062946280693907596) (lf 1022435872064864268) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 8560280123490093989908) (lf 14430150867) (lf 14430150867)) (lf 3162391)) (node (node (lf 84023517546408279848181766) (lf 116556688949276) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 1022435873675477028) (lf 134702591025317) (lf 134702591025317)) (node (lf 14765605018) (lf 747685505382268960) (lf 14765605018) (lf 14765605018)) (lf 3375473)) (node (node (lf 18144022454287) (lf 94566456721452) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576082975) (lf 6051207673089068548108) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638257833) (lf 990899676470018116) (lf 15638257833) (lf 15638257833)) (lf 954849991481524254))) (node (node (node (lf 204807) (lf 116557293273172) (lf 204807) (lf 204807)) (node (lf 8486285992611741450374) (lf 7896161339924160348238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560262142083443769540) (lf 882783598598979598) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8523800631)) (node (node (lf 2214731789) (lf 837768490630152220) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155279) (lf 1022401787740766228) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762974708232082422267924) (lf 7969714098252183502870) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3457327)) (node (node (lf 5972893717) (lf 774706005648179230) (lf 5972893717) (lf 5972893717)) (node (lf 3825655861) (lf 96763667791920) (lf 3825655861) (lf 3825655861)) (node (lf 1810641) (lf 8560181050895361425440) (lf 1810641) (lf 1810641)) (lf 3359103)) (node (node (lf 52228882882575) (lf 98963563135028) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228325425) (lf 7010483400919983849484) (lf 4228325425) (lf 4228325425)) (lf 1859787) (lf 94565516541959))) (node (node (node (lf 1646737) (lf 126452897923174) (lf 1646737) (lf 1646737)) (node (lf 15637749927) (lf 963886876812034132) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139599) (lf 8117261028144852451348) (lf 44535523139599) (lf 44535523139599)) (lf 1777849)) (node (node (lf 7674638256168252850316) (lf 126450682740764) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7583703085) (lf 1022421579084578838) (lf 7583703085) (lf 7583703085)) (node (lf 48934106488855) (lf 7674728322658879438870) (lf 48934106488855) (lf 48934106488855)) (lf 3260743)) (node (node (lf 1269787) (lf 963857187447865374) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1022435875957178438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076773038304280644) (lf 855780692532379696) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 98965106622492)) (node (node (lf 105014031999119) (lf 1026919678603984948) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 8117396131735627300876) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 95666572345390)))) (node (node (node (node (lf 1138823) (lf 927843783054671877) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 126452293746742) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 6789077437138304417806) (lf 118211393151171) (lf 118211393151171)) (lf 111830139851395718072385586)) (node (node (lf 80999653353768227677749252) (lf 1035914782559158300) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1022398488668962828) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 8560117993903508357140) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3195149)) (node (node (lf 117110136316053) (lf 954876376337989660) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 1022421579755667488) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 828747000140202010) (lf 14564384969) (lf 14564384969)) (lf 3514795)) (node (node (lf 18143888187405) (lf 783720901618548780) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341807) (lf 5682263784414951669772) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394310) (lf 8117504245614475083838) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9060614172))) (node (node (node (lf 1220741) (lf 113258624057422) (lf 1220741) (lf 1220741)) (node (lf 8412526040113556504708) (lf 113258019799116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 7674566188674247294990) (lf 5973352521) (lf 5973352521)) (lf 7852564565)) (node (node (lf 113810124955787) (lf 95661135872028) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189349391) (lf 1022398488803180558) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761491) (lf 7010456384819777716246) (lf 1761491) (lf 1761491)) (lf 3522841)) (node (node (lf 711652314142883974) (lf 117656066375708) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098979476296319124) (lf 1022421580158320678) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718556749) (lf 7674638256163890004000) (lf 68725718556749) (lf 68725718556749)) (lf 3482023)) (node (node (lf 34636831121431) (lf 95665967775790) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672815) (lf 7674521151578461880332) (lf 69823216672815) (lf 69823216672815)) (node (lf 909421) (lf 972886377472131142) (lf 909421) (lf 909421)) (lf 86868935032839))) (node (node (node (lf 335897) (lf 117656066375685) (lf 335897) (lf 335897)) (node (lf 1384489) (lf 8412679181188222074958) (lf 1384489) (lf 1384489)) (node (lf 1695947) (lf 936826794127523854) (lf 1695947) (lf 1695947)) (lf 2023655)) (node (node (lf 5436088337) (lf 963869282075574300) (lf 5436088337) (lf 5436088337)) (node (lf 105015105872015) (lf 1022413882368851988) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510599237781) (lf 738672808569372694) (lf 121510599237781) (lf 121510599237781)) (lf 3424567)) (node (node (lf 84628054252200188107210772) (lf 7822230222052832739358) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 1022431476971077688) (lf 12416622745) (lf 12416622745)) (node (lf 14564335777) (lf 1044923081460269088) (lf 14564335777) (lf 14564335777)) (lf 3473791)) (node (node (lf 86441664369572614550798350) (lf 837768495059386420) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466977) (lf 7969714092754625363980) (lf 466977) (lf 466977)) (lf 1941613) (lf 95661135872007))) (node (node (node (lf 7379454317793767374980) (lf 8926511216) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416589993) (lf 116556554960980) (lf 12416589993) (lf 12416589993)) (node (lf 52232104501263) (lf 6493974571253223391252) (lf 52232104501263) (lf 52232104501263)) (lf 1040507)) (node (node (lf 1812127763) (lf 102259682131996) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526737) (lf 1022435872735952918) (lf 97318524526737) (lf 97318524526737)) (node (lf 103367511432038389123694614) (lf 891795195900248086) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3440975)) (node (node (lf 10671579283) (lf 927828392979054622) (lf 10671579283) (lf 10671579283)) (node (lf 1024059) (lf 1022435876628267088) (lf 1024059) (lf 1024059)) (node (lf 130307766132901) (lf 990888681353740336) (lf 130307766132901) (lf 130307766132901)) (lf 102263507337244)) (node (node (lf 855771900802154638) (lf 102259682132022) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125908377182403) (lf 8117423153333391573004) (lf 125908377182403) (lf 125908377182403)) (lf 7584210991) (lf 1026919680013271092)))) (node (node (node (node (lf 1335435) (lf 102262903357445) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 102262903504954) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 7674521152677973508110) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2007219)) (node (node (lf 94567463469188) (lf 783720896249823260) (lf 94567463469188) (lf 94567463469188)) (node (lf 95119232770189) (lf 1022407284762116108) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 8117423157731438084116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162383)) (node (node (lf 954862087049461892) (lf 113257214492700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639445) (lf 1022435873407041568) (lf 3825639445) (lf 3825639445)) (node (lf 1777865) (lf 8117423161029972967450) (lf 1777865) (lf 1777865)) (lf 3457381)) (node (node (lf 51129505521677) (lf 94565516804140) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228309023) (lf 6789068428839538032652) (lf 4228309023) (lf 4228309023)) (node (lf 1908841) (lf 990896377935134782) (lf 1908841) (lf 1908841)) (lf 8926511132))) (node (node (node (lf 122887) (lf 113258154016773) (lf 122887) (lf 122887)) (node (lf 56628540203047) (lf 1035945568885194828) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 792711606051405838) (lf 14027399367) (lf 14027399367)) (lf 2007253)) (node (node (lf 7600842263877932630150) (lf 954858784151683100) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943850287122169894) (lf 1022408384407977998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728659) (lf 693636812295585814) (lf 1728659) (lf 1728659)) (lf 3211553)) (node (node (lf 963857191810515078) (lf 125352782102556) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638441930791) (lf 1022435873809694758) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810645) (lf 828750298675085344) (lf 1810645) (lf 1810645)) (lf 3449251)) (node (node (lf 52231030448159) (lf 927837188266770478) (lf 52231030448159) (lf 52231030448159)) (node (lf 105015844126878) (lf 5903651734897633214476) (lf 105015844126878) (lf 105015844126878)) (node (lf 109412288176133264657432618) (lf 990906273539784784) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 86870479323166))) (node (node (node (lf 1384583) (lf 125353251962980) (lf 1384583) (lf 1384583)) (node (lf 7046766631) (lf 963883578411368526) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140421) (lf 6789077440436839301140) (lf 51132727140421) (lf 51132727140421)) (lf 2023641)) (node (node (lf 11879456911) (lf 98964368424988) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 1022425976996937748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406084) (lf 792716004097916950) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277113)) (node (node (lf 14563877015) (lf 954849988058726430) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 1044959920871243838) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 792724800190939174) (lf 827491) (lf 827491)) (lf 86870478536732)) (node (node (lf 88521357615247) (lf 7896134304032744914996) (lf 88521357615247) (lf 88521357615247)) (node (lf 4765294659) (lf 7305649320498383061004) (lf 4765294659) (lf 4765294659)) (lf 7584194605) (lf 954858787440328750))) (node (node (node (lf 1812062219) (lf 8926511228) (lf 1812062219) (lf 1812062219)) (node (lf 3154485291) (lf 1026938371106963542) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644899552838074382) (lf 7969714097152671875092) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 14093884496544902529086)) (node (node (lf 14161191059) (lf 1026922976333217820) (lf 14161191059) (lf 14161191059)) (node (lf 97318457376912) (lf 1022405086678351898) (lf 97318457376912) (lf 97318457376912)) (node (lf 1108004270019068102) (lf 972859989193064470) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3244369)) (node (node (lf 12550627475) (lf 954849990877544478) (lf 12550627475) (lf 12550627475)) (node (lf 8389091357) (lf 124809066037336) (lf 8389091357) (lf 8389091357)) (node (lf 9003056068993060733092) (lf 7969876246530466807864) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 113254932381701)) (node (node (lf 2214846489) (lf 102262903357494) (lf 2214846489) (lf 2214846489)) (node (lf 8412670170696942895236) (lf 8117504218126684389388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523735119) (lf 102263507337270))))) (node (node (node (node (node (lf 155655) (lf 7516635143) (lf 155655) (lf 155655)) (node (lf 10805829785) (lf 113258019799094) (lf 10805829785) (lf 10805829785)) (node (lf 56630687948871) (lf 5534689832924518449166) (lf 56630687948871) (lf 56630687948871)) (lf 16040714415)) (node (node (lf 10403045515) (lf 86865042718748) (lf 10403045515) (lf 10403045515)) (node (lf 11611234443) (lf 125352782200932) (lf 11611234443) (lf 11611234443)) (node (lf 113813078204559) (lf 6789194534027151147028) (lf 113813078204559) (lf 113813078204559)) (lf 3416479)) (node (node (lf 14161240211) (lf 113254932774940) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1022431474957811738) (lf 3959873587) (lf 3959873587)) (node (lf 1108003719927611542) (lf 7674566195271317061658) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3539287)) (node (node (lf 2214830107) (lf 1026907584781385758) (lf 2214830107) (lf 2214830107)) (node (lf 1024045) (lf 5460875833932270125068) (lf 1024045) (lf 1024045)) (node (lf 108203214782563847118798886) (lf 972878680890736696) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 117656804573212))) (node (node (node (lf 7158066364012550996100) (lf 117656804573260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 954865384040333370) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 7010456380421731205134) (lf 1646665) (lf 1646665)) (lf 1859763)) (node (node (lf 81604190059559036492267526) (lf 954857684640038940) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 792728653582860428) (lf 1022424876948422668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791167120) (lf 936830092662407188) (lf 114912791167120) (lf 114912791167120)) (lf 3227925)) (node (node (lf 84022336846697872777953286) (lf 1035944469373550620) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 1022418281489170468) (lf 101716973740181) (lf 101716973740181)) (node (lf 14161633435) (lf 1044919782925385754) (lf 14161633435) (lf 14161633435)) (lf 3391851)) (node (node (lf 6241361933) (lf 1035922480751755308) (lf 6241361933) (lf 6241361933)) (node (lf 34638576148527) (lf 666609716973174796) (lf 34638576148527) (lf 34638576148527)) (node (lf 13282128667113555558440) (lf 8117504248913009967172) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 86870478913566))) (node (node (node (lf 1237127) (lf 116556554731525) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 8322416716) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 855762000834707470) (lf 15638012101) (lf 15638012101)) (lf 2023543)) (node (node (lf 2214731791) (lf 95665833492508) (lf 2214731791) (lf 2214731791)) (node (lf 97318524510351) (lf 1022431474152505358) (lf 97318524510351) (lf 97318524510351)) (node (lf 64327403610181) (lf 7231844335302459260950) (lf 64327403610181) (lf 64327403610181)) (lf 3162407)) (node (node (lf 5972893719) (lf 8456634396) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407757334) (lf 1022424879364341808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832836817) (lf 882793494203629600) (lf 14832836817) (lf 14832836817)) (lf 3416479)) (node (node (lf 52228882915343) (lf 1035923579323858990) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 8559982881516640485388) (lf 516153) (lf 516153)) (lf 1958115) (lf 94563100622855))) (node (node (node (lf 1646725) (lf 126452159528965) (lf 1646725) (lf 1646725)) (node (lf 11342766245) (lf 8412679184486756958292) (lf 11342766245) (lf 11342766245)) (node (lf 100344827885064449117683724) (lf 5903651739295679725588) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443449529)) (node (node (lf 11879587985) (lf 116553870131228) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 1022401787874983958) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 7969849206241004863510) (lf 1761367) (lf 1761367)) (lf 3342661)) (node (node (lf 14563942553) (lf 837756400431480862) (lf 14563942553) (lf 14563942553)) (node (lf 104466155454618) (lf 124807723860036) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859747) (lf 7305739412282139934768) (lf 1859747) (lf 1859747)) (lf 95666571690012)) (node (node (lf 87421577519247) (lf 954862085505450036) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161600707) (lf 7231952416195958210572) (lf 14161600707) (lf 14161600707)) (lf 8389500973) (lf 95665833492485)))) (node (node (node (node (lf 548899) (lf 8456159239) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 117655261069366) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 5682272792713718054926) (lf 118211393167559) (lf 118211393167559)) (lf 13577312605488510992432)) (node (node (lf 13624369291) (lf 954849988058529820) (lf 13624369291) (lf 13624369291)) (node (lf 12550758563) (lf 126452293927014) (lf 12550758563) (lf 12550758563)) (node (lf 8781587041621250719886) (lf 7969822183543728963604) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3227913)) (node (node (lf 83417800140907063963435012) (lf 7516815388) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 1022408385615937568) (lf 12148170915) (lf 12148170915)) (node (lf 1549287205720621080) (lf 8560009910810986151962) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3277145)) (node (node (lf 1946378253) (lf 86869741010974) (lf 1946378253) (lf 1946378253)) (node (lf 8388976669) (lf 7674485122781442850828) (lf 8388976669) (lf 8388976669)) (node (lf 128108608413863) (lf 882809986878046270) (lf 128108608413863) (lf 128108608413863)) (lf 7516422149))) (node (node (node (lf 303109) (lf 9060728908) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 102262903799866) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 6789122473134578204686) (lf 5436416069) (lf 5436416069)) (lf 8389566565)) (node (node (lf 113810124972175) (lf 94566321848348) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062944631225090188) (lf 1022438071088152588) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745107) (lf 1044916484390502420) (lf 1745107) (lf 1745107)) (lf 3211543)) (node (node (lf 118207768879251) (lf 1026938369496236060) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 1044959919126413348) (lf 134702591025301) (lf 134702591025301)) (node (lf 120960373571738) (lf 6789194540624220913696) (lf 120960373571738) (lf 120960373571738)) (lf 3408241)) (node (node (lf 34636831121435) (lf 810743594062610478) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705583) (lf 7010438364923710062604) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241481) (lf 8560280149878373056580) (lf 15638241481) (lf 15638241481)) (lf 963857190736281630))) (node (node (node (lf 204817) (lf 1035945571099918422) (lf 204817) (lf 204817)) (node (lf 1035920284480454790) (lf 954876378217087054) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 8117459183229922230286) (lf 1663051) (lf 1663051)) (lf 7986798679)) (node (node (lf 3288473613) (lf 98961147199516) (lf 3288473613) (lf 3288473613)) (node (lf 131404458762415) (lf 1022405086275698708) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762974726246480931749908) (lf 8117288050842128351254) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3309873)) (node (node (lf 3825475609) (lf 6641611579735509680158) (lf 3825475609) (lf 3825475609)) (node (lf 3825655833) (lf 1044959919931719728) (lf 3825655833) (lf 3825655833)) (node (lf 14832771233) (lf 936836689732173856) (lf 14832771233) (lf 14832771233)) (lf 3383707)) (node (node (lf 52231030431767) (lf 98964368441396) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228325409) (lf 7231844329804901122060) (lf 4228325409) (lf 4228325409)) (lf 1859755) (lf 94566321848325))) (node (node (node (lf 1384601) (lf 8322416645) (lf 1384601) (lf 1384601)) (node (lf 11879653541) (lf 963886876946251860) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784583) (lf 693635712783958036) (lf 52232238784583) (lf 52232238784583)) (lf 15638143161)) (node (node (lf 1204243) (lf 7516635164) (lf 1204243) (lf 1204243)) (node (lf 7583703081) (lf 1022424877619511318) (lf 7583703081) (lf 7583703081)) (node (lf 52232641372183) (lf 8117450180428713984022) (lf 52232641372183) (lf 52232641372183)) (lf 3342663)) (node (node (lf 32437673631771) (lf 86869740716062) (lf 32437673631771) (lf 32437673631771)) (node (lf 483381) (lf 1022438074980466758) (lf 483381) (lf 483381)) (node (lf 107598678076773038304280612) (lf 891809489551409200) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 8925921308)) (node (node (lf 720663361889681550) (lf 1035926877858742324) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 55530505150531) (lf 828739303558807564) (lf 55530505150531) (lf 55530505150531)) (lf 7584211047) (lf 98964972421172)))) (node (node (node (node (lf 1204359) (lf 954865384510095418) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 8322416694) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 7010438366023221690382) (lf 127007486173379) (lf 127007486173379)) (lf 2023669)) (node (node (lf 81000833945388945089052676) (lf 86868935032860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288702989) (lf 1022399588180606988) (lf 3288702989) (lf 3288702989)) (node (lf 1712209) (lf 7231979442191768993812) (lf 1712209) (lf 1712209)) (lf 3244301)) (node (node (lf 810731505810817156) (lf 963883575726948380) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 837768498751226002) (lf 1022424878290599968) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777879) (lf 7231979445490303877146) (lf 1777879) (lf 1777879)) (lf 3375461)) (node (node (lf 2214830101) (lf 810742498443296812) (lf 2214830101) (lf 2214830101)) (node (lf 4228341791) (lf 5903624713299868942348) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394278) (lf 936853182406590526) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 8321728517))) (node (node (node (lf 1351813) (lf 113257214492679) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 963886874261880908) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 7969714093854136991758) (lf 7047094345) (lf 7047094345)) (lf 7852564533)) (node (node (lf 113811198828687) (lf 837765192095219740) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637904994343) (lf 1022401787338113038) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 7674539171474529533974) (lf 14430134467) (lf 14430134467)) (lf 3162395)) (node (node (lf 7895918115861830975622) (lf 117656200593436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 1022424878693253158) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51132995575837) (lf 792721501656055840) (lf 51132995575837) (lf 51132995575837)) (lf 3391859)) (node (node (lf 52229017165847) (lf 837765196524503086) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823216672799) (lf 7969669056758351577100) (lf 69823216672799) (lf 69823216672799)) (node (lf 893027) (lf 990900775981645894) (lf 893027) (lf 893027)) (lf 86870479208478))) (node (node (node (lf 79791760605869320014184452) (lf 117656804884566) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 2751782949) (lf 8486466157483194499150) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 972855591146553358) (lf 13893197963) (lf 13893197963)) (lf 2023639)) (node (node (lf 5436219409) (lf 1026919677798285340) (lf 5436219409) (lf 5436219409)) (node (lf 131403384938639) (lf 1022418280415428628) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307415701) (lf 7305658333195195957270) (lf 119311307415701) (lf 119311307415701)) (lf 3473719)) (node (node (lf 10268893333) (lf 810734801861902366) (lf 10268893333) (lf 10268893333)) (node (lf 101716906541208) (lf 1022424880303865918) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777825) (lf 6789194542823244169252) (lf 1777825) (lf 1777825)) (lf 3506559)) (node (node (lf 86441664369572614550765582) (lf 837768495193604148) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 401441) (lf 8117288045344570212364) (lf 401441) (lf 401441)) (lf 7584194661) (lf 837765197128482862))) (node (node (node (lf 1138699) (lf 8456634375) (lf 1138699) (lf 1138699)) (node (lf 15637815465) (lf 116556689178708) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465414) (lf 6789122476433113088020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1007675)) (node (node (lf 10134659219) (lf 927843783054671900) (lf 10134659219) (lf 10134659219)) (node (lf 797232803100295312) (lf 1022438071759241238) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441649815) (lf 8117504223624242528278) (lf 119311441649815) (lf 119311441649815)) (lf 3457359)) (node (node (lf 102815008776331) (lf 927828393113272350) (lf 102815008776331) (lf 102815008776331)) (node (lf 3959857181) (lf 124808529166416) (lf 3959857181) (lf 3959857181)) (node (lf 134705543946405) (lf 7674701319752812838968) (lf 134705543946405) (lf 134705543946405)) (lf 102263641554972)) (node (node (lf 855771350710796430) (lf 927843783054671926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377215173) (lf 855760901323079692) (lf 125908377215173) (lf 125908377215173)) (lf 8523735143) (lf 98964972896308)))) (node (node (node (node (lf 1597579) (lf 102263507877946) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 102263037722682) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 7969669057857863204878) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023651)) (node (node (lf 94567664820356) (lf 810742494416699420) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318390243469) (lf 1022408384273760268) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540187664) (lf 855765299369590804) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3211535)) (node (node (lf 954862087250813060) (lf 113258019799068) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638464533) (lf 1022438072430329888) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777817) (lf 855768597904474138) (lf 1777817) (lf 1777817)) (lf 3359079)) (node (node (lf 6241394717) (lf 94566322110508) (lf 6241394717) (lf 6241394717)) (node (lf 8523341879) (lf 7010429357724455305228) (lf 8523341879) (lf 8523341879)) (node (lf 62129454243941) (lf 8560280146579838173246) (lf 62129454243941) (lf 62129454243941)) (lf 8455946247))) (node (node (node (lf 188423) (lf 113258758389838) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 117656066375756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 828740403070435342) (lf 14564270279) (lf 14564270279)) (lf 2007221)) (node (node (lf 7600842271574581174406) (lf 963865983540641820) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943850287122169870) (lf 1022413881966198798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 8559982887014198624278) (lf 1744981) (lf 1744981)) (lf 3244321)) (node (node (lf 1253401) (lf 126451354222620) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 1022438072832983078) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364418639) (lf 7674701306558673305632) (lf 69825364418639) (lf 69825364418639)) (lf 3187075)) (node (node (lf 17044242358287) (lf 927837189072076846) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819316910) (lf 6493947545257412608012) (lf 12819316910) (lf 12819316910)) (node (lf 1958125) (lf 990910671586295896) (lf 1958125) (lf 1958125)) (lf 810742499852582956))) (node (node (node (lf 1646727) (lf 125351842578439) (lf 1646727) (lf 1646727)) (node (lf 3825541157) (lf 1026933973194670158) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 7010438369321756573716) (lf 44535388872717) (lf 44535388872717)) (lf 2023609)) (node (node (lf 14026940559) (lf 98964502642716) (lf 14026940559) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 1022431474555158548) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117540287063797563540) (lf 8117396137233185439766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3391803)) (node (node (lf 10805780629) (lf 963857187447685150) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 1022425980218163268) (lf 105015911276699) (lf 105015911276699)) (node (lf 843875) (lf 828753597209968678) (lf 843875) (lf 843875)) (lf 94560953008133)) (node (node (lf 105014166282395) (lf 927840486801653812) (lf 105014166282395) (lf 105014166282395)) (node (lf 13356277955) (lf 7969732107153134878732) (lf 13356277955) (lf 13356277955)) (lf 8389501029) (lf 963865986829303854))) (node (node (node (lf 9597722763) (lf 9060728956) (lf 9597722763) (lf 9597722763)) (node (lf 3959808043) (lf 1035945570361720918) (lf 3959808043) (lf 3959808043)) (node (lf 114912858300615) (lf 8117288049742616723476) (lf 114912858300615) (lf 114912858300615)) (lf 14093884496544902398014)) (node (node (lf 10403111059) (lf 1035930175722176540) (lf 10403111059) (lf 10403111059)) (node (lf 97318323159184) (lf 1022408385213284378) (lf 97318323159184) (lf 97318323159184)) (node (lf 972895731106496662) (lf 990874387702579222) (lf 972895731106496662) (lf 972895731106496662)) (lf 3342673)) (node (node (lf 12550627467) (lf 8412679154799943008286) (lf 12550627467) (lf 12550627467)) (node (lf 434221) (lf 1044959922616074328) (lf 434221) (lf 434221)) (node (lf 9003074083391570215076) (lf 8117450199120411656248) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 113258757996572)) (node (node (lf 2214846481) (lf 102263037575222) (lf 2214846481) (lf 2214846481)) (node (lf 1026937276495052932) (lf 936825694615896076) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523735087) (lf 102258474139655))))) (node (node (node (node (node (lf 155659) (lf 9060614198) (lf 155659) (lf 155659)) (node (lf 10805829777) (lf 116556554731574) (lf 10805829777) (lf 10805829777)) (node (lf 98530627489893313900199942) (lf 5903624714399380570126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407076245678)) (node (node (lf 11476787339) (lf 837756396002066460) (lf 11476787339) (lf 11476787339)) (node (lf 11745452195) (lf 125352782299236) (lf 11745452195) (lf 11745452195)) (node (lf 131405532684431) (lf 7010555462912068419604) (lf 131405532684431) (lf 131405532684431)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 116553870311452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 1022435873004388378) (lf 3691405347) (lf 3691405347)) (node (lf 1777753) (lf 7969714100451206758426) (lf 1777753) (lf 1777753)) (lf 3178841)) (node (node (lf 15944730714125) (lf 1026907584915603486) (lf 15944730714125) (lf 15944730714125)) (node (lf 1024029) (lf 5534662810227242549260) (lf 1024029) (lf 1024029)) (node (lf 108203214755541699262988326) (lf 8560280143281303289912) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 125351036682245))) (node (node (node (lf 1089541) (lf 7516815367) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 963872583160873018) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 8117261024846317568014) (lf 5436416071) (lf 5436416071)) (lf 1728691)) (node (node (lf 81605370651179753903570950) (lf 963864884028997660) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1062946280693907620) (lf 1022425976460066828) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 972858889681436692) (lf 1728595) (lf 1728595)) (lf 3277077)) (node (node (lf 84023517438318590189256710) (lf 116555749425180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 1022424878559035428) (lf 99517816152213) (lf 99517816152213)) (node (lf 14765670602) (lf 6789140497428692369440) (lf 14765670602) (lf 14765670602)) (lf 3457387)) (node (node (lf 1302559) (lf 94566322405420) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 8559955859918876213260) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638257893) (lf 936856480941473860) (lf 15638257893) (lf 15638257893)) (lf 927828389891653637))) (node (node (node (lf 1368199) (lf 116557159039060) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 8456634444) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 7305793436785970806798) (lf 14564335817) (lf 14564335817)) (lf 8523800679)) (node (node (lf 3288473615) (lf 95665967710236) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155303) (lf 1022435872199081998) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972254741) (lf 7305631311597431685142) (lf 48933972254741) (lf 48933972254741)) (lf 3211559)) (node (node (lf 2214797333) (lf 8456732700) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730988573316399126) (lf 1022431476434206768) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810649) (lf 7674737335355692335136) (lf 1810649) (lf 1810649)) (lf 3441021)) (node (node (lf 52231030431771) (lf 95665834033198) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 6493974566855176880140) (lf 516145) (lf 516145)) (lf 1958091) (lf 1035922481221517356))) (node (node (node (lf 1253521) (lf 126452763689062) (lf 1253521) (lf 1253521)) (node (lf 11879653543) (lf 8486466160781729382484) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 6493947549655459119124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1908953)) (node (node (lf 14027071633) (lf 117653515976732) (lf 14027071633) (lf 14027071633)) (node (lf 3288719405) (lf 1022405086409916438) (lf 3288719405) (lf 3288719405)) (node (lf 52232775721031) (lf 8117423158830949711894) (lf 52232775721031) (lf 52232775721031)) (lf 3162439)) (node (node (lf 14564139161) (lf 837756400565698590) (lf 14564139161) (lf 14564139161)) (node (lf 104466155389082) (lf 1044959921273897028) (lf 104466155389082) (lf 104466155389082)) (node (lf 1876069) (lf 7674674293757002055728) (lf 1876069) (lf 1876069)) (lf 98959536390149)) (node (node (lf 105014032031895) (lf 963869283820683316) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161633475) (lf 7305739392490930634764) (lf 14161633475) (lf 14161633475)) (lf 15906676909) (lf 95666438127662)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060728886) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 117656066375734) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 5903633721598635327502) (lf 127007486189767) (lf 127007486189767)) (lf 13577312605488510795824)) (node (node (lf 7453250302387237781643) (lf 963857187447488540) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 8456732784) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416656526) (lf 8117396136133673811988) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3260681)) (node (node (lf 83418980732527781374738436) (lf 8322121756) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170899) (lf 1022413883174158368) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 747682206847385626) (lf 14564384981) (lf 14564384981)) (lf 3342681)) (node (node (lf 51129237069837) (lf 86869875327006) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 639588119208902668) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 7674737351848366751806) (lf 131407143297191) (lf 131407143297191)) (lf 8926396444))) (node (node (node (lf 565253) (lf 963883575726948357) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 102263038115898) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286981) (lf 7010483402019495477262) (lf 5973286981) (lf 5973286981)) (lf 8389566549)) (node (node (lf 113811198713999) (lf 94566456066076) (lf 113811198713999) (lf 113811198713999)) (node (lf 1062946280693858444) (lf 124803965763596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 5903651740395191353366) (lf 14295916739) (lf 14295916739)) (lf 3277079)) (node (node (lf 118208171548823) (lf 1035945568885194780) (lf 118208171548823) (lf 118208171548823)) (node (lf 828761849185206420) (lf 1022413883576811558) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14094516378) (lf 7010555469509138186272) (lf 14094516378) (lf 14094516378)) (lf 3441009)) (node (node (lf 52229017165851) (lf 837765192095285294) (lf 52229017165851) (lf 52229017165851)) (node (lf 69823216705567) (lf 7231799293808627335180) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638241449) (lf 8117504250012521594950) (lf 15638241449) (lf 15638241449)) (lf 1035914784774340638))) (node (node (node (lf 335889) (lf 117655261069319) (lf 335889) (lf 335889)) (node (lf 1035923583082487942) (lf 954876379022393422) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 891790797853736974) (lf 5302231115) (lf 5302231115)) (lf 7986798647)) (node (node (lf 5435957261) (lf 927840484519739420) (lf 5435957261) (lf 5435957261)) (node (lf 131403519221903) (lf 1022407285298987028) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311307530389) (lf 720658410059857942) (lf 119311307530389) (lf 119311307530389)) (lf 3424565)) (node (node (lf 5972959257) (lf 783713205037154334) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 1022421581366280248) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810593) (lf 972865486751203360) (lf 1810593) (lf 1810593)) (lf 3408255)) (node (node (lf 52231030431759) (lf 837768491838160948) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228259873) (lf 7305631306099873546252) (lf 4228259873) (lf 4228259873)) (lf 1663147) (lf 94566926483500))) (node (node (node (lf 1646745) (lf 8926494832) (lf 1646745) (lf 1646745)) (node (lf 12416524453) (lf 1026937271729553492) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 8559982885914686996500) (lf 44535523106831) (lf 44535523106831)) (lf 1108019664322756792)) (node (node (lf 1543675923) (lf 8321941532) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 1022425977131155478) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 882787996645490710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3457357)) (node (node (lf 10404098780955983101962) (lf 86869874933790) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 483373) (lf 124807858077766) (lf 483373) (lf 483373)) (node (lf 107598678076771388835266596) (lf 936845485825196080) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 9060139036)) (node (node (lf 855771900802187414) (lf 98964368916532) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55531042086981) (lf 7231979437793722482700) (lf 55531042086981) (lf 55531042086981)) (lf 8523751535) (lf 98964972601396)))) (node (node (node (node (lf 1597575) (lf 102263507779642) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 8456634422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 7231799294908138962958) (lf 127008023044291) (lf 127008023044291)) (lf 2007267)) (node (node (lf 774698310208405636) (lf 86869740339228) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3020201997) (lf 1022401787203895308) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434573) (lf 7674701299961603538964) (lf 62127843434573) (lf 62127843434573)) (lf 3260685)) (node (node (lf 954846693886673028) (lf 1026933971449659420) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1482805) (lf 1022425977802244128) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 7674701303260138422298) (lf 14564384969) (lf 14564384969)) (lf 3391845)) (node (node (lf 51129505521685) (lf 810742499248603180) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341883) (lf 6051198665889813790732) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 8117540274411494113342) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 8926494748))) (node (node (node (lf 1613957) (lf 113258758275150) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 116556554731596) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159881) (lf 8117288046444081840142) (lf 7047159881) (lf 7047159881)) (lf 7852433461)) (node (node (lf 6420178585566483398790) (lf 95662612267036) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 1022405085873045518) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 7969687076654419230742) (lf 14430134419) (lf 14430134419)) (lf 3490079)) (node (node (lf 963853893275631750) (lf 1035953265466703900) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1098977826827436180) (lf 1022425978204897318) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725718556701) (lf 7010591498306157215776) (lf 68725718556701) (lf 68725718556701)) (lf 3424627)) (node (node (lf 34636831121423) (lf 837765196658720814) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216607263) (lf 8117243009348296425484) (lf 69823216607263) (lf 69823216607263)) (node (lf 909411) (lf 8117540284307098763344) (lf 909411) (lf 909411)) (lf 86870479306782))) (node (node (node (lf 1187975) (lf 117656804900950) (lf 1187975) (lf 1187975)) (node (lf 3288670247) (lf 963883577471844430) (lf 3288670247) (lf 3288670247)) (node (lf 1663171) (lf 990869989656068110) (lf 1663171) (lf 1663171)) (lf 16577781975)) (node (node (lf 9731956877) (lf 1035926877187244060) (lf 9731956877) (lf 9731956877)) (node (lf 131404458745999) (lf 1022421578950361108) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704738771093) (lf 747680007824130070) (lf 134704738771093) (lf 134704738771093)) (lf 3522871)) (node (node (lf 10805780631) (lf 810734802667208734) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 1022431477373730878) (lf 1531963) (lf 1531963)) (node (lf 1712289) (lf 7231952429390097743908) (lf 1712289) (lf 1712289)) (lf 3539327)) (node (node (lf 86441664369572064459407374) (lf 98963563315252) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 3825606689) (lf 720652912501719052) (lf 3825606689) (lf 3825606689)) (lf 8389533805) (lf 837765192095219719))) (node (node (node (lf 1006739467) (lf 9060728944) (lf 1006739467) (lf 1006739467)) (node (lf 15637881001) (lf 116556689277012) (lf 15637881001) (lf 15637881001)) (node (lf 100949364581849158054887438) (lf 7010483405318030360596) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 14020088513050675347548)) (node (node (lf 10403094675) (lf 954865381221548060) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409704) (lf 124804636852246) (lf 97318457409704) (lf 97318457409704)) (node (lf 118211661586583) (lf 936831192174034966) (lf 118211661586583) (lf 118211661586583)) (lf 3178833)) (node (node (lf 10671579275) (lf 7896161313535881281566) (lf 10671579275) (lf 10671579275)) (node (lf 8389091381) (lf 1044959922079203408) (lf 8389091381) (lf 8389091381)) (node (lf 9003074085041039229124) (lf 855785090578890808) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 5100503045)) (node (node (lf 1318945) (lf 954865381221548086) (lf 1318945) (lf 1318945)) (node (lf 954873085387358340) (lf 882782499087351820) (lf 954873085387358340) (lf 954873085387358340)) (lf 7449927759) (lf 98964368424965)))) (node (node (node (node (lf 1335443) (lf 102263642095674) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 7896134307331279798330) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466154191170060422) (lf 8117243010447808053262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023635)) (node (node (lf 1171471) (lf 837764092583575580) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 1022413881831981068) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716465226405969936) (lf 8117450179329202356244) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3244303)) (node (node (lf 1237015) (lf 113258154016796) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 124805307940896) (lf 3557072917) (lf 3557072917)) (node (lf 14832787659) (lf 936833391197290522) (lf 14832787659) (lf 14832787659)) (lf 3424615)) (node (node (lf 1946329101) (lf 927836089560449068) (lf 1946329101) (lf 1946329101)) (node (lf 4228243487) (lf 7674512144379207122956) (lf 4228243487) (lf 4228243487)) (node (lf 57731273498697) (lf 1044939574134685758) (lf 57731273498697) (lf 57731273498697)) (lf 9060728860))) (node (node (node (lf 319495) (lf 963886877550231636) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 125352647884876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 7305766415188206534670) (lf 15638012103) (lf 15638012103)) (lf 16443547861)) (node (node (lf 7600842271574514024582) (lf 1026916379263352860) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943850287122137102) (lf 1022421578547707918) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 46734814781461) (lf 6493974572352735019030) (lf 46734814781461) (lf 46734814781461)) (lf 3178789)) (node (node (lf 1677910037) (lf 126452159528988) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 1044959919260631078) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641437727) (lf 7969849211738563002400) (lf 52232641437727) (lf 52232641437727)) (lf 3219847)) (node (node (lf 34636696870935) (lf 954858786836348974) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819316894) (lf 7010456379322219577356) (lf 12819316894) (lf 12819316894)) (node (lf 1941731) (lf 8560280160873489334360) (lf 1941731) (lf 1941731)) (lf 94566925910060))) (node (node (node (lf 1187973) (lf 125352647884805) (lf 1187973) (lf 1187973)) (node (lf 7046766629) (lf 1035941171509903438) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140365) (lf 7969669061156398088212) (lf 51132727140365) (lf 51132727140365)) (lf 2007273)) (node (node (lf 10805715085) (lf 102258474139676) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 1022435872601735188) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9003002018649834406036) (lf 828744801116946454) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3350935)) (node (node (lf 12416393365) (lf 86869740535838) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 1022431477776384068) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 855775194974240806) (lf 1876195) (lf 1876195)) (lf 94566925828124)) (node (node (lf 88521357582479) (lf 927840487606960180) (lf 88521357582479) (lf 88521357582479)) (node (lf 13624713411) (lf 747674510265991180) (lf 13624713411) (lf 13624713411)) (lf 7315693645) (lf 95666438012974))) (node (node (node (lf 10403029131) (lf 774706000279355420) (lf 10403029131) (lf 10403029131)) (node (lf 11745468587) (lf 117656066588758) (lf 11745468587) (lf 11745468587)) (node (lf 114912858300559) (lf 720657310548230164) (lf 114912858300559) (lf 114912858300559)) (lf 14093884496544365527102)) (node (node (lf 12013723795) (lf 102262098051100) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1022421579353014298) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 1044917583902130198) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3424597)) (node (node (lf 837756402512576650) (lf 963857189192777758) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 434205) (lf 124809334472796) (lf 434205) (lf 434205)) (node (lf 1892455) (lf 8560172056890246201400) (lf 1892455) (lf 1892455)) (lf 116553869918213)) (node (node (lf 2214830105) (lf 117653516156982) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276696404100) (lf 8117540246923703418892) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449731119) (lf 8926101558))))) (node (node (node (node (node (lf 286739) (lf 8321941509) (lf 286739) (lf 286739)) (node (lf 88521290481808) (lf 116556688949302) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 7010429358823966933006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129454063665)) (node (node (lf 13624270987) (lf 86866519113756) (lf 13624270987) (lf 13624270987)) (node (lf 12550791339) (lf 126452159610982) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416656582) (lf 792714904586289172) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3178761)) (node (node (lf 1220629) (lf 117653516156956) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 1044959918455324698) (lf 3691405331) (lf 3691405331)) (node (lf 12691760790363645214744) (lf 8117288053041151606810) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211609)) (node (node (lf 1946378261) (lf 1035914784036143134) (lf 1946378261) (lf 1946378261)) (node (lf 3557138461) (lf 5903597691702104670220) (lf 3557138461) (lf 3557138461)) (node (lf 108203214782563297027211302) (lf 7969876249829001691198) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 125353386082332))) (node (node (node (lf 106501) (lf 8322121733) (lf 106501) (lf 106501)) (node (lf 125905692598437) (lf 1026922977944174650) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 693632414249074702) (lf 5973286983) (lf 5973286983)) (lf 1108019663920054450)) (node (node (lf 81605370723237347941498886) (lf 1035922479140667420) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707655931444491223180) (lf 1022431474018287628) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 990873288190951444) (lf 5839167571) (lf 5839167571)) (lf 3326229)) (node (node (lf 84023517546404981246148614) (lf 116556554731548) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 1022431475628900388) (lf 101716973625493) (lf 101716973625493)) (node (lf 14765670554) (lf 7305649331493499338784) (lf 14765670554) (lf 14765670554)) (lf 3285391)) (node (node (lf 18144022454295) (lf 94566456623148) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216705591) (lf 5903633720499123699724) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257865) (lf 972885277960503364) (lf 15638257865) (lf 15638257865)) (lf 927828393717252126))) (node (node (node (lf 1630343) (lf 116557159055444) (lf 1630343) (lf 1630343)) (node (lf 783718705347707014) (lf 8456732748) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 7674728318260832927758) (lf 15638077641) (lf 15638077641)) (lf 8523800663)) (node (node (lf 5435957263) (lf 98959670804508) (lf 5435957263) (lf 5435957263)) (node (lf 97318524477583) (lf 1044959917650018318) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995510293) (lf 7674566193072293806102) (lf 51132995510293) (lf 51132995510293)) (lf 3309863)) (node (node (lf 3825410069) (lf 6862963501421172195358) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 1022435874480783408) (lf 1515577) (lf 1515577)) (node (lf 14832836769) (lf 891800693458386976) (lf 14832836769) (lf 14832836769)) (lf 3473789)) (node (node (lf 34636696838159) (lf 95665968250926) (lf 34636696838159) (lf 34636696838159)) (node (lf 516129) (lf 6789122472035066576908) (lf 516129) (lf 516129)) (lf 1958059) (lf 94566926385196))) (node (node (node (lf 1384593) (lf 126452763705446) (lf 1384593) (lf 1384593)) (node (lf 12416524455) (lf 963886876006727764) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 7674539170375017906196) (lf 1695823) (lf 1695823)) (lf 1908921)) (node (node (lf 14027202705) (lf 125351036895260) (lf 14027202705) (lf 14027202705)) (node (lf 7583703087) (lf 1022408384944848918) (lf 7583703087) (lf 7583703087)) (node (lf 52232775720983) (lf 855766398881218582) (lf 52232775720983) (lf 52232775720983)) (lf 3211591)) (node (node (lf 7969822190145161576596) (lf 954849988058906654) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816283967642) (lf 1022431477910601798) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731139018789) (lf 828759094768107568) (lf 57731139018789) (lf 57731139018789)) (lf 98959536390151)) (node (node (lf 105014032031887) (lf 963869284625989684) (lf 105014032031887) (lf 105014032031887)) (node (lf 8338874188302428700867) (lf 7674674273965792755724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906668716) (lf 95665967710215)))) (node (node (node (node (lf 1204357) (lf 102263507484730) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 125352647884854) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 6493929531958414721038) (lf 127008023060679) (lf 127008023060679)) (lf 679987)) (node (node (lf 42334217805837) (lf 1026907583170199580) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 1022395190134030348) (lf 1417261) (lf 1417261)) (node (lf 1071971074416623758) (lf 828743701605318676) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3293449)) (node (node (lf 117110136283283) (lf 8456339484) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 1022418281220735008) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 792718203121172506) (lf 14564384981) (lf 14564384981)) (lf 3318163)) (node (node (lf 6241361947) (lf 783720901484331052) (lf 6241361947) (lf 6241361947)) (node (lf 4228341815) (lf 5534689831825006821388) (lf 4228341815) (lf 4228341815)) (node (lf 135805189808295) (lf 891817186132803646) (lf 135805189808295) (lf 135805189808295)) (lf 7516422151))) (node (node (node (lf 1155205) (lf 963883579015348302) (lf 1155205) (lf 1155205)) (node (lf 8412526037914533249156) (lf 113257214492748) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 7231844330904412749838) (lf 7047028805) (lf 7047028805)) (lf 8389566517)) (node (node (lf 96217938911371) (lf 810743593928343580) (lf 96217938911371) (lf 96217938911371)) (node (lf 1433647) (lf 1044959917515800588) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 6493947550754970746902) (lf 14295916691) (lf 14295916691)) (lf 3326231)) (node (node (lf 118208171532435) (lf 117655261069340) (lf 118208171532435) (lf 118208171532435)) (node (lf 1098979476296319140) (lf 1022418281623388198) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 7305703374689027883040) (lf 1810525) (lf 1810525)) (lf 3457393)) (node (node (lf 18144022421519) (lf 95665028251694) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638307647519) (lf 7305586270103599759372) (lf 34638307647519) (lf 34638307647519)) (node (lf 1049465172316979368) (lf 8117540278809540624454) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 86870344990750))) (node (node (node (lf 598033) (lf 117656804786262) (lf 598033) (lf 598033)) (node (lf 1035923583015338118) (lf 954876379156611150) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 8117504219226196017166) (lf 13893198019) (lf 13893198019)) (lf 7986667575)) (node (node (lf 3288604689) (lf 954862082686615580) (lf 3288604689) (lf 3288604689)) (node (lf 96218744414351) (lf 1022408384810631188) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510599237829) (lf 8560009908611962896406) (lf 121510599237829) (lf 121510599237829)) (lf 3408183)) (node (node (lf 5973155865) (lf 810734797969588254) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 1022424879901212728) (lf 12416622761) (lf 12416622761)) (node (lf 1777873) (lf 990879885260718112) (lf 1777873) (lf 1777873)) (lf 3441023)) (node (node (lf 86441664369572614550798358) (lf 837768494254080052) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 466993) (lf 7674566187574735667212) (lf 466993) (lf 466993)) (lf 1071986468854513834) (lf 95666437537838))) (node (node (node (lf 1646761) (lf 9060712560) (lf 1646761) (lf 1646761)) (node (lf 15637749925) (lf 1035944470984310868) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784527) (lf 6051252713483388846100) (lf 52232238784527) (lf 52232238784527)) (lf 1024123)) (node (node (lf 1812111379) (lf 8456159260) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526761) (lf 1022431474689376278) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215052822) (lf 8117459187627968741398) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3408207)) (node (node (lf 102815008776339) (lf 927828392173748254) (lf 102815008776339) (lf 102815008776339)) (node (lf 483357) (lf 1044959921408114758) (lf 483357) (lf 483357)) (node (lf 130307766132933) (lf 8117540266714912718896) (lf 130307766132933) (lf 130307766132933)) (lf 102258473926661)) (node (node (lf 855771900802187406) (lf 98964503232564) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 97926090784102505085681668) (lf 7674701295563557027852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7584211023) (lf 954862085975212084)))) (node (node (node (node (lf 1204363) (lf 102262098051079) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 8456732726) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 7305586271203111387150) (lf 127008023109831) (lf 127008023109831)) (lf 2007251)) (node (node (lf 79174300680324) (lf 86869874556956) (lf 79174300680324) (lf 79174300680324)) (node (lf 97318390292621) (lf 1022405085738827788) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418129) (lf 7969849205141493235732) (lf 62127843418129) (lf 62127843418129)) (lf 3326221)) (node (node (lf 7822230218758660702340) (lf 1035941170838618140) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639461) (lf 1022431475360464928) (lf 3825639461) (lf 3825639461)) (node (lf 1777877) (lf 7969849208440028119066) (lf 1777877) (lf 1777877)) (lf 3424613)) (node (node (lf 2214830093) (lf 837764097012875308) (lf 2214830093) (lf 2214830093)) (node (lf 4228309039) (lf 6493920523659648335884) (lf 4228309039) (lf 4228309039)) (node (lf 9076870067985174806694) (lf 972881979425620030) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060712476))) (node (node (node (lf 1105927) (lf 113258019799045) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 116556688949324) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512069) (lf 720654012013346830) (lf 13490512069) (lf 13490512069)) (lf 2007269)) (node (node (lf 7600770206283894702214) (lf 927837185984806940) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637770711055) (lf 1022407284896333838) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728707) (lf 8117261029244364079126) (lf 1728707) (lf 1728707)) (lf 3522847)) (node (node (lf 963857191877664902) (lf 125352647884828) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1098979476296204436) (lf 1022431475763118118) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725718491165) (lf 7674674284960909033504) (lf 68725718491165) (lf 68725718491165)) (lf 3252619)) (node (node (lf 52229017165839) (lf 95665833738286) (lf 52229017165839) (lf 52229017165839)) (node (lf 105015911243935) (lf 675616916227932172) (lf 105015911243935) (lf 105015911243935)) (node (lf 614443) (lf 972891875030270032) (lf 614443) (lf 614443)) (lf 86870345105438))) (node (node (node (lf 1253511) (lf 1035953267547095140) (lf 1253511) (lf 1253511)) (node (lf 3825541159) (lf 963883578277150798) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 5903633724897170210836) (lf 1663115) (lf 1663115)) (lf 2023657)) (node (node (lf 10805715087) (lf 98963563118620) (lf 10805715087) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 1022424877485293588) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510330671253) (lf 8117360108436166410262) (lf 121510330671253) (lf 121510330671253)) (lf 3178809)) (node (node (lf 12416393367) (lf 837756396002263070) (lf 12416393367) (lf 12416393367)) (node (lf 4228341787) (lf 1022435875420307518) (lf 4228341787) (lf 4228341787)) (node (lf 120960776274080) (lf 855774095462613028) (lf 120960776274080) (lf 120960776274080)) (lf 8926396423)) (node (node (lf 88521357615255) (lf 98964368621620) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441185969377509408) (lf 8560009903114404757516) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 7584194637) (lf 95666437718062))) (node (node (node (lf 1812045835) (lf 8456732677) (lf 1812045835) (lf 1812045835)) (node (lf 1400875) (lf 8486529212276024311894) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 7674566191972782178324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 963872580610506780) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 1044959918186889238) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804116066455) (lf 8117540252421261557782) (lf 135804116066455) (lf 135804116066455)) (lf 3211601)) (node (node (lf 12550660251) (lf 954849990743326750) (lf 12550660251) (lf 12550660251)) (node (lf 8389091373) (lf 1022438076188426328) (lf 8389091373) (lf 8389091373)) (node (lf 9003074085041039229092) (lf 7674728341350577111096) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 8926101532)) (node (node (lf 2214846493) (lf 102262098051126) (lf 2214846493) (lf 2214846493)) (node (lf 1026930679425286276) (lf 891789698342109196) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7449927727) (lf 98964972994612)))) (node (node (node (node (lf 1597587) (lf 102263037575175) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 927843786141843514) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489772093574) (lf 675618015739559950) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2023603)) (node (node (lf 25840603766799) (lf 94563100622876) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577741) (lf 1022418279878557708) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448521) (lf 891794096388620308) (lf 14027448521) (lf 14027448521)) (lf 3178773)) (node (node (lf 47830836387863) (lf 963886874261880860) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568007182266614972436) (lf 1044959918857977888) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832787611) (lf 972862188216320026) (lf 14832787611) (lf 14832787611)) (lf 3457383)) (node (node (lf 51129237020685) (lf 963864886579478572) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341871) (lf 7969660049559096819724) (lf 8523341871) (lf 8523341871)) (node (lf 57731273498665) (lf 7674737355146901635140) (lf 57731273498665) (lf 57731273498665)) (lf 783713205641134110))) (node (node (node (lf 581639) (lf 116557158940756) (lf 581639) (lf 581639)) (node (lf 88859811120685952419553286) (lf 125352782102604) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 7674701296663068655630) (lf 14027399365) (lf 14027399365)) (lf 16443547829)) (node (node (lf 1187857) (lf 1035923578652311580) (lf 1187857) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 1022424877082640398) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133264076869) (lf 6789122477532624715798) (lf 51133264076869) (lf 51133264076869)) (lf 3195173)) (node (node (lf 2214797335) (lf 126452293746716) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407855654) (lf 1022418282294476848) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364418591) (lf 8117423164328507850784) (lf 69825364418591) (lf 69825364418591)) (lf 3375485)) (node (node (lf 52228882915351) (lf 954858786970566702) (lf 52228882915351) (lf 52228882915351)) (node (lf 105015844126878) (lf 7674539165976971395084) (lf 105015844126878) (lf 105015844126878)) (lf 1941707) (lf 837764097616855084))) (node (node (node (lf 1253509) (lf 125353252061284) (lf 1253509) (lf 1253509)) (node (lf 3825606697) (lf 113258020077646) (lf 3825606697) (lf 3825606697)) (node (lf 51132458639373) (lf 8117243013746342936596) (lf 51132458639373) (lf 51132458639373)) (lf 2007257)) (node (node (lf 11879456909) (lf 5100716060) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 124804502634516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9002984002601856041108) (lf 7231979443291280621590) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522881)) (node (node (lf 14563877013) (lf 86869874753566) (lf 14563877013) (lf 14563877013)) (node (lf 102816351084699) (lf 1022435875822960708) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892579) (lf 891803991993270310) (lf 1892579) (lf 1892579)) (lf 94567060045852)) (node (node (lf 105014166282391) (lf 8412670159695316156468) (lf 105014166282391) (lf 105014166282391)) (node (lf 14161584323) (lf 792710506539778060) (lf 14161584323) (lf 14161584323)) (lf 7315693613) (lf 95665028186119))) (node (node (node (lf 11476770955) (lf 783713199668314140) (lf 11476770955) (lf 11476770955)) (node (lf 11611234467) (lf 117656200904790) (lf 11611234467) (lf 11611234467)) (node (lf 131405666967751) (lf 8560009907512451268628) (lf 131405666967751) (lf 131405666967751)) (lf 115457101795695841518534718)) (node (node (lf 14161207443) (lf 102262903357468) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1022424877887946778) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 6493974574551758274586) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424599)) (node (node (lf 18143888236565) (lf 963857189998084126) (lf 18143888236565) (lf 18143888236565)) (node (lf 1024053) (lf 1044959922884509788) (lf 1024053) (lf 1024053)) (node (lf 57731273252903) (lf 8117504242315940200504) (lf 57731273252903) (lf 57731273252903)) (lf 116557158711324)) (node (node (lf 2214830097) (lf 8322121782) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 972854491634925580) (lf 1630279) (lf 1630279)) (lf 16040911055) (lf 113254932594693))))))
set_option maxRecDepth 524288 in
private def p23159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19cc1ac46758cde19d233fc6710cfd15ae2ac856a8adb15642b64de3808e378a75fc0411d7d38660218e189ceb010473a44e1808e138272bc55d1cad386e0238e1a9c5f180c71744ad808612b2721c5f91c85383e1318e0e9c0700c47014e0184d23802702c0311c09091e022824684930114124424b808a092a127c045049d1076023841c8843011c210441b808e106a20cc0470831107e023841e9b83011c6e0424d808a0932116c033045937360228dcc813300bc04c4097805e025a10ac56304290f9e2b083e6823300c408c411580620452089c031022502e602080b8817b010405e45978abe165a099c043026504d602181348273010c09c4137808604da05dc041017502d602080b4816f010405b409b805e026a08bc031022d04c60218130823700c408d45778aba15da2bcc55d0af116562af85948b27157c2c945918abe1642115c033045508be019822e846300cc11843f7806a0fda1fac03507e90fee01a83fa87f300d41fc43fd806a0ff22bdc55d0af511f6020847c9cab011472a4e0b806a382a762c0870b9d3b0e76182e705d2263a761c9c505ca2692760c41d0ac20f8c31344b3896612d40114e99829200b474c447d81b611f475fc087016d3af675e853b0a8225fa75ec9711d7714fc52b46f98c721be2229c4530162023228dc5190a353ae631c84ab0c4d3ade75b819503322e8a75bcca70322300275acca3181211b464f4eb39886364c2368d8e8b07156c2fb864d0472160a758c80f0a62204a756c031006a3ab2757c39b072a1fe23dec39b0f793ab628b84da9d57061457c4ea7806200cc7534ea999fe31c40c28bc49d4f18ec36f46f38e621bca74cc4c51d313a960ec8dfe9d470c4c3134ea185fe0d2419f4e9f84a62cf274bce9700a51c7616182c906d11bc638e87390de13a7628784f88e331cc438c46f98a2e137a2c0c5f30b011a2e39b868b00a5126e24d86f900a53a160298e8504313a6e38b87390e890b1616282489d0f1c14354c73b0d51146e28d80708e67058474346118e861ccc3084e999d32043439ec7070d431cf43504e99885a142a74bce890d113a5607681249c33056409846919c321a42180c3010606272a749c3411d231d3c368c7390da126561be838113293a3e31987358e721cd43084e8d8d3a1c2639b87088d331cec34c4e8b872a0e6c4fc46f78dee3a2639e86909d0f038c0384e858d7e1a22741c50b0d1b014c346870a8df31a2c39b86f89d030c541a94e7f81b601c20b2c16500e1138625883e30831136e26d861709c10d1632783448dff1ce437f471f8e621c7a73ec2e5057539ee17182d89cf339142e74e318bb238c2714c55b1c5139de32285f30ced39d606c80b6868b04841a24e7388061602729c59b0c1534fe64c81931a7d372622180709b8b37141b38dc9061e394a359c73b0d6539c634680529b8b1734145828d1b89398e2868e628e4b17b433b45b98e4a16e2737c66f0c8e19ea726c625061e0c44726852c9cdb0da4735c625061e0c44728ce510a5939a625b80228e8312ac29246838d061d02733c4950c193996059848c9cbb397437f4e63895213f26f0c17b08ae3784730467d8ce219f2730c28d02f60d9a72fc5f90cf914060908ce6895f192433d44ad81f604e217bc4ad095e008a17ac2f700ce0bd227dc5010c3a13ea33cc5fb0ce219241d886789cbb1ce43a7444f88a6113c0114e5b8ce219d43a48e598ce219142f986788b0f156c2c34e5784d2098c2bb4e558abe158c1244e538622394622b8e4c9c9f022c0bc8e4d88aa008a725c2c505f13926174860a9c8f166c2c14e2b9c561d3a722c5610ac6008a721c6470a7619da720c7470ddb1cc437644658bb21254226808f08c938fe0b78173004538f63058e3b8e821d0c3954e399b961ca271bc493091938d62f68e338ce219e2718c2e90c1938be0598287076e0b72716c55d0bca3822710c1771b9d1d2671087489c571ce438e4e298806161a713c0df05f119de33886769c4b14bc2924e2384f60b9c15c4e218e961cfa15ec6710cfe387c15e46c98e621b2270fc6c90e621d4270ec0530db21a36393868c9c370f6c20d43378066098c105822e865b0cb430c83369c331cf435c40f98962149a07bc0f901ee189a70bc30906c1385601886390c76046a23fc43908fe128a709c61f0c4a13e2708c03102ba01c2700c58b087a38022c6c55f0b1a173a707c20b0459383631d83309c1715742b083f69c130a042e74e01808a3802703c04504ce01c2702c0f50225380e07a815d022538061258021083937fe0b082069bfb011c21e80709bf70d4c6fcc63b066937de07a8327022537d606e8206812b00bc04a46bf8e7a1afa6f9c263008a082c12546e58e761b926f8c28105560a941b3807d01be025a6f7c6710c920ecc33f4ded888e01c26f5c4ab0a72375a6f4c6030921379e0b88175004537962588dd10a5a378e22a841a9bc318942964ddf85160a346e1cdc30a59377620880228dbf0c2419a45758aba15d2342c6850dbd376e09081ce9bb312c46ebc4510a493756228852c9ba71d3436dc7430db51bd634c873b0de937462288dcf896214b2391c6710bf609e433c85b90e9a1d0c3914dcd861e092a6e5c74b0e913726295862506cd371e25885249b8b14ac6e1c4b70972008a6e0c3e1084136fe032806b05f5) (ReplayFast.packedGroup 6 0x3eae46185ed07e6175430b8fe11fbe19d439f8dcb1c660e3430c8fe511763f8c7d54fe59c8614fc45b8fdd10fd3f8e71081770b9a0da27f0c8c30baa17b41f98fb30cee3f563a686831faa19d27efc8c30a6222d27eac37f1faa22ba7eec1771ba93f6e31d8309065d3f661cd8e329faf166c2f58e489fab0c243b187610a5e37140bb838311320a041e083609c9317647244fcf9dd60fd41ed84f887e70fcc45e862b11853f0622183f687e722d4461855d0c5218b445c85170a7212ac6f584d9116e0fcc22688c10bde12547e788c51f8222fc3288fd38b4a19b27e0c8b70afa386c7e88fc111753f462018e430a761d4437984729f9f18a431688b90a2e137431788af0646196c3134fcd8956149a7e5c59905c6182a7e4c39b11610bde3128f9705ee0d9a7e3c45507ed3f161d98dda9f87187c1974fc18ca613e27dfc4ab1f7b05dc2934fbb86121b7c197815d02293ee611485e505491bf637e872a9f6f372c7194fb58b3615a27d9c64911613ec630e866c9f5f05dc1e04fad9c7219da7d5c87f076622c27d4c3091f4f12c43134f178bca3c5a7d2c62d0ce904ae00e8017025612ca3f3c0f70fcd3e8e09a80ff81fe03f43134fa180f6035404b4f9f803a07747814f9d81ae07641034f9b82461a02791cf230b5d3e6618583529f2f0c3c14583668fcf056c08a47d58afe08f2091c6a90d12048c11d81a5055e02d23e8c0c9004e00ec07686870d421b0e0c8810c8d6318fc2bd46af8d861aba247c065012d1226244848e85db00fc01d8cf080a7014c35882ec8dbb1f9c3ea83a70fa10fbe1f786dd0d2d3ce60358f389f2b184c30e84dc9f2712c427c4f9181f638627c7cf51022a18ec07b4e3d8baa38f27c6c4290d153e2e03782f89f13052407684e9024d3e1e08086269f0b03b40864f45821a3d1438a4f83841a08ba131c263048d3e06085800501213dfe31b85769efb03d408a4f7b81de06140864f7980fa025a7bbc65509f93dd6744869a814f01d40534f7389a204527b8c07b01aa02da7b7c0e1012d3db6135822e9c7b38f433a4f6b84da08b26e4c0351b91126e21880d109353da61dd80b3077916c62d88e329ecf01e40524f6588622dd27b1cb69167215fc5bd4f61898204327afc4b109f912ce25984fc9ebb191472c8e2b0b013d6e10482189eb30a6c1164f5785923d5606c82f29df30d9c77c83629ea70ecc7684f5182be046a7a7c62d0e913d3623684f09e970c441b34f4982aa04da7a3c0d701753d1635086aa9e8717fc2e74f4181aa026a79fc5fb0cfd3cd61cc8f349e7b17747954f3b8d2a1a9279cc06505f1132e08484ca9e6b04843278f349e6f03ec0994f3586920bfc1a046418c82189a799c5ff0caa105c2c84f31876612ba797c3b50cf53cb61da85fb0cf926662f089989e570fb42b647498cea1d2433d4f298caa189a777c5ff1ddd3c9e31f85749caf18dc72b4f2580f6008a791c6510b2d270e2fd89c29e4317e46f74f1f82423c7620184f09e37054c0984f1986120d9a78bc2290aed0ae611c82b89333178c4cc472f8bfa1cba78ac28d06c93c4e0d381ab19c53c46345869c939f0c0c1a249938b9a0aa21c5c159026d0dce1c589ed06e628aa1c5c38906f2273a1c3c38b07120e1c4d2438b93da0e2c4c94e7982f605e41ae8e789e1f01a41fb4f0d8c721372785c4a909b93c262748db29e0f0c241984eed8a823bb2782ccf9035e314a781c15502613c061148eff8bca15ea77ec28106c13bee18486269df30a1c1e04ef78e9a1a0c33a4ef58bb618ac33a4ef38502385a17bc28d05ed3bc611082a49da33b445094e578ca2395a777c417090d3bb61d08e5e9dd70f7c1fa44ed9cba13b2771c59907fe164272bc5a50b2216542dd86011cae3b8c1234ee989561362773c6010b213b96106822a9dc7082c2bb4ee187b6106276fc4a909b114460ae8352881701b46e8840b0a221ce427d4edd8c221d3276dc28705c13b6604180b49daf03ec76ac15702613b4e13a85ae9da30e144754ecf84e20d4a766c0530d1e08ea765c15d02253b2614383609d8f020c05e4e9581ee044a399c5dd0e6539ce1d08e5a9bef020c73a4de5810602da3a5c0fb02f91d0e2f086748e7709cc2d7473981f604c239bc4fb09f212d4098473387da15a21acc27b06b11cc606c80ba8e5f09e42dc44898b8a1222393c3db08390af62fd82bc8e37192c7394717808e379238ac03b1d2916062ad8580858b0114162471184e21cca387c15706a512be33884ae8e1b05746fb45858ab616122b4c5590ad1042e014810a843700ac10d4219805608621f7c02d07dd024601380908127009c04941278076049a092c03b024904a601d8128824700ec09140a38072028a053c039014d029601c80a4847b00f411e423b807a08ea11fc03d047d0436014810c880f00fc2034405807e1012204c03f081119ee338867a8dfb1d0c38a46e98e961c6a360c7270d811a5639386948dc31c9c37446a38e6e1a8a0a8c6e102a11b5637086d48d6f1b8435b46b58e221ad22dcc7310b711bee398872e8d9b1ce436646eb8e721bf2371c7390e2d1b7636e86e28d971b7438646c78dba1bea361c6dd0dd51ac638786ca8d1f1c3c36346898e761b0a0a8c6b102a1014e34780528d0f1a2402946818d0e014a006c6810019391e2f5855b1c8d397e3388e5e86b3)) (q (ReplayFast.packedGroup 6 0x118285fc43908350b7e0ad820685af0b7c2e382d69f8b17c415d46b79f8a1adc3aa8deea16b14fc85a50bd82aa04cc25c8524a1771d1c38c856ca17315842ae83f8a16742cc0e84fb58ba63ed285bc0d71bc942d67988fc521671ad43a950b18036007c25b817d0a55025603e8094a15f2fcc0cf8c9a8d67314c6db846d1b6105b60b686b30d3d3e1609e8f849f0f1064841841c8207040c7c3409380ea030404942998532173a856c06b00ce081a855c02d085639c203cc07920fd42a6738870b0a11429e3288590a14b069410342ad88860fd2151c2a30b820ab2851c6af080d3fae7f58200a1430614849509f887a107284ec22b1fe608ba84dc0dd012d426606e8094a12f0f6c21b83f4a12b033422d8092a12701dc04950918b7e124279bc1d71e6d029606080a4a11f03fc099508d88761062845c0fb02691ee607981e902651ede3dc87b700e13dce07a8f729f1b00fc7c6400f801e004c0385089841a0c4a70ace1502290ca607b811486430ca419086269f033a247c04e159c2a03da843c6530ca21072842c321045d420e2ff859280ff01fc04085cea10311bc0db80a4a0ff11b4052505d8052417283ec029029210c482e507b91f2234c1ba8936a0f3079c76c4483805e037403842cd890612142e742c385860b342e7507789d2049283ac0ef0636042a839c43d0b16378a7f7c021045d04360778189029213047f7810c9ee7057c7b950718492006405a506f8952143c31c84de9e8b04f407681bf03123d126f6c0e71bd941b603c80a29723064c0c18b9097c30f441e38be0a0d70a9415580df012d41a6138870ea0cf046408a832702be19b2800c0831c892c8e56f9000959b2b34591831d15a541960618ac2a0c706941de504b8c0e2c5a268c4d120a53a7e565814916312cae8258b6508562dd2590cb211d3e2caa830c31d1eb5417e0a6814515b9417673886a50219416e0cb8a9ea0b3032482bc07701212cfe1e883d3167d3db62ae85631ed9415622083f6a0a7054c0798114959b0c6418b8acca0a32c3c1e78b0ca09f036c7fc4b2184ba0964590504d805a00ac592504b886610bc5ae4e8584123a12824c19303062b22823c0c901a22a9a7c0c6a11f01411626b83faa08700a40168ad6a06b036416482f8a027064c8094adf8022015404b4ad18b8617242438ad115bd405e30d862109f2170c2e4848715962c5c58a8b19202e40d458e5041864e402a81fc03d00722ae281ec07b0171404e0cb8a909697181c8094b3da07a2d2c12a8b3ca07b098412c8b2c95a3157c5708adb15a22b3c3038ad908d615fc52e503b962605fc57f503982fe40de0778e98a06b11ac2728a48a067077c103503195aa13145a9502f82b6046a816c14309ce40ae0928e870a0d40a607a81188d2306043484ff182a63fc2348c0c900ee069c04886910401409e2128686a01715742b1900aa04b2d445a7845b153d408e00b8096a043159c589501f827e049280ec03f00762bb280dc61b0c4213f280cc55d0ac609bc11750179626131458c501580fa123a267c55d0ac2133c1fc5013856a014a808c09700fa14b2807c43f07ed403619d8ae4a00700c48014a6f8aba157c49289230b362482536c55d0abe29b4539859b14dd05c60ba8170a01709b4117417182e23912804cb6d16f213a457a500782d240162e486210a59400e07a900180fa39127ffc55d0abe3ff6036806b0b5d3fee2e486210a493fe603d80969e2f18fc78b468d8d1a141a7fbc6e10e153fd610883129fe717942ba4ff181e6044a7f7c6a70d96141a7f6c3db07f113de228848c89eb13d427b86269fd71ae4350810a9fd3099c1254fe781e6054c09a4fe581be02527f0c30f05160d827efc15b02253f560988e2102693ef60af8e049f67196c33086269f57035c76c41f3808601040f94ddf82ee39ac6ef4e698b9a0a2c73485249c9b22fc1b34ddf82ee0da445fc5cd1bbd0fce1f988c09177192471948b98abe1954320c4a90c811c6e2ad871a87e70fcc46248b58242333244cc157026d1d8e2e683668ec3019409843f38bda230c2ea8fab116a37ac22888b90ec61d8431283f28ec7190c3228647117e22ec20b85131f250fce72683f311751d866f588b908a2230c3b087631cc20fcc45d8e4d096e12e4011837f070622bc44c8ecb84423eea1f9cdeb1172114446183f31c423f7c43f86750e7e372c45883b31c65393646183f31fbe14b433a81770e7e21fc6e5853f0ced22de20b865509f122d646185d5116e22d446183f3096222ec7ea8e42917b179415448b5918617547d588b71c9a17b41f98fb3117e39dc3a8874d0de61bec34186750a5e3f7c45c851709ba3ef445a85990b3622f4336855d0c4e03dc1848eca916b194c45d88b50806125422684729f7b3ef43044fb38ca23eca7dec49511693ece1f988c30baa22dc2f68fab1c9a3ecc45d8e430e9a1a0c33a8fdf117214bc3a886fb0abe189c184830f0622145c26e84d9022601b4035815b1dc2091c2ab8595092616643044fb38abe230c1f986550c4e22c418483110c9219dc3a686830cea14bc7ef88b90a1a13f426e81530225393646183f30ec21d8c29d8541117621fc2588e2102ee3ef445a85cd0b92115c72688b90a620da4313838d0caa396c45f4fab9f663f8430b8fab11723ef46f588b69f7b150443f85391f79) (q (ReplayFast.packedGroup 6 0x3b8c239516b82122e6a87fc0ff02711c0687f87009fc714d43a2c5ed1cd119be0bb8e6b1fc516c633786110e6a1d343a285b0a2d301f484d51678b8e0aa22d8c5b10ce943c687790f10a49161e2f985868b73174c2dc444987f611228b2c0d7016d458e13e9126a2c314c43a14081813243e4040852aa21305dc07c42ada2120ab2172c06907e90ae613c82e50571452e25884fd03ca452c6e7515fa1be13da8aec03300620cd287ac15321e9456e1cf9156a2b305dc87d51578bf638ca7dbcfb70e7d3e2e0348f8aa2ab10fc1fe4bb9833a2ee2886c2e72219454e17385f10c19442601a80330af50ab688482aca2a3115c04c4feb82fe3faa8a7c37f070a236a8a6c07f0131452e72889a38b92189a36fc6df134645261c2894293471b7c1b889a29ca30c2c7285147a18a189a8a2c4930aad36763038d9c9ebf144c3298f5ea2870d1c3364f4d8242193c7a681d49f63185c7d849a393461b7c1c28900a27b0fb423049a393461b7c1c2890e934744f44d186dea27f180c246513d8dbe18b42ea913d0cea1d1c38c862d09760dfc1c2913f11b605e431d8fbb042e08a47958938a06340c45ab5141885a42a24d1c383070a22b24d0c9a10b36268a89fc37f07060e1446d88ad1e32240230cc6190c3e19b289ec6df227714c429a890ea27306ec62a4e1d9c3a0d3289bc045008e165a89ac60d08d216e2124c06f049127ce31f8efa8def1bdc24c49f193e212544f9513381de042a7f5c0ef028a3faa47dc38511f5408e03290228d1f03dc08c400d8d1e0032898c4510a513a8e00f80211d451b7e36f8a2d06de2512897c49508c144b6081817ca257114473251298c62175c37e873281d302a40744cbf8bde32fa893c60308a2173a892c1db040d2f9e301848697c72f9c22c8be2997f12543044c8d88820fd2645ccbf191632321eec27d0aba179478083dd1afd448e142824504291ac6019802f05450ab635882ad0aed44861b7836d1155447e00d801f02f9438e1ef82ac9aff3c041568f16947b175c2e98a3c97d335fc22d8be89af3444c1108e4f1cf132f66998cff037e32f2661c27105e530be61781c9198530ce66481c9186532fe64684c1098e35e261acc35199607246a74c2b982230aa645cc89097e322a615cd39197e07246154c11a1c633740db8c10980b315c63e81c9180944765ea8b8703922e9a88dc15d1ef9445e1be89549e330a0478c4e678bde399a614cd33197a0724614511187022522883c8bf22351d8e29385290c4a1d8a64bc4c7192d1b7e88391170a9a12ec88e91190c761b7c82980f51efa3eec0368229150a18ec4a2887b10f212ec52383fd02ee05ec28f83ed131a39140fb8efb142e330c3299110a23b21ec43c8281223739ac1b35117a22e441c25d91190c76446c07a8fbb044221ec43c817b21de008a88dd1190dbf18ec184887b10f21b7c19882210cb605ec0bc8e45004612dc1905119928a0df44f7511790f621e46e2511580fe025a6b0c193032e2e6269acd6107a634d2889d06b00fa0aaa648c4c719211bf637e860aa223048453f43dd87ba173a887c0df013544362f8860aa21719442c95109844a008a883c9a907022512882c3dd07e9271e31b85a51cae425c2bc49a780d201b41034991938e26444d34e7b808e105401140e1846639ea04ac0e10129440e2cd8a8aa203038c1034d8184e60bea4e3c2e905ca271a646cd81191a13146bd4e7581ce0bea4c8c2e71321386616c8e7505c1384e7098e190a0539b645f8e6ca1ff1c7c2c34e6f874214fc7374e658c06399287ec39b117543ee14383b706d143e603e80989f871b243694ef18c263f0a511c27f1de127d64fa8395071e281a4faca23073627d270bc2871c2d43de05584889c9b05dc72650f581e604ca2b5c5db0c5615aa728c625061a3942879c5270a5212e4878c457004543be25b84550a4943b61438309048a088410a50eb86fa0dec45150e9887a1062729c2e71ca542ce2fd8541014242cc33f4ef7803209fc8354e698baa3bda146c28d1cd1126e0a6849a9d83011c76050d3884e434a35bc53f0d6d04ae02f812a8fa304fc3e84f1b81e63c6a7e8c5f91fa122ee2f688baa0eb051c83a4079818e01e283fc0c720fd42060639080a0ef050c83b50b188aa42c2830c25320c11a4609f8690964700bc59146c3828a1b0a3eac2590fa9438606f90e0a10b09b484247b982a61ee27adc2531eb541660c090588e3717d438d40a78182029a7acc26b1eb126662ea89989e4315047904715827a1c522c0c6450b010b1613282c48e1b00c438648b387e622ca873c15b1ef93fb621b8feca07b035481e44cf8882133a780c63f1e013b8621b8ee09c3710dc70d4e0f8066383a872c60301660b82871c1af036630ea77bcef71175431618690c482cb09c40b250e184d60a6c17d432b82ba046c1958328a1bf038404d50dd8c063b627fbc4e521ba3fdc28350dd89ca11ac2024f278076050c345422b84563c9c11650db84b2159c104821aa1b301bc034860305f13b1621c90a685130a241698ec4a1af16fc24650d58a2613ea7b0c0ef029206247b050d389ca1422868c0df0129433e06c8ed88deb1bd424c50cd8b8e173424850cb81c23de2864c1a920d9431e2dd85c7054937b61398deca18b0c2c01142638416098a861cdc3218305e40114461889a) (ReplayFast.packedGroup 6 0xe1e8fc85b1070e2a3453e886d10de14fc3d7898a870f2a34258838720b214e46f5850d02ee102c31d87e0881746b42e485cd0b7e143429c9059096211ea1c3c629106206942a0886d14be11446e8840b106a0d741c3883f07fa17948898573100120fe6e8817b08a2250443784b122de430c41f837d13d9088e2f282231ded20fe31d82211f750e1e31488310a82297c22881a5070e18ec4004387870e250241ac831034a102c6ec8dd108a229c44a084b1107e10441f383fd106a3bcc716902913da180c08481f718ea152c7d58488906b290c4a084b1134a43e40478834907f05ec521894109620fd442089a521f220fc04785e7106b20d432989f2906b29c441a8940908329c452189411de640a44f6810903ee324c63a854b2136325422d8b9a907f05ec0bc8a711486250443789a521f2023c5f683ed15020ab441ad02922d627b2418c98b10da21bc3d7c177220d18a61c68f5310da262c437866e8b6347e42d89149108218a43d747dd8086011c28146298a823b441d986290fba2006258852d02f605e43298f5f0a26010c7ea8f9300be055c1ff8e450cda189c2cc830f10023d7473d8a5c8fbb18a476883b30a82114441a88310fba292c48c8a2f0c5a45ec2f0838913b60c247948e5b14b918a676886130c7618a429c91ad0a1a398c31e91cf1e36136a314c63b0c520ecc2a0883f071227844ea919313b617847778e5b13d520fe2a08919124a242c777917b0bc2396c49d47af908247e42d888930f5e18ec41f47af8ca61ebc3d984b1117239ac4d148b98f6605e43d7817b1c8a224c2588efb107d21d61cd8e5890030c3c6ee8800908316c442090b290e317fc20e4841a29214fc8fb483f8712254a402c8050a7e14ec4b7480592fa150452a48018c3e384a3eec4b10a7214343ee87e189ba136418488b91e3647d23eec4ab20b214e48d6850d02f20a342df85c908f711ec26e84db0c7a473a2d8d1f90b6221d40bb8871220d16c68fc85b102ee07cc6ef8675870a1e322d8d1f902ee0e341db87630a5e14e441f862d1002191c25385b105fa0d9c14089990cea1cfc6e591570fba1f8445f480190021d343419161070a242a400c177100238cc8ab85f91081200632186491416200440288eb1c4212c422a914707122722420c9c11ba226e241fc841107e441a23dc50d1fe238148ce84fb00ca11ea8e7c50d01f212c47e3806d086e38148e784dca3bf08848ef51f994560e1447e4ecb9c8a18ec31384b709563b2c01151f7870a224a859c385125d11fe1da90b288f710e423f84a308f6173a7e1c3451f860afa8face1b09f547ce24f8556939f0e944e751f18352310a8eac59b23aa1d428f7c439083947b6323853f0cfd38a63258e28a28f18ec2e48457228d268e4d1852ca3bb12dc25c84ab0b7e47722dcc5590b7119e633c873e9d37458474d8f3ca3d70e9c45d50e98b2e164c1f090e8a3d309bc1164e298bea38a28f3c45507cd3d2e08c90291e95479603e80228de3085c79e44798b0e1bc423c51e3a30e24041c28a2ca3c318ec01980310665477e31d832f06560cd28eec457055935e631d830922ba35e24a3d1dd128e0e0444251dd86da0dbc43e51db807a3a1245fc35d117d35e66bc8f18a3b347643994d799af23bca85bc1d9216d476674d9160a3af0ec43a246799b9619e28eac7190e65474e1d0839b110547462088486a39f185c30984f8a39b0e1448251cb8c0227128e4c0df1ef13cb63a88f2c8e031c042784e418ba614c41f68e4122c1471e2f6867ca38b166c38d51c381ce128a720ce41225d46262cd9188a38305dc78c51bfa25615246eb4d7986ba35e28dec03f007a161a8ddce391c651d2e041874aa37310ec20e51b785ce399a8dac08302f946ce329866ca363038c17d4e5f8a82397a8d7c5d7221946b625585390a4939960598e651bd2127c20e51ab85fe18d43084fd98b321cca514c6491fb123ee47d8a28a3531bcc23c51a787422402742c2531d09469603a80a2a347147c31351a181b20be28cfc1370262194c07f4165888200d402080d902c9467629c8fcd0aae466e0ad8e04a3330c441b451978ad63a6c77a50598a723f3274bce9720b14656076905c9e5718c4795512186e24482095c057025527ce2ae89f29e7b18c479e45878c8a161a8b0c62d22c11cce3188732947b175451e5085841a42127cdcdfd00e201042444eb7807a3e6a6a7ceb71a9e31f40cf8bd4a327464c299853111b1464e465853513ad46468c885350a62241a8c8c9310a6628ea8c5c06d2315463e107824e9ddf12c42288dd9116e150c777518da1f2026422b8dcea317019425151898bd61822733c5d71ccd461e1b78371128946161b7836b119d460e1b7836b11b146061ed83f6a2ff17b4304502b8bae266a7e5c14320553ee678b8fcb1f71195627e86551c3526ee2fd89baa2fb09f416d49bb8bf226ea8bdc5350a62242a8bcc5ed0bf225ba8bbc19b18e922f614088bc86cb05dc71085cd06c93ede29d88f2882b12c432a8f29082a13e231fc0a10a82310a156c63f05593ca62af8f288b6b0fa423041178026045a2d9c0fd027116c62d885b30b6a3edc33a51758a621d128b9c53f0e9145c62ea8674822f015c08b4fbb86120cd407a8fbaa2df10441f344158616394420a8de69e5312c4794516d803a05f2771c44d0c12)))) (q (q (ReplayFast.packedGroup 6 0x282c39d8b649417108c21784290daf13cc5ad43318c4618541988f6c84772b5c0a38257164a082418d823b0d121b5c1a6494d84ae02fc50d8b250412282c5a183d1145e2c4c344894d04762bac19c815520662d4a505c0cf01a6282a517c6bd0dae286c592804b04ae0f445898a2f157e03045518a591fca005c541834d062a0c6c7ef8ad695070cec19c8aeb16a605540ef813094b30a3c18b8f5a945f0f4458980bf145e0f0c5a94a2f8c42078416487311db2375250dca1b079e2d0a50dc55d0ac63d6455183d1019a282e589855516b9274e03d8fe4935b278414781970121029603a855f0ac242040528b5d08ce11c485f8b5a92df3b045ad494d84ae0cec11d47e587aa2c4a15bc39b1359093e2af8563055e0adc1278b328b0b030c0678aba83fb161450587e503fa0e3c4e9837f14591f962c2838d0b96188c1b041fd941616141cb81fd0b0a0e343f2894c83fb07f431191e10b0a0e342e185cb0aba157c2b18a2f1be60b6417089e105de0bc47ac80411de625bc7ff8ded1b92282c2c281fd071e286c1e19024945f07f43118615065d25961cc838f12c916162c28a0b8b921b7c8d68a069313157c2b1897d84ca092a4b7c1fd14152316269866c90cf035c16f47e98062158c2b0808301ea008a3ccc3bd0dfb07a4082464d967e36022cfc55f0ac609a412545858b0a453c88c45858fd2188c2c2859f0b9639fc326918703fa188c8f085cb0dfa26d41b08f5307811bf60fe862323c2185419880f51c8a020c2af832f1be6170c2e582db05c227841788a2d128a0edc4c68f1b05be07dc4be900d161519360fe862323c2185419880f51c8a020c2af832f1be6085c2e185cb0aba0e14462893905b6176c17189430c9a17ac37e856a8b0b157c2c2459f8abe158c157824f0f320eec59882390b3e0dc45454799a00a157c2b182af049e07f43cc8b2f16620f040ed83d116151e664b782af03fa157c3cc823910ce3d4c1e08989127e2d340fb833b16222ba40aa910092df0abc0fe855f145e1e6411c8867200a3d4c1e0896f16823eac15a8abc945f157c2b182af049e2cb40fe83cf165d25f6587819320b6400c569459f91f608e44da41fd8cce07f430d86210aba167c51790b91fda10fc4be8b7b16de2dd454184f9170213942358a589507170c2e484868b3f07f42ae85610b3e0fdc536c06d00de0d4a2cfc34f0cd214e40fe855d0ac20fdc034805b0b3e00d443d86210b96188c2de861509ba043c7228e9705560bec8f18e7906c20d9c0b983c094c310dc7054a15942a2c5252dc55d0ac24152522ca45086a10cc5b84a459eca2dea51fc55d0ac2403a50acb0b0afe2c7a2cfd04103fa167c75590b88b3f07f42cf86692082085c33386df142a10dc21f85c30b92121c51f8a6d149e2dbc2358b80947f0fa4310855d0c2a137429789a11506296c24a8a3e942b07f421b843f0b3e21ec333855f16ea2cdc5b383850afe2f2c49d459f8cd2157482081fd0cce170c2e486210ac2185436f8a7509ba15241fb8a47086e121c5308a8d092a167c5ba49a18bb618ac85d8ef4885f10bc21a8b5e90f7157c2b18fe890d3106c5ad480d95462aa42628a908fd33ca443d4799901a21a411c87e88c9b2f2c4a1458595160e1449f41fd83fa402c19386210df225f40fe900b064e199c3108b6515c219a437c8b7b098a1614494459f8aba157c54243eb960e40e457041ff84e239d20fec1fd0c4218540ff86690b3e137c01883eb0c4616f46f891e287d70fac5e5459f92fa07fa1f5c381134107fe36f81ff07d616161c28a7487d7199c0ff86210b96188c2de861523c619a41b384d90a9a2c7c88990f9032e2aba0ffc7990c4616f44a291e3070637c445641fd8aba2a0c439855f1512413433386210c2a1b7c53983eb0b3e167433484d90a9a32544a181fd03fe39c4385850b16be159c59443eb8dbe199c5b28a73142a157c544864d0aba2a0c43986210c2a19a45468b7b09b210b429785490a9a3bd45ba8c95170229143a3814d01a20fac38f850b1fee1c2c2c282372155325664a8b1e9ea705bc7a94e798b96170c16c80310b8617242e586230b7a478c73c83669ea705cc7224f29870a1e72755c6210aba15841fb86f89c7f15742af84471da526c60ab800f1da925364d8839912991f962e586230ac615843f289b10fd20e3c4da8e3f06d137766ee819103022b224f0c55d0ac62782750caa308ba2d7274bc5cb0c46400c73fc36723c539f65578af70d222c1a709ca97161a0a445844ddd9d562b2a6d9c6df14e913ce2af856109e61072269c4d3145d330e0aa8206992b40845844a85a2062a125f6c0b109192f2e2ae855f127e166c49c4b3f8aba157c52ec06900ce16ba525c26505f526862ae855f134128be22090b89417186c2e486210c2a19b42a2852493e7144c33649eb967e41424f0c26b0459276e58f904b16192756310855d0ac2185422084dd07f527265898aa315fe03240a28e969383119c05d49b981f640024ccc4f3090d25f636f8a6c92df2d345a083d51621254e4f78945021229d245cc0e3198521be2228e7e9083166c7ae483f8b76435a41ac17d0956006487848318b764242400cdb918aa11b46d947e1808e010c86a47af889a3f422cac6510b4a1652314d0ef1bce43ca2d8cbcd1c362f2a2b9c2791cf911ee324839b1d41) (q (ReplayFast.packedGroup 6 0x1492179c189033e2bfc7bc8aa2852b0584892425383b608fe06b8dfe815f15742b1828f05223dac592409f80161afc43d8b33001e093c7448029013e2afc0578aa300ea08fc58980e3052a0bcc04980911d420a3c5b089e111722c941578253047606940ef8547234a2bac5af8f270d390bce0b08185224a2bfa14ac23f1626038c04f827110f6170c2e582e105f108fe04f8abf015e2a8c03a800b0d7e21ec599800f007a093c7448029028a26b40c88b2504a61a2c35d8201036a2d4c0d2868103522bac76b8afe815f158c2ae8f59164a09c443d8b3300161afc35081070c46185419a831d20c20a3c7f2807d15fe03bc0c3810b027a1c3c575409f80161afc43d8b33001e1a8402080af164a027c5898145047e00bc03d8e4501d60c740c9810a847f21ec599800b0d7e003c0578b25047e2a8a057c04104e2002c744855d0ac600cc805822d1eb20c541478aa3033a3e0482b813d15fe26e4575409f81b209c400586bf10f62ccc007824f164a0824129809f05e63d5c5a980af047508fe14a9060815f00a40ec81dd015e2bfc57580ef027a0cf475b423b82c2440204fcb33164a094c104816104e20a3c7408218801f2d742ae856301a6031c0668b43157e2a8c7ac89d3164a0a3c830400b90f61aac0838029166600f40078aeb027a2964279868700162d7406685151545002e0058b33001e2bac09e8a59005200f435584f30d0e02fc076823b055e02fc35586e7088a10e42238b5f16b62d9483b84e90afe069404f840913822afa005cb33001e2bac09e8a59005200f435584f30d0e02fc083823f154614540058b5c8a2b188c2ae856301a603445a18b1304e23d640b08dfa80171aac00784f315d62ccc36286e70476111421c844716be2d6c5b284e90faa15fc005840684772ccc0078aeb027a2964014803d0d5613cc34380ed0c36188c2af861504762d7c80d8ec116b63e2483b833d034a2d4c3408b43019e1a2211dcb33001e2bac09e8a59005200f435584f30d0e08ec076813d0e2a049c19e8b530d022d0c0678551162513ce575855f0ac2108c12784f30cd62d942148b5b0836107424084e316c62afc0e4871489e7108c30d86230abe185428a8b5e847f2ccc0078aeb027a296401e802909e608fa28ac427203625ba279c69b017e1a1c12780db01ca2afc58981af2349093e1278b5c847f003c575813d01da1aac11f81a516c606cc344423f824a08ee4a68b62814f09c416483531eae0ee483c8f18801f1a6c0ab800f16a608ec39b8b43014e13cc551823f157e07a416480b5002e04c2279c737168609c40ab81070c4615742b18f591bf508fe34d800f16a608ec39b8b4309e6108c0ab8b33007a00a406091a5034a04dc28a8b5f029208fa279c0a704e2055c02189b100e206940ef81e9005e2c4c55f8aa309e64692053c55f0ac201a406c80e701be2afc5ae8aa3014e119c23688688e6f003c5a98157166600f401485c30b96157c2b082e304aa26bc16d81e9026e04c400b8a850e6e01a405680d701b6106c5898b5d16b60514813473782ae003c5a985cb0b860b8c4d782db03d204dc0988017150a2ccc12a803d00521cdc589814514161a1a39bc157001e2d4c2e585c305c626bc16d81e90262005c05b8137150a2ccc12a803d0052186c4cc8b5f0e6e0524240868708622d724ccc5c30b9215444cc4a858c3602fc06980cf016e2d7458984810aa21cda4d7c00f16a626bc05f80cb019e03145518b13157e01ec0ef80b4941715742af842314163b4c5b249af966600a43338b6514160ce40a482b38cd22d7a11dc00f16a6055c599803d00520abc11d8b4304aa0ad455f81e90262005c05a80bf01ae036c5898b5d028a1a1c127c431165619ac5af423b801e2d4c138870f062a0abc1e081a5047607945898aff09e63faa007cb33001e093c1598abf1686036413882af05f1003e1c685c30b96003c5a182d9150a2d7451781fd073626ba517c607145d2a16599800f1686095401e80290cce2d945058a850d0e033c50d4a85828a286e2aa8b12801f003c0fe423f94b21a1a007c271071a055c599803d0d8a00a42af866714362d941a9866904b22d7c0a48687017e2a145ae81ff05f2003c7798b5b0afe08fc1d388fa801f172c2af85610872003c20d90e502612a1606880cd018e2c4c5518abf03ba37d2541c0cd0d0d296612c8a2f8cce2d924a6c4e30abe158427384eb16be46e45ad4681834a1a0455f80d9059241e457f81a70d1337fc589468183922d8a19cc03d04b21a1a046cad713122ccc311855f0c2a0d1c046833104722c94199831b11a908ee0ef81dd16a6093c55f414b82960d1c30d86150aa619b20a5c0e3011a0abc13982f8811b02340a5814f1626154c5af408d929a02343408257007a15742b1823b1eb23db45518315004e387211dc03d164a41341048ecc811b1a0411d803104ae00f42e485cb0aba158c19d833915d62d4c02180f31e36391454181a503d207940468b13157e2bfc7ac814b09e641b48268f108d0315742af84230e762d94595854f085d13ce06180c9157e2a8c0f482c900f602fc05a423b868e0cc411d833b15d62b5c592831b041218540a3904304ae00f430d894d14361a047428689051e08f43268b650afe2d6c279843b0cd913ce2af8561083a13cc27190a916bd286e2ae855f0846) (ReplayFast.packedGroup 6 0x402c820822d062a2b2c52d8b1902923e84014828f0866172c2de8a97055203340ce8f8106720abc585400b80a6000c046855f08ce386c00540a5954a11c4556408d947e000a029c0a500a60232127c5c30b921232046c0030aba1584807855d0ac2000c7e0809d0b8617242ae855f049e122c0468b6e80a7029404e80030b8617242ae855f07fe014c2118a3f09162dd4046c917011a2452268c4bb07f5110630d86150cd903960728206885f04f48ca44238aba15847e042f38aba157c39d405387fe029404e85c30b92124c2458053000615742b08fc10abe245c2ae8915163e02362cd891880a7000c05280530b920ffc2e1809d0926122c802808d099e186c31084f904aa0bca046c34d011a2df21a6c6210aba158430a83fb07ee110426e42f384b6244a16fc0dd05bd093e2e185c90abe123470d40a5a00a029412780030aba15842a689d507ed002e0058b7308da2db215ac3711439096e804825b09ca139c576425b96d213ac578425582aa3cda127c0a500062b2c11a819d152d08d62ae856100fa3c3c04b4129808603ec15a40a5800603d405284d71ff502362e480f5014a135c04e85c30abe123470d800b0119029685c80a380da0452046c4d30c42186c2af8e1b09f215742b1856116ee2dac2728a5307ee01bc2218b7f0afe092c59d40538b921884712400b88de11c45b340038b9218840018524800f3dd4048400380a6000c56b900715fe3dcc5af80070862002a003c007001715245ae400780062b5c8038aff1ee62d7c0938abf01ea02342498b630016001c0518aeb0086414c80184bb1546141c74680a48147000c56b8127157e2d8c23780070b86124c2e4848d16be03d400580c30c3618842af8561023a13f4210882d16b6434c01c855f0ac61c1438586990d5239c4094812504a2001412580a3046a2cca046c003011a2b5a118c61b0c42010c02384fe8433010479240f381e639120a5c357067a2372093c0410fd102be2af856123dd023609f814d15d613445af400f9d12415a005cb6300062b5c01885c30b92157c2b084e3129a13945758b5b008643d42108bed1c89001e0018ad7006206cc0db8aeb157e010c4dc400380162d3c0078b430fca023455180dd000e000c2a682f316c102360038003033e2d840c880538a9a2c4a007c00b169e157c2b1800f029625f4599400f800e000c0c98b12800f002c5a7810704be096c5a183311649000e0298b5d00162d3c0a3800315d603b4057810b0d4a001c360800e800f03b401d8b5d00162d3c0a380290abe158434f86a50d5239c42118b2b084a2d6c20e84e3024e0cec2cf8b328007014c5ae800b169e051c08380290086093c12a86d90d4a10bc0018abf00721a1c35f8231164a0c6c83a810b15fe03ac0038219056a2a8c1488b43011a0d3215ac5630ac200bc8f2423180a62d742178029049e002c5a7814700062afc01c86871d1209543528043020e170c2e5855d0ac615840198331168608c418a810b01d60014077802315fe01f45518091051e47a47078b6516660b6c30382b5118108c6005810706622d0c01c8b4f028e00a42ae8563066e40641188b3316ca0a3c5a5400384aa1a94021800b169e051c0018b25006626e457f80ef0632042a001c2550d4a13cc5a1805316ba10bc127804300162d3c0a38029063641d40858aff0006001c4dc8687005e1afc5518291043113ce021800b169e051c0838331164a0c6c83a810b15fe03ac27989b8885f002c5a780bf01a6031c06680d116862afc5518b13029601ec0ee8b33058e02d212ac05316ba1b0412a800f81a6031c0078b43157e2ccc19ac265055f0b1c72a42558052014c5ae824f00162d3c0a38e71007a2ccc0058b4f0aba095419b8b2506361d9a12ac1070c46157c30a8df30665093e2118431084a1b5c5af407780ee032c04840af80160c645a740539436002c1e88b4e8017002c5a1805307a62c4a04fc4670809014e2aa80528017014c0058a1b015e014c0c890cb1545002e057800b0d42041c311855d0ac6185404f8aa3005e01f47ac8b25066a0c741278b13028a042c07580ed1c8a010c575409f80a6002c74482af013e2afc03a82550121027e04f80af00161a840208083085e2c4c0a2810b01d603b47228aeb09e7017c0f18130885f05840ec9100855f027c02980e7015e002c350861b0c42012c06480c102162c4c55f80eb01da05840ec808315d602dc0998551090213e204fc05301ce02bc04f80c901822c4c7528abe813f002c74482af01220014334809e85670b2483c409f862a402c59280531c7e2d9412e809f16be10bc0a4905d098215245b042af80a6095614781fe849f058476740af95fe093c057409f807a027a127c05300161a842a8854b16be3d845b040af95fe03bc00586a1162640ec0a2810b062a402c18e8b24813f21ec599405380161afc08380290c42188c2b1856110f62ccc01e800f013e2d0c12a8409162605141e68b5300a60abc15a8abf00820acc057802f01aa01ec01186fd016902be159840910f62ccc04f8b4304aa00f41278029154602bc4e442b3813e2d0c43d8b33005200f400586bf001e09542048b13028a2d741e68b5300a60ad455f82af145e079c763846709360aca029cb5d145e093c345869d00a60a3c0578aa31e822afc86490f915fd10262e486210a9a))) (q (ReplayFast.packedGroup 6 0x69403c846b014a2a9c54785510a9607644068aab1e8a2a52029c00b152e172431080530a8e1492029c4eb00060f64025804f017e0fa43108615101a2aa426f89750a0e06fc0e48705152a2a3c372809f1bc90136549807b00060f64549804d154e031c5478127152a03c4556846b037e01e2026c04d151e031454e8aad019e2abc54783ff0c36170c2e486210aba157c238850309222944529859b14a9013630d86210c46185409389a28017013c00180c90186002c0269047151e033c19a8aaf153608b455283d90afe014c5498073152a03c40d3808d080e1abc80f408d845a2a9403dc4eb155901ce001822d154a0f640938a91155a06cc27590a30e29014e064804d0016411c0678aaf01862a3c19a8a9b045a2a942bf8073008226e40294073800615742af803300e6215a029c04d0192002c0618a8f066a2a6c82380cf155e08b4552857f0082000c30d86210b96188c2ae855f152a014c018815306ce23ec1ab8aa103d21ee427c8aad10de06b4135898100e7159c54c40538192013400580c3151e411c05f8a95152205fc19a8a9b019e2abc2e586230c2a0d9c029801700e62a840f48ed5155a0cc41978acd035a2202039c55f06ae06ac47d88850afe02c41008aa480a70cd454d80cf155e01042af814715420d5c0d5877111f62214722857f025e02bc552404d8016034405f81ff011a010403d8335166e01340398053028e0f1c5aa40738ac615747ac8b2720062b6c830828f21a1014e06881ff15de002c00185630aba3d6459380730ace2dd40468335166e0104017807b1c8a02fc31085cb0c462c0c1b381050306014c0a58b5480a709cc017861b0c42157c2b082c900a6427c6fe815f09f9013606881ff0006158c005855d1eb22c9c039856716ea023419a8b3704120104017807b1c8a03ac025804d017e1af436086a501e62bbc091833b0cce2d42079c02f01e501ce0688563001615747ac81ff164e023419a8b3704120104017807b1c8a03ac025807316aa086c35e86c10d4a08d457780f3825203cc8248adb063a042a11ac04b009a02fc19e812284370824026821b051e3f92039c00b00e609c406885630aba3d640ff8b27011a0cd459b8209008200bc03d8e4501d6012c02680bf0c42188c16481471eae41e405a805315de041414781a51c22086c5b9843b0d7a2dc435484e7024901ce0ff80d100e507fe00589890186413c12882351582000c00580cf158e158c2ae8f59156e159c027804d157215fc22085a30e421afc0ff828f21b509462228251017e128a128d04f046a170c2e4849080f3012c0278078846b02bc10085491bb108b624082018abe158485f414783d20b2405a40cf888e0bca03cc1250d5a1b84202400b819e03442c282af209e2d12001c00314b6002a039c3d116a1002e001855d0ac23f04220807300162dec12c887b1671002e0398441046a002a028c55d0ac62cf47ac8b20801701cc03c8259028e1104005805110f61102028c2c500a20134128855d0ac62b3c59e8a9b16422b9c0c8900b045a0c541478f810d221ae457d8201035e06c455c82b316610b16028804d04a215742b1887b159e2a6c590900b045a0c541478b3d03223e0435c820110f60f1c59881a50b96188c2af8563058a3b5c1b38afb077206a41648ab880f3051c0398051009a09442208003147e291400585cb0aba16f42b18ae100f2402c1168315051e064c2048aaf05523e0435c8707040206941e38b5908462264271850888472bdc73e81af158e0ace06c82b288131104039823580f215742b18f5910f62cf20a3c0730882410403cc87b164101ce0018ffb0aba158482280030aba1584268807315ba002c82f84410916051c0018a3f16e20344522842f160a01e411a8aa880f301cc0058003147e291482f8add16e20344220848b028e00a434386a116f62da47c686bb03221f44361820115e203ac0d28ed480e711040018a3f148a122c005855d0ac20fec2678073028e053425d834708463a0a039cffb000628fc5228441091615842ae83fb0976135c267840907ee01b403481470016053411a8fa1012e005c0398079005210bc345868d16022acc34e84e309d241fc57181a5026501e60a68ad915922ac403c84d30d3910260a3800b029a000c51f840915b600a43464423805200ac01384231521051e43d814689a71c242854409800628fc2048b66885f05fc21744cf800628fc00580bf011a3fe4823448b94c2000a217c0ef20b9108e54c9041153d10262728b72869b247c491840312210ce62ae855f14ca298c2cd8a6681e7010c0794079835201e2157c0cf01922a7212ec14d027e2bc20b2c4e90d19051e01f803d16690236068906480a7170c2e484872079002e204800300162ad42ae85611f8228fc029856109a61574822855680a72c7c58b843315963e8454b80cd011a014c0a38149161e059458c405380a62c2419a8b0b041200f458f825d005600d42ae85610d0e1a841578af909a23dea157c3351616036402085630ac2020c4dc802315ca03ac75b833d05662c42046cb171f422a5c0668acb163e10cc0298b0904ba010401a85cb0b7a276c70982a70f9202344dc8ae5033a15742b084d1085d023654b8ddd1151014e046834d00a6186c30a88c4811b014c30d8615099e19b2029cb1f147e2c5c2ae856304da) (q (ReplayFast.packedGroup 6 0x48a018c5ed076639a2012c153015200c40128033006a017c18a8063051e3c047538eaf014a2024436885f1036192487e85ed0ba60c0c3a8874f0eaa1c6437d86d10d0a1ac4196882905c60d1c79587330c1a0f5c19f83410b42125c09f91da814b017c75380a506e22052052c05f01523a9c0a980a50e7e372c87e83710ff102968b08371101d018e031805f014a0c241c0836d0ee10296052805e80c71f341c2875c80bf080403187cd00c602bc02f806106a621b410c87510e9a1bec40487f7015219240a985590ce200cc01a83492356086c25e831d1aa9086e2e98031006600d46408c890ace082417186b0843302a487e880880c7018c29780af01523bd439f8dcb043243f41bf87ea84330dfc3f9406380c6086403180af02a600c401a83ed0a62327410d87f302121e3210dc15300c6458439f8dcb006200d405783ed0a62327474d80a900be018487e83530fd60c6c6bd421986fe1fb2104c5ed0c15018e3fb8063015e21b440486510c02054c0548649073638d43a8874f0e321b4423d82330b263f644144063815e159403080630b5e21943fb80af02a6017c0308353006200d443688090b360d246c28c911af908061bd83830fed02be10087f1015e1fdc1c187ba84030dec100837f10bd08060a98635015200cc01a86370af2169405782010f821f143e685310f7a027a057c033006a02ba0a9c10502a50806019803510b215ec2f287c683ff14dc3bf415383fe054c40941ff9d4e21141bf87ee82a70dc4422414b898a36a20a3c4ab0a7214aa054c1050151048e2ac8e8e820b14e475640f3838606ec66640d5986e06fc60640bf863a349205cc371230502be31b8efe81531b7c42340a58c764572003c0750182001c8d2409f8baa396a049c045008217342e282e0810b02143d5853b0f4d021629f8541105d01ee049846d0ded00de01c8c1f05da00dc67a807981b601ea01bc03719fa027c0574037815201e40528bb7010a00dc01c8c1f007a3354134856f0ae233b4668845b0f860a447aa8cd8815f01e40528bb70f922094047878e815301e40528bb7007a33541768e0f0172334467e809f10b620942b380a9230233b203cc0a5176e00dc01e8cd505da179405c8cfd00f210e40548cf5013e209203cc0370bca00e460f82ed230233b40578cf501b601e2057c2ed007a335401b85e5017233f40528bb7013e116c41240a5810a00dc01c8c1f007a3354176903d090233d405782a10bca334405c8cfd013e029442d40b984d210f42c585ae815f00e47a08c1e815310e421b8cf508b633b2042c039183e00f466a82d119ce0b1c66c80850072307c06b8037007a33541688ce7058e33642df83c919ba37fc2a681d90a5102962b38ced010f10dc8c04085879a333201bc039183e00f466a82ed15ea00dc06d8cf5010a0b3c16882d3015202b467385cf20e633f404f8ed110e60ecc3d840858072307c01b80db19ea03545db80d919b2019c01e8cd505da091c1268263041e162c66882a719fa0a4404f87c8806f00e460f803d19aa0bb457a8037010a0b341078087048d027e04f860719b1021e176803d19aa021c2c58cfd0072307c01b8085082e2bd41668277090233d41328cd90c0e1f7c42688030c9e21cc01c803d076217ec15f8e1f0cfd021e176803d19aa00dc01c8c1f010a2bd48c782cc810b02e400d8019010a021c2c68249083500de01c8c1f007a33541768af5059e0b1c16882d305120b3466c8ce70b9e02dc8398cfd014a0bb41f0844b006e1d5c41980af017e37041228803004621cc1d38817019f05bc18890fa817f00e401e803f081e218443985f508f102be3ab83e1006e378c20c858f0486091403884b31cf6200c4398163074e07b40b78816814b00e460f82ed0c0e01ec67a409f807a335401c8c1f011b0b1c13291a080f710e403cc481094501ce1d083931369014e26684d50c4d013e87e88dc809b01346d2846d1b410136238846f1b3d002e00580bf0b921884808404b805e158c2b082188017013406580c1019a002c001855f0096014c0278551015e150c5728ab5161a2c5458d8b1d019e0cd4275845f142a28e2027c0cd0016013a029c04f0c3618842a88ab5045a140a027c553162d012e30d862109fa013406580c10016000c1f486210c2a01e4029804f00962b942a5825b00f62bca027c0030abe2c645628b470a96033c19a825b16ee3d8c22f8a388097032c060800b0096013c001855d0abe155455a8b0d162a033c19a83d909d228542038a3914ee1b941f687050a0d014e03c804d0182033400585c30b922c5c5778ac316e2014c5b9848700e501ee26c845f097e28ca039c04f017e01cc6f28b0280f3013406080cd0016013c00183e90c42157c2b08615015e427c58b8aef15862dc45ba8b7309ce014c0398b03024e137c56d84c50671014e2e4862103b214b2026c00b0006186c3108a97152601345528aad00a62a9c06380d3151e2a7403c833503c22a6c550833d0aa6153455484fd1556139c22c89fc80a715440294079809a2a940058a97009e154c00183e9155a2a4c30d86210abe158430a8aa909fa139c84f8aaf00e62a54093880d09be0ce2039c4e70006157407881bf1f9625ec1f6896880a7406c057404d9526186c31083ff009a2ab428184eb152203b400183d907fe002c54b83e900a6) (ReplayFast.packedGroup 6 0x1c22c5c5bf0b76010402384908adb15b45e4819d18e915b60c9856c8b0b194c731458389ce017a2bbc57713560ed44a7457787620ecc4a5456f997206bc61344d986aa0ef205dc0bd017600640338246877305dc1dc44d188aa13421b1c62709b20fa4001435380ca0d4a0b7c31102de0d8a2b6cc75032e2e6a295c19d178d09d61378275047914262f985ed13850f7e1ef83f889e709c413682a280bf050c2848e8700bd137e06690a087df425422d83ee8453157431b8626843717947bf411183da3da40f5410f87563cfa015c02b005a176c27940e18452038408783850f15043e28b85390c723ba46f58e1b0a0e043c1c28780821f145c29c86391dd237ac70d84df043614ac29c851709563c3431c8ee91bd6386c28390f509be17ac01680030ade0b84087856d02d2044420185828adb051c78c915082230b7c015817b1ede195c32d81111a4e35146a490e10c0e34ba088cef121c20f4c1e88d62821f0c2408781111bd6386c26f8027005a15b41938ef902d215dc2c184030b620f445f245838ef220e43d287ff03ee1ada2bbc4ab0a72081c0348055235a11e41128fc68adf14e4877851709563c3428390f5021e044431c8ee90ade0b7c103856d00d201541fb822508f115be29c90ef0a2e12ac786850721ea043c31c8ee90ade2b7c2b881470b7e115c2688099012e008c03482210cae15dc7e3457180fa05f22b7c0270ada0c9c1de8be1179a2e9c2748bd08adb009c0158bd917b613a45d4452b8a2e086c29c86391dd212ac6f591ad20b20bcc87785bf0a5601a402a8fc7097a134411286570aed14ae0138f7923c614ac201853b17ed14ae1b88810899310fc251421b8a72145c2558f0d1bd618e482c821b1c0a0c7e8c5855684fb09b41a9422981c208a41c2827c845300ac016838507060dc41bf875b0ede1d9478c82cf045226843c2427d8efa14c43ba40e181c221ac28b88430a262144253850509be00b401485850f9609f43a8874f0e321bac2bd84c910ba18d43fa86651e2d09f62b884de81c3137c29580e11bd6210a070c877063e21742b6886b0be61914016857b0b36174c01987130dc61f8c6e586e90e5a180c13e8e591c8e182c1c680e08adb2174318802b005a1f2c2ef856d0dc61cb47eb886a863f160c4288653097600b40018637100e15bc3a786cd063e1fd42c587cb06da3ea440c458b8ca63c5c78085ab1f9d160e43b85f3005a15c43a8874d0e321c7c37d886b0af621742c585991c921f2c2f2802d0006201c2c191630fc5162e25388770c8a19c42ad880723561fd478b87cb0b0b0e043c9457b8c623ed22b8c8070adf21d443b431f805600a41a482ff0c6a0c7a295c86b106e21dc29587510dda209c013802d089a175c24a84628a5743f4403451b8406081403845038e3638ac72144ed8a7e048427685028a2b37cc7bf45078ca63e4a281c53f1bdd137e26f886289ff17941408f190452444a279c62b0ad9137e1c2878889ab0dfc1b889cc804b00947a944d3804a3b2a268c025228d133e0128e6c899b009441a44bd804a18a2259c025117d125e0128f9a882b009420a448b804a441a23dc0251bcd11e601290f0889f00943374445804a452a21dc0251cf510de0128dde885f00947284423804a3932204c0252189101e01290c2851b00941464171804a05c217bc02505ed10160128e6a87c3009428d43d9804a1c421dcc0251b890e9e012844e86f300947274357804a370a19fc0251c0d0cf60128dfc804700940114071804a01c20b2c14302c90cee22d8bb48673156431982ff0c210cd6310861d0c2e43fa053c0d9014d0cce2ee913c84e702241394125892a0492198c39b12c90cbe2e290e88493036c12442f38a723efa176c63b1e0d0b8631d8efa806f00ec01b41d983b23eaa169c53d1e990b3e31d8fba859b0ed431f42c5888e3b12161c5d7225d09461c28250857f194c32042af8cf21d0a153c121080633c2148c047008613ea144cbad08ba33a213bc1b50362307a139c02505164302135c2c32341096607d87611db108f631d833280ef0a4c0c5807680a7057c0298f8e801b00f4006823c84a30dfc1c1889a849b099c3874249890202da11ad0df012e0a7c03f422d8952194c74e421b895641648cd84dc843302cc30183b71db5080632d8661020507fe0af84cd1f1d054e2f786fb0de612547714125889a17bc23941238c760cba082c0250c3e18943ee916f004502be0ab870f0c76467a030c1e51dad017e0a1812480bb10647c3841d0b121232017cd9117e2116c6c44025804a0dc40174025804a017403082f9015e017c35887be815f0e0c017405f9d4e017a017c02f10f102a63179170814b06440bf8bba809b01346238c4908d6311202fc02500ba018417c86b104021eec1be875c8067174c1cf85fb1ca638e472c402f80be1e5402f802500ba018417c802f00660a8c1c087cc80c718b47f1405f814a0e7c02f8ea701520414031853103fd018e05480630c5e19d43a283890ed502a6082867510421ff43168fe30eed029633a80250fae04143ec91610e7e372c87e87ce80bf041433a8025014a1f5c3ec87d322c21cfc6e5805e814b041433a80a510263ac43fc862d23ad02961d583790eee04143bf86750bda18b42988e690ed5018e08286750fd61fbc316917480bf47ac3e7403585fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0e0d581a719cd19d678986748f8318cc604462997aa18a45c647bf9886339c0d78d408f7b10bc70644cd81ea1332018c62f00611eee31687448f730ff41fd806f1fdd1ec664b8d868f4b01947d147959a1206f466643a987560d62040c4ab01010e761d4839d11651e4e323878f8c9223923c6c65d0cae189a1b9c37311ae1e2e4a0837511f91e262558f0c8eaf1d5c79147818c5a18ac31789de875b0eb41da88b2843f087c091477f848a0b6a3bec3031db91de687588ce873b0e7c1ce88968eef1a0c8b046e38c723ba2123c6e3048d1cde39b8d32878b1ddc1e283c31a551dde69a83cf1a591dd679c8ece8637326c6ba831b1aad1dc661b81c71999113e1db844e8edf3d048af476b8ed631f45ea81851a111dae3b58c6b03022e8a3b5c19102fe2f023b3ccfb227234823b2c5c902e2373a3aec041008e12221b4c3c106d11bde1ca88f28d5300648b642c185820b2c2e7469d986a1d7467d81af18a915be0e18c2c80130354004856f03661a722d6c6f70e26181c354407b884a01ea0a2c2651c9503560b480d4827f051409f45078a26141a12cc1e304b107fe30e81fe843716b410d407b819a01ea222c63b0889105631d84148ec3339468c81bf1b311d760d981b7183901ce1ce80728eb70e4c8d3475784de0852385c70b07751cee8988ebf0a51034606680d08e231c444b5853312ed1c5638a8db91802116c6d44737879e34e21e4c3c91ace35d41e68d388e5b38d471c82088e43364c6ce8d688e372f8c22e845f1aed1c5638a8bf508b22fea38ac45d08be3692389cd511a66181c6a546f799fe342c3038d0285df0bc41778070831f1bdc0c78c7b030631a20c7c19b031e318a37bc1a103261bda277cc871956181c65142a58c8e19dc72e84ee8427422418982130549089e1ad83bc8437089c10d46c59f5a1832266c6c509991b6636c8dac8dcf3de40f546ab8d561b9a369c5d50bae24320cacd4f032a30d40d986d2832b1c4c0db81b3032a300a389d11d033e3012388c5370a6a259a263c6bd098d1b662388c4e8d731ae463386d91a051ae635c86d903022e7235cc6b918ed0fbe1f78cbc875f0c3c01141a9875e06a2387c0671ef1091e890889d070623fa107c20f048d02960528ea88e173fd4189821305b51c2624a891a8e0f09b4772470585ce3f1237ecd3b198e06f468146418c82064c0cb8b968c832f140ce8c70863b0c7432046e386de0e141c089968daf1b5c37e8c6c814b1b8c0528181172d1bf60c88bc28db305fc0c88bbe898f0944455837b11b105be7f0816f098d19be36c866e8def061c68346e988123832373cccf1aa206fc685431d863a0c646a946e59c1a0cb431182988d23268c0afc15f1ef91a36355869107df1a340d981a71a1d03ce1f780f31772318a371c0a518c91b861b7838512c51b660c9819717391b5e0bf818117491b4e5da819118bd1b36464837111b11a6e1bf88808d331a6c34c46af8d5e34dc1e18d3a855716f42e582aa8d8b00440be46c38b7e264a35fc5bb22cd1af635f86bd1726068c63d46c1817223ea35fc1970326066c5d046bd834206745e946bb98fe2f5c0c28d0a8d7306145e741f1a11607c21e4c6b907920f546a046b99ad20f2c69946b18662255c1ca895e85330a8414c46af87a20f1c6b940bf817e31bc18b8c728d5b17542ec902a8d1342747c186888d571aac0d381ad19f91aae65d81b31a451aa60df8cc68d23181c348466b8cd630a2337c66f18611a7e2b08ea28d231a440d381ad19e91a760db8c0a8d370f441e98d648d3334c41e78d368d2334740d98cb28d0300ec340468d995e06b466c4679834e06c40d98d1a8cd719e433581b719b11a262b186268d0300fc01e8cd2817f0c6405f467f87a2304233cc66b181d110e22180871e4519d665a81b11a2d034635286952141032631d834f0cd9030e1d38de88183030c06080cd018e2e1a060cbcf018230c2061c0c901a2030c5c5466f998e07246a5466b835e06cc61c4641990632141e58c708c7f17b48bf85dd23750f6e22183db010e169420d414d828a053231ac0f1037e40b2108c2111be637e2022c0450c69059601d81648c6b1024011820b1bf118ce0db81af18c118a60d78bb6829b052409e8cc8827f04fc0a68c5c8c3f079425644df88ba137a2bac5e509db18dc2ba43258c760c9431344c79e2a008a1f8c64709d90fbe0cb8b9081e7061c0c58b9281ab002407981a7035a307a004c00901e60352004cc21195a072468440059d321314002800907dd0c36263845f033e2412141c30911fe0c2446e89010c92182c141873f1b9638d447e42838612237448086490ee6182c47885e122c223d418683831dea227447c8f0107e2102447e82831c6a17b471c8fb8861b0c243b9830b061a18942978478835308e429e84030351182e184838f871e23741cd8900871f0e3c1ca88ee8bfb191c47243a98bfa0ea41d288b08bfb21fc1d188828bd7479c011433986721d32265c635099516de2ae85e50b9d06a605085fd068a3f0c36985b7235103ce0d480f28bbf129c3278f1e849718c431a88d28423084412545dd8c9219143238a088b63344c68a845b1779125e87b84968b4710c428545a18b4230045d18189178116862d08d21033e31aa2d0c185031a329a134c04504d201c22cfc19d032e31f22c6c4a1093e) (q (ReplayFast.packedGroup 6 0x1a420cec5c90c42149408b90050a721b9a08bc5c90c4214942a6819d0b9218842928545200a045c0c9cadf2005045e7fd854d200a432c00183e90f86186c310812909fa07c408b86f90016170c2af85611f422c8c8e4817909ee108480b901d04b61bf46f9819315a11bf630d86150cda000c01685c30b96157c2b18fe9077a2c8416d91410df91f0e8028765967e3de238bcb1902862b92387c03d00762b9a37ec07316ad1b9e88d8f7d1ffe11020cbcd3b032e2fba36bc01300ae045235dcf1b0479102e35f82a30d8638b411743db99822eac0c08cb0833b404c54b819d159503b637e860701d9060e3878183032631921e6c55f08a23d0a0b9c0f50ae105be0b7817300450cfe7d086e6862f41bc1ed822c8537326c0c88d40852f0d4c7bc414d940e0e5c4df413f8dae1aea06fc0df222904b6653819d180104ae6b08316822f04fc0a640e9822e102c07480f9205204ac07c86bd03ae3d7a095c11701d203e486591690a26155a074c11708161534329812b01d203cc0bb845281d303a408b854505221d94096829f052e0a6c06f91130f86373a096c1171f42141c7af812f0a8a0a443b2812d03ca373c2e2845508ae1f0c01180690e2e02c421183ba825b045c2a28291086e114a074c11708163d7c09686530256151414885490a9a12c4211918d01e61ffc0f181e5237e15b40748ecf05af202435740e981d20b5c19f83cc8c27184c30b84fc8297329c0a58dba8dfb36d465084c51b4503b66548dbd098a36aa02fc0ed00bd1b6636c846b08de312a0a6c14d0dfa050c62b480d8c0e1272387c70f19fd20264fa86df072a0e6c4f889f6867f29b419f480789de064c38947ff87760bd42b68641056e26423f9c34905fe1fc61cd86491d2628a23b7c6df13c514ae1288994862f14ac63940bf817e064c0cb8b99062e2e52387c18718e11bae76482d70e1e373215bc395056d142628481830326319a284cd03030e31da229c37d08a504ae08d81191ea204aa26ec4ab09b90d4e033835288a70dbc1c289d084ff09fc3ff4265a15e36620f8c07103e601c41208117070a47040f8826508a63b0c28485dd0dd60e044d246eb871a1ab471987510df6183424987f288a707cc8e0855f0ca20b842ff91371bd605dc22884b709661dbc22985cf0ffe1fc42f3426580e2045c1c291c10dd507c61db80b31c5e08646df8265236207c219cc33921f9200e325864f14211fce3ae84228eff1b7c53546eb870226a2265c37d13cd090608b8071070a09041798db284830c248e0817720b245640f989bb071a1dfc37587510df61bb476182f509961fcc4c789c5048226da3f9c6fb0ce2200c51d87f30a762d22401c3811cce26923f9c6fb0d92266c521857304f2176489a477f8702267208bc0710efe05dc82c8de10ec6122c04c854d022e03ca3bfc28102ee41643b1848b1e96153456f80f2884705dc20284228dd7390c71986491419132e4de8a71236e28d2232c37d13b9103636f8a36850b1b7c52742418a661192107c6df14e501c61c2836f0fe628b4038820f22561144732854921dd083e51589f91432180c059881d0bda175c87e87510df644ac249860d05c602c42a484bc80e30e141b787f3136628b45128deb1442129c3238a1900e223ec5158533073e0b9c2eb803322b61cb4513874f0b321bac1c089971e2e15d426589d080e3289451689b31bd628643238a2b0bae456c3a886fb22a6124c03840b1850a1dfa055d09f091101c622885ff0ca244dc27b84870162104c20687ff0482146c2ff84f701561144243840d0ca244dc05884130ffe090403883e10abe0eec2ab8fa1041e1974333880303da3f9c0794803a346078c204868f02cd083e17c84510bfe19442af908304c6083c4e385cf0546179a120c6510b52090484147ff88f60d5a121c2430b52442a382c221224509ee13d83910e091ff60ab8fa2856f0e7c15b47f78b3213b23f9c7f723c60e143f987f986de28aa3f9c3850fe60dbc50f88fb080614ec73b87510de6049450c47f38fe61fde1c2836f14491fce8f183850c8e19441b78a1f145617e429d86770ea21fcc50c47f58c0209142cb47f38df6175c24a815322a618044d947f1844a271a3f7c4e709ca33ba3f6c5ff2215132e1f484ca8fd71fa471946f5818e1bd47b347e9871a07ce0bb81f3086d1f96328860102a7175c0a947e38c02429a1b1c61b06c50cf652e85af067a111c24447df88f637523eec6510c6e3f4a1e6c641079a15b23e3c7c70306061c63f47c798da064c68547358c9e0c0c39a410f821e374c1d447378f8e1cda0b8c6210c3605c21e6c3cd0789167e2cf8bd503262e8a0f8c1f103dd1f66145830f042905c6311817113451f0e2df85c522291e563ca87c31a811f5e27384e519891f563e28d01039632b237ec13f029a31e21b1c6150c4618841b141a7834e1bf233ac6751a0a34f40de8cc88fa71f4c3e781bd183d10fe21f8eea8fa707043e747d1807e00e462647958f861e523e7cc431a3606ec67347619a4233ec0de87608f9b365c67c81bd1a3d01ce03986b08f97121c86e84888f93050c0a4814f18b11f1e1e983d11acd06d60da81ab23e106d668d81b5184d1f0e3e18679197206e465847c5837e0714660416d81de05b489941b18cb619840ab908e834f06c40d581a719c106c668a81b11965) (ReplayFast.packedGroup 6 0x2aa05fc003004a195c333865d0b3214bc05f8f931ebe3e9c1ff80ff041a09fc1af82cd013616647ae802d048e0efc1968f01042e002c8cb890d1236088c72f43bf813616641b982b90d8207bc2d28e5f0016246c8ec890286bf0ffc6f082ed061e10ec8e9833d81363d7411781ef127508be7198e590c9223a2106c0030cae19747d386670b3e0cf4106822e85b30e842b6420d825603cc1ad83c30ad902fe33385990a5e02fc13f809b0132083470682cd05060a841b880fc841b00b418e820c859b0e3416b40998006195c32e8de10916147c08185210f1a0d7c1ad830f095a008c1f3843d1c02107c2d285890132386476383f3073a1efc16682d8817f000c01286670b3e03cc28f85210f1a02fc19ec40d050a478c079835506b60e1c24a86ae817f000c3c68667017e08be1de856d074200b205fc0f31bc20bb41af835b061e101c2b683e7087a380420f85a90b4a16241178e19017e15da18ec54105b314fc48942ab85aa0efa150c67d1c66191c446854112250a6e14d8bf280c714fc2a083a114ae29240318a00853f103424a8284842725c424a896a841b478c04d837303de1d6c8e341ef8e9a1a0c07e80a9a2e202a431688ce813717b42fc8918804b000c2978fa1004a16ec2df85c1041a084c32e86670cae108c04d810321f2468c15086e501d209fc0f7870b056e1b3418e83cf1a6907be38582dc8137000c32b86670cba3e842968dcf03de07ac31281f11c1a09fc14f85b70f4a026a14fc38d06e6002c15c86310172090e46e874511fd084e0018025041a3e8441f865d0cce195c1098f79020643e403285710bca0a847ed813105560264118c385222d084e7d085bf0a5a122c25882430059083614f910e81fb088c48640998462221a012c0031f4200942e285210a3a037c8a6878d080a10bc10980fd03d600240164025800619743338657013200947108dcf1f263e9c8c68f790206472416c858904263c0452e40258006026432b86670cba3e842cc81f104fe009428f8f79020643e48e481770f1a01a40338065041a125c24685ff22560cf41ff8f0106c60e7c1c8c8b306d622ba1b1cf5d11f60dc449e420d9ef201a487c817506c6431c10685eb0b12107a1b1c17721f20b6637282128573461447a407f86e223ca012c09903e209fc3338fa10a5e07bc2968625096e108c706807f0b8e02ac2cc82b90b52180471387370d3200940fe8495017223ca15cc5e9071a096a13fc6df1251096e127874d0d06096c11191610e8618bc4674223924e088c4a0425b9206241c281890880ff000c8a6807f04fe173a0fec90d06fe232a04cc0030cba02642588f5f0a5a40548cf40998cba195c0fe85c70cce3e8404c825b091202ac1f1801f0a5a472409c82ab8cd60f3c615425b8006197432b81fd0b8e3e84128851f02064724155878d0ae2089c2d286eb0c0909467d082428447175c3a8874d0df61a0c30491610e11026632e865703fa17a42e38fa10b320ae42d285ab0446180c24480ab07fe006c04c8f0104a2096c36f82d9073a0df42bb42d9849e3d743a68777130d088e001841f0532147c03e810321f20f9c11180228573197432b81fd0b8e0a64155c0030cae197428f807d1ef2040c87c878d00ce15c483582e11f050a66245802c83fb000c8a6807f1c1207f477b912d06ad090e1218008852f0fb4026425d8dbe25e212dc887070a25aa055c3cd015509464bb837f12a1093e2ee8e32848704dc81181388463222c44788951126390444441fd80060a648a6419d886620320c9c1690fa505c61cb82b882cb06b43e2404b8be2012a094c647100502c630080b0824f180412141178612134a085c64b0e010306213816480a314f42ef404b8722388a016c6e1112a0dc444240039ff6153400185451ff50096497853b1231002e49b837111f1000e31080030b9200162a485248007000c2208fff200a0d8c80280030882188c7069019000a0aac32689ea800b1d942204003800a410402582ab085a045c001802d0abe158c3338fe916424014093911b0182002c81f84bb1d0609740218f1b004a091a025c1930009002e12780030aba2dc45948b7916f62b142b3846f1229001600585630cce012c2de800307d209b411586150c3618842ae8689000a40141a881fd0c42000c1f486f9022e1854028810b07fe011c0b883bd078e000c1f4903109f9042e30d862109f2422c12d80eb91ee0dc449840518b86188c2de8efd1af20184023823104b61e0a025c00307d2188437c81170c4637e415580030aba09443bc893707da2432005c00307d2186c310855d0b7a157c2b186150cce012c0ce826d0d1208ac7ac8fe90ac210b4094870f000600b400580510d0e1a8418a8117052e07f42e18fa1164645f407582b70776042c56a42978b8616f456f8d78833b012c3118df9052d012e33385cb0c460d9c1f585c30c42172c311855d0abe158c7ac8fe9033a0b6c16c879900950fae2e5862306ce045c00183e90aba157c6fc83730d8241ec2cd8c9507d62dea1b1c0f5022a14e41b1425d84ba1c5a002c42d022e000c58c8b17000a2b2a216c003085610b45b8419d83fa0eec15b819c8ac3417c74f4005800a2a5a27ec55f124629bc7ae419d822e000c5ab8ad5206e2bf20c9c61b0c42188c30a81931345045e30d86210c46185408b819d0a2e))) (q (ReplayFast.packedGroup 6 0x16cc09f852d003a01ac09885bf047a3c6411541758006009403e827f0a5e05d411181ed086e147c0cb82471e2e002c10982010c163ecc70642138ab219c41094197848e0ae42ba819720f613541008e41056e44ac37b422384fe19c41c681ad0846091c78b800b0ab20804109c927126223b447f86310c8e129c3be90fc840318ac1b8824283df000c2178fb30f7906d671a88bb0bf906b6211838d077644ac12382b90aea092c0cb907b0e8a135472088e0832f19c4493893111b223b449b8647094e0ce20bac52f0112474c09f874d02621a0c0ba818322e23bd4316892107063c044514183926223b429f850082eb0ef41e080c90a3e041209fc5ed1c6a47b43c741318e9e1d343688683015224c446c8f3511d903263558009080a1c74064412b927a210449b41119f6e23da06fc6ab001240d4064c3ef0d1a16b203ec00300fa12c43298f5f01be083c08880c905c20e143fc40c981f603a4768813100ca3de406483b30b3e15b426c83868223037c03e8653096214b426880e90192122c1de81b4819303a406440df81be03de1c28db281bf000c03e8f5f0ca6009407b81a501be03f631d91b301fe3b5206fc0f7034a01f47af802501be03ec76a873900d601947bc80bf0256150416c8003077a0f0425980fd224e20fc81a83cf0c8103f61c2846481bf01f425880250a5a16fc2e280de81ef000c2f6807d1ebe0474329850709620094079863b05c246cc27a834705fa0e141b787f113f103ce074823081bf000c07985090f8e037c303818280fb07c403e80f7041e044476883b301fa14fc1c3837114f903f607e851f095a06b408283bc8223009403e820f01ee07c40888175027e14fc1c389e506ea29f20bac0031baa3ec40d880091f4203ca088c07d01ee07c44028111027f167c7bc91c906a61cda088c1f1100a03f6128876a81ef07c4064c385131501f601281f101ee044407e80c90a3e01f408291e280fb000c08283a1223e0ef42b6807d0ae2080437440c99baa094430e83350d7204fc0648009059a181c81a80a481fb044407b802501fa05d46d9837f0edd05d605f853f070a132a0a6c5ed074243f48f68a0c822303dc01281f1046203f428f802d020b000c1848fb305d903f62288dd5096e03cc28487c71f42181c24684890306436443840f7804a03f407b8105050a02fc29e877e820b018c05f40f783e209741c2897112ee25fc109853b01ee36da07ec1f101fa09443b586b900c60a7a07ec1f1053103de65184c51b4902fe2cf91c9100d02662a08eba8113222c44a8897110618b48e98744804b000c01290530b3214bc7af80890cba195c347832901ee07c4032827f067e108c05f809922563ce4088851f02ea1e34192830b0506102415185eb08260ffc0f740998136026408240bf80060e3430591a303d9026604d85990e9a03f43418ef5029a002a044c003004a414c7af865d0cae1a3c05f827f0132065c044835f044600b204cc0030cba195c194868f0b3214bc04d809906be0a843a680fd0d063bd414d85a50015088e1de81658f2a05943ea8679196102fe00180250cba195c34790531ebe02fc0cb808901563da4370879503ee1f520cbc0030cae088a05fc003004a197432b832900ca414c7af825b05ae147c6f28f790f1a089c37091e307421efc0cb88050a7e150415a80be85af009412d90531ebe0ef416b82cd0dc10b5e12886e0859b1e543ea867903720f6a14dc14d1ff9096e001865d0cae1a3c111c2e103fb147c24541ef9eba24f41bb88a6838338ec65f41b581e63e8401841ad8f7e3e8414d412f8a8214fc50040ab88a23754246883f096e171c05540bf9476125452b407383721f52018c03100e607140dc81cd184101ce01881b51a12070461b4031806201cc2b78d0080e706b40db8c22806306d46a040258a5e009401886670cae108c05f8f93087a07bc00186671ebe195c7c9843d044609fc32e8fa7084604bc1c6807322560b5a097c12f07fe16640fe8eef06c507f684483ff0b320cf404d85a5048e0dcc15c800b05460b8c89481fc8447108c07481ef882a0cb413785af029b3c0412340bf8062108c33381f104fe02fc8958073225611440f8814d065a3834185826f0c4a1f7c1f38247087a104c78085ae829b16641c881fd0bf604143a886fb235e0dca082c5991c663964323892d0b4a0b3205fc03103e209fc05f8423071a199c16b40bf8006026c21186570cce19742cc852f020a147c0ba81030f1a02fc196830b042e17ac21e841f0b4a0b343238e330016465c07e40bf8006040c04d8599017e096c34f83130b4e10643fa41058136108c33385990f7a096c2d282cd0c8e38cc0f78372817f026c1c8837301720b9c46488ff0c5e38f2039c2b70dbe0532018c003004a166432e8657017e11440188f931ebe3e9c6e88eef07fe03fc082817d077a020c246860300e609fc1af836280e701cc2b6410588a237841878104806302fc01286570cba088c13f8031011237541af802d077a0cd43ca81650a7e16c4483435f8eb60e5444242cd920e247c49891d9125500c600184510cce16642978de109160bb428f878d061e474c20383e707fe104c7ae889111d2235449d80311279088e00180bf004a195c333865d01e6147c044878d06b615b41e1812a8113000c081911f02fa0224041820d907e) (q (ReplayFast.packedGroup 6 0x32fa12dc4b109a2373a121c2431475094600585568497076c78c4243870a241a11ac6530c7212a40374231899a1372107c20f1185048e18581228337068c0cd911c84571d3c798422789ee12242ff91b88447304c7d08baa82cb151400540738f2a01cc0b2421b874e474401142139b2e362c2628c9a82470884091420f86e222ca0ffc38310f9028e15480a28017152400541fd81b63792001c0030ff907be0018e948363000c3c641a78006477a0cbc0031f65060e00182c0815f000c057414d800608d2099c00303fd014e00180528263000c15f412580063e9a08dc003233d046600191268223000c17041038006040a082c003064103fe0018e148193000c07f409b80061f9a04cc0031d7101be001862680db0edc10c8e2f1de6292a031c5d522fd00ce78d8316804b17b42f98a868017002c29c90970a0e14bc00580250a7200cc13f909707d2018c036890d126223fc4a08647072a38d43a886ed0d920b0c48d912b0912230c04e827a80db01bc036873f1b96026404d80c901fb1e4c33b40c986e2044204cc4512256121c2ff80c91cb202261cf8fc880df0dc447a4063800614bc13f909707d20d7c031802d08ce114404c8489090e3bac28f90e31f6217fc30182ab00d201bc7c581b101c241c41f787950faa069c34086750d560984346849a80c7026c15087510e9a1bb4341806300da243448d82c3128101b607e8fa480c7241449282c3122100ce0058539212e141c01283e90a5e09fc031890d126225043698423000617b432388950a7e0e8433d87510dda1b2437d82c3123611442448487013a16ec2ff8603127a0fcc019910d05ce15cc49b82bd115615fc10d826b1ad5018e29c800b004a09fc84b8507084607f403183550a5e474c3c9806d070e022471a8105026101b607e852f23a601b43c98f4e81fb17542f0890a80db474c297890511c6249444585e10c9205d407e806d0261018e00183550a5e018c31d828300da060c313813f0c86474c07e8387011238d429f874d123e1ddc48340fd8e9218b41c188a2817f10c4285873d1f09028e76186408133425c2288dd5223e0b943e54025804a002c29c90970a0e07c4370800b0a72425c28381f1004a04ac118806d9e3213fc28f817907fa028c082401b8036008422a835680c7046408d801f032d0096005838503ee02640f78539212e36cc28380bf004a28ac53e816b0a7e3422012d0970a0e069403184b91dd6438c0368fb10266009205fc1a5223e0fec2298d7f048d02660fb838500160d5429c90971b66141c1d08099070e29f46a68d4b1a8e191c274867b0ea61ad40e9809d08da122452f40998a72002c84b8507034a026425c8eeb0a3e438c036806f099e04cc06f409980160e1429c8db3212e141c07e80630006002c1c285391b66425c28380fd074207dc0d28125013235041ad878d017d0496290800b212e12243e58fa1015a0f042b640fd800606941f4905301fa18ec18481830c4e1e34328814d07021d4438c86f3024a29a44cf8a7b09fe15ec53c40639baa14b422b910500d2025c031876a840311445f341ef834a135c8298f5f077a07bc12882cc83df447c7be819780da0fd20c1c0030c3a438c195866c82eb0ecc45d416f8c1e042a09fc5e30bc2227a09bcfe102dd04ae1c29110801714e400540c986e223ea054c121095a3332052c7c1180900c61cc8dda804b1aac0048fa10d720b3430380df04e20292005c0a90016242c4a08925006209fa005c0a904fe009400590531ebe02a429780c9084604ac47f821306da24dc2ba88aa825704ac39f8dcb21fa0dc446e40c9a0a63d7c29791d3011204fc3a686830256243449888ed030614fc09083bd078233d467680c908b63df40bd848f176d04ae8b88ef50c5a24841c18575114503f6829811b023240a403280170972375405b800881ef03dc61981b70366306a07bcf051a9902a6054820f0152002c8298f5f03e23b441c2898b14fa07dc29f88b4815303dc00590531ebe07c41c280a9077a3a2c01681f71a820dbc29f8a248153009400590531ebe02a41c281f101fa04ac5348a3b029a1d441c08719133e15d478c8a790de20b3a095c5ed0c8e14fc33b87510de6049629f81f7074235043898ccd1a9a0f0416482cb024213a427b89ff024a280a07ed0531ebe07c44ae897712d643f43a887190702122c1678949042e15d479e89828153414c7af81f1023604648148065002e12e46ea80b7001208c203ec451227d002e03e827f0016242c4a089250063458439f8dcb11d60e6c2578371070d002e001802500fa09fc29785ed006212c428386531ebe0ffc08e819701fa10dc054863b082a46cc27a83210c1615e4117812b0e9a1a0c77a800a815317b409b80a90e7e372c0ba90fd035b0e5446e417591760dfc46340fd80060474329808923a603f42f68174832f047432984b10bda0e340cb81e51b9e11146e885bf026e13b43c0874511c6238446f8e4111cd065e001838d0bda02241de82e102eb04dc054873f1b96397c11788bb116e238209bc8d90fe623b2018c02500fa09fc2978175035a00c421b81970c7604dc0f7908b06a218647064137800618743fe8fb08063022419a84ad026e00c46ea852d00ca3afa0d6c0030c3e08040d6863b0f7a196c3fe42018006187c1c681b101120cd409c8137077a) (ReplayFast.packedGroup 6 0xe0c49b863706ee0d1c1eb81f5058504c613c82090b320a3a061c279041216640618f3306da23cc1bd82c11199030e061836d11f60dec16088d48187030c3a886fb0e3e0db4104859b0bda38c424986c904f20aec1bd8171041e04c412088f2826302cc244883f07fe161c119821911f22324157828302610aee06187510df60db432282090b36156c2be82bb0bda38c424982790b32176447082f5041e1c8c225836d1c42237217ac0b311ba239c41f851504310aee2f680c30ea21bec718849304f20e6c1cf820f22562382061c27921fa0aec10782f5072a238406188dc85eb09e410485991cb20a3e1c1828e857717b4104859904f20e7c87e822f1e662382147c91b1e6624f213cc375041e0e7c14782f50bda19c413c875106d509e613c85d905d21b2437d82bb1c6211a42378b490e5d0dd61ba81ff1dda1d4437d82e91cce0e0c48643778ca627ca1bac241051e091a1b9c38d074207fc0f988dc8413176417482090e52372c1b5d0fd06c70e0c476435d8982067c7c2435781e2160a19fc4b900250cf64528f1711a10cae47b832b036a24c41bb88a4865723dc1b588d0836b03ac779838d06561d440da43399cc20322195c6fb0e3203ac27f892b0ba63bcc1c688e5065624c431587450672018c2b4845904850ce627f892b1e3218ec2cc859b125a180432890ed0b22044408183e3065b05ec009432b81d63c647d78ef2865343f447240fd8bda03f2043c4a9026e3fc404343218a96002a007c00f0d0d0bde09c838b1e363e52177c17b00ad0b96081857085b3473451a42c38a260942160c309057b18ec13842af87fe425c3fb858083ff224c44a81ff0e7e372c1578896856f15242a6854504a10abe87e888283ff1a6c0ff802d0c76221c8b0888b061237ac255888900de0abc3288890855f3bcc1c684ff111e3c64157859b11250abe18488971cb2140c3a8888d0e3208d42b58217059d04068778fcd0e8212ac037808b0023004408042ad80220ada061c01101850946008825084b7004412d421b8022086a005c0110015059600881648037004400d42918022108a146c0110a3509ce00883b884830044227417d80220bba08bc0110b19035600882728193004408b40a38022134204fc01123b9025e00884bc81270044245408580220ab2038c01108f5016e008847880b3004420440578022101a02ac0110905011e008828c8087004417b404180220f82011c01107b1005600883788027008c008c041008e004424487e1002a035402b805500b2016c02181f10f561e9c3da87b70026390c15f874d0d0614e48b8862d0f51010e02080470022122406a80150f661f84120401180e2004400a8055008e010402d80430f3e024c6f484a2808701c400a87b50026015c02c805500b61edc25187a31bd61ea431682af0f41004e00a82d88023010c06a8013002201c40be835d002a1ecc042838d00aa016402d809709461e8c6f5858b079a046406485d70dae1ea43d682f9014614d416140718086035402a805b02ee01c414884b10a86375c25140858086015c02a91248087152402a805b2262128a00ac01505821d7402a8011012e37ac36b855505c9005606a80470582162c3ae8041219a010c04284fb002a016c190884f10aa208c1e681191bd6212c3ed83f5107a0ed4299855501ee0af4261809f10a50c8602382c10eba021406a80430a7e20ac6f588490a660c842a587ef1b5e13ac67b4321810a011c020804301ee1f5c27284e7036e305a160c08500ae0154009801100b6025c25183210582155c172853902290c965db81bb17190c860238043010a13ec0d283208583015c02a90a4810b069402b8055040e02140088055012e015c00987e1048620ac29f82e50a2e0452042c0850a9e1d72042c1a50582004402a809700b6128c06a81a50086010400487e1002600440be83550a2e1b5c33782e5010a0e1c24a883a8643021441d853d10a90c5e0e38cb880a7014c706431388a21242172c59f01a90b860d98c2c85b3035429b87a285af17b436242cd99f206ec62942c38c5a396a06ac0d50f2d0a9674182a481ab1e44166879d05861d641d091c70e9a1a0c1bf87690ea61ad43a886fb00aa015c10385ed0baa011c00980110082010c3df800902fa0d7486a878307061d7c7dc87871dea14bc3b680410086035401883d30cfe18343349144859b0b0c3ac879d0a7e15043c1877b05221d742a18dd885870b341bf876906e21dcc78c82c2859b0dc40bb877285870e0c3af42c180ae015410340338a1e18e404c80330b09021e7ca8f0b09b613e431e8086820304041d7817c857f1b6440042bd985e06dc0d98c148573335c6b884e71add0ade31d840900dd0ad620b8e56842b0a2c10a42ab934e1072150c0b9054106c67c181b085430a8422988fe8543114c1bf8371119109ee2a085f9014209ea087c3030c92043a0d7c0f7097e350c62481af19d904de27d86130952195476f40cf874227ea061c0b3076e033c7f081370822030a114d1310451036e06d873a853f010c09a801d09790a6e07d81d71e050a665238a4112d628c44db864508fd0a5e4b98297130901360268eb5098a1aca114c4e10a4d03266f5825c806703240198ed50c31041611486370af23fcc30c81050e0d04e6064813884f711dc3798f2c84e3194c092426b8bae)))) (q (q (ReplayFast.packedGroup 6 0x371c2928557235a18741248597056a0aec09482ff024209fc1a0853f1d2212ba15dc8e711da238c74d88de856b464448f42b19fc21aa2157cdd104450a9e7f090ef0025094e66b83d3079e332c1298cda852f1084224428f92f20a5c4b6427ba276251213cc71103fd098629b853505b109061689070845f166c396422d91b208b446d88d71bd6233c02788ca845b232c00388d683af3d7c0eb82c284472434003894083df19cc39a40ab9ba202aa043c0871a7d005600a82ee833b034c0ce41e583c61d2a0e0c149030e44ca0a6c0e7029906ae5f98b8903922eaa0d4c2c70e6105d62938fcd0c3a026a0aec0d70e75054e06b81dd198505461a98206826f06fc1ab41319bb204da007c2eb05d2003a087c3270a21041e0a4802908622a0a068c0d11ef5041607d81e31da903f60f18f1a81c306ac0ff40c1993631ac0de8c608123326c62d81c9180d021e0d0917680ff01fc04381b3036e088a043c7bf1f422fca03fcd4119822f240e48fa1185901d616390ce80c71f3c019c033038606fc6094033984607246584007800e00cc061806300ea01fc09887510e9a1bb438f86db0d0645840438653096202442978dc7221203e42e685c5014623fc0b485071ebe0c041d481e303ae079410782c305ba10e48e140918962194c2eb833308c224dc1f485131f2604141ff85990b4a160449e40878e9a1a0c3a886fb0de6018c03a807f089a17bc09885d70c1245842cc89310a761ebc239893d07fe19440a982b71dce1714107852902d205dc476810f11fd018e03a800700fe04c449380c30ea21bec031891f0a76021c0d440638bae17bc3a886fb0c1a0b8c03185990e9a1a0c3798671089a194c25885130a0e0ffc84b8475020a02744908ef50b72462429782b11246025c058820e80eb001c03f813103fe01d40488541018203840ba88e281c311342f787510de611cc1ff8506818301fc0ff809100ea001c06080e101fa24f401880c311561d442f2871f055e141a07ec091009f013c8b040e18bae0384298862d1c8239cc49a40e1926e24f48ea80c28183024403a865303fe01fc0988541089a17bc13d820f0c02054c3a3875122c237bc4764091800e00ce098803300fd01d603a81fe810f001c03f844d0bde04c4043407580fe0034003844d026200cc13d820f012201d44984091826201fc0038033089a17bc07e80878ea21d3437986fb0d0611cc031916107fe16643f1834c8067175c4a289291c8245840e08531070624e43a38599115a1bb42da8574801b150429e8932800f14e4003800d05e6478a006c0070a2e01fc00680870ca600ca043c1ff0c7224cc770853d0f12040478d865111de0a9c49f400d8a2e1b8a003c0070a2e14e4043400780fe04c400680071262390c3d78751127a1bec32881530c0206a203ac44d1c861ebc13d8751045a24f2006c07f0a76150482c832b02ee07fa003c07f0a2e12ec22685ef0262175c0ae86430ca21c9416b80e10ea21d3c37686f30df61b44239847700c600fc062842904c214e4371800707d23a0c0608463029e01d40f7807f0bde04c43d7840111d20b9c1cd87f106860c1c182800c800f175c098807f02ba190c16b844d0bde1c943a886f308ee1bec03184730dda1d5432880e10a2e14e43c486e3020e0fa4231807504c2031403f813103de1ebc474803105ce0244003869302423e341a581f902a107be2cc892d0b360dfc018833d125505760ae832b095604441bf88d082bb145c31c8e430ea21bec03185990cda0adc04c878902ba0c8c0f7422d8fca083a043c4ab0ca6371c0518086835346dc107416f8352048429e840302dd07062eb81c122c108668c580e4841300c445141df8a860c8203fc07f123506b68d6801520b101fe03f891c82e300c4061837f11421d344668f170d063bd448a4131892a2474384849500ff013c8b0891101861d4438c837f119a00c445084ab0a72145c37183e900fe13fc08889150ca218ac7da8916809f1cfc3418dcb009d030e87e80c311ba0dc447640c3a1fa0d540b880c3035a083a061d0fd06aa05c42f6839f05ce08bc06188e1056a3ccc20b88e70b3208b446f912911c5030e87e835502e2138c77681ff02623d7c884851303be002a027d0fd0e56030c027820f22a6175c46f404fa1fa013c1aa8171035b06b432288e9048207fc7768eef11c106b62f68e33071a07cc8e941718bda1e4c1b98e32809f43f40d6804f03fe3bb4470404f8bda05c40d6804f072a030c39586ef21fa08bc470850711be0ffc2078e67236e113423a82e3041e02740588127012e0a340b241ad82e243f410c4171a1fa17b40758647035a38ca061c5ed092608240b880eb0c8e390c719915b072a0d7c061820e82e343f40b88219835a3bbc2f6822e82e343f40b890fd11c1082687e85ed041207fc1d08eed23da239447085ed03fe0e84777822e841343f42f681770fd61e4c6e888e102e3125446f413186ca0ca2018c383006207fc148836d11fd030e89588f28063030c0188383126100c61c183a10bda47b41b1836d02420dec3a986b50e9e1bfc36885d905d2191c29f82d7034a08242cc88d911fe0a0c77c816900620f441a187f10466183c27882d302621fb448d413186860e0c2bf893c81870ba41048599018607fc1d081310b3639643aa86850bda1d4437d8e310926) (q (ReplayFast.packedGroup 6 0x19a438684dd0582065c291813104a2022c04a84c68117010c7d080f30d3a03dc05281a10982022c116413186a609b43ba82fb053a060a044c65b0cc20d4c15b8763020604c40c482c1028a02240cb41899bc20a9a098c2b70ec6380c13983531bfe3de415184c68113189425c84b71cc20854009400d863a003448e407f87ca12e40c4406599ca339c032807f031a45a40d18baa80ff01940448ce70aa604c40068deb063a2472032c08919ce069466081b71826019423e91ac80cb01fc6728cc10332339c0448ce10aae117428680648113339467382a905320222154cce519ce069462d82a900e601fc66090ef036e304c15781fd093e0c341fa8cde855f33942ab830d191a337a154cc5b19ca0aa467281a118b50aa6673855319c61304494853f0036247a044c089205e439c31d81748113339467381a500e633040af81b71826155c13f80890a7e0ad214cc18d21ce0a620c6c03319623e840c68baa853301fc0cc8cc0852b0adc690428f931a048450b42819a3e32940c28bfe849317b471b860882af055c08d421f8492087a0d3c30b034d094e4978253126509f604983bd00e507be253863103dd033e19886b10726033a0e2ceb3038a30fc2388d8c845f19141174271870200c212dc925000e0b62129c0311149082638d8be91af5043e003810e83af0824492410f921e00c444f40e98c8e14ec16b4069a12e0fd421f80690f950196487853f0485006e00d85490a9e15546ec90ef04a6019412d408b86fe249a032c01b0a9215542a78137011612c48848653014603a43c580648037006c15b81d701f1006e04584b10ca63d7c161829b02aa3c0c00d8017055a043c116837f1281094e2588f7709f642fc128408b9ebe022c15b825a811712c41298dc71bb24424045800711e2194c05180b88117094c07c8dc7011643bc074863b00b209c2129c1df03ae14e429784b11baa094c00382af11be243c16c839b0f75094e12980e884b7376407c829b1f220c7c39c42538ca6096a118c23120b109261a383d10789064e0c98063062e309a0b3c4ad02cd087e1e283c71a69087618486ba841706fc0e18c1c840b30ec0dd8cdc80a71964334805284070c2c10f418988ae004a0a8ca0f070a239a09bc00b1b8d0226041824909f501b61c78137071a385c04488ef073207fc1028137071e054403681619286001c4874137826e0e3a0a8c20f01120e5c477413782c21fa40a8412b825607fa03cc16100f103c609391b88077153401d406581d208b201dc2030076056c0b180f10aaa01945fc8155176a3004218813680cb155401d816902b601940ff818904161cec5c1420b82b606245ce843102aa082c0b4803b0b4211bc10e863481e32ff45cf818903fd00ee12981bf007615545fd403b8a9a058c0ad8253037a06fc07881bb007605a40b0806b174630042d08bff17d62e345f984c1206a2f7c12f80d320f9094e2a6815502b6058c09d8b8f17662ed47b084c10d4e1b2c2aa85a31761087629986f484172ed40c48b8e838b11bc2358c3c806700cc0e581cd038a302a0edc1cd039630720d8c46708360afa0b8cc25039232da087c0e9134e42b402a91010a56010c229407981d2054202ecd990392310202bc16104f90136049916900870a8c45e86bf0d86010c04981791bc20adc32f86650cb2154c2a785130a2e1464877906701921af419b822d1f0e121c1bf82228087017414088bd0546010c842836106ce076c15b870d134e43bc1fb84db032e199c32d80790d861afc14a80d7091a07d40b4838d055217441aa80571b8e1384105859722fa01341c381710db2043c094877e82e30a1475e8129070a05c2094cebd04f2098418e404d89b61c5420682d904860a64323862d009a1d24130890280bb01e4128404380f20174021825080bb0a8c7f08ef300ba3bf2021c12903b6010a094c2a305023e5c78c836700bb102c137861880870adc36180431e320bb43a090e680870a0415188bd0d7e0adc021805d0f7201e43618dc7045a0e144eb81e70e29017615188bd0d7e01e43618281056e010c3dc8337071a07d410b80930a4a43bc6e3805702d2466c30e8fb104aa08744d385991e46017404e812904f20dfc15b8db304a60a3c85a871513fd04a6094837f1b66094c3238e350ea61ad40d8822186fa07fa0d8c22103a1010e19b82dd04de195c0d882c72336010a16ecfb10c323c348cd8366851f0884129c37d1261088629f8a1712a60d240908c5883cf279c4f7853f12a904a609489ed06fa2502094d19706fe27a2079c0f303fd043e29d853d051d01e62aa8079021e1b0c7d8800b0a49043e15188bd050242141b381970d86088400582a3117a0a0484284f3021e1af435f807906ce0d8403082dd0cc2196c1c682170d860cdc2058353045a29b4885802109463b041fb849109b6079c15d81ff0252094c09082e786fe24c216ed08505020d9c1b080611ebd01e61518281117a09bc22385af0ca206c4312836702ee22f4151826f088e0a042d786510d8606c4312836700f20886110805680f322f4151826f088e0a042d78651036218941b086bf066e102c3ab807901620f020d8c26f022206c212bc25f04ae356202bcde100ae147c877419b83361a72052cc050c66300c0d980a4858f199422184da85830d6c0494129845a07fc041852f068e) (ReplayFast.packedGroup 6 0x77405981f31baa185c30e800301ca326c68d8d5d1a82098c0bf831b02d9039636e80e50ff60eac40540e58dba0ec41d1881e80c300dc0f480e3006e00f46e882b300c2096414d82d11a52356c1ea8d5881c712b419a8dd4816f414c07e814680af02dc02b40c7828204f464740c584c204a4061ca470a6629d205cc26f0fb102de144845f08b22ec2058c0071155027e010821e8123006c75e408b8116001c4b5898d12fe18e428b84951c861ebc3a889870df61944048826a8117001c4b8405d80ba3392043ccf9011633ea015c73312d5008e00d81f0800f021c1bf838506e208b414180071e323bf427f91c102d205e41c681ff00461874321809f016239bc3a8874f0e9a1d4c38c871f0df61b4437f86830d6a00ac32883c10186176c77a80b70a5e02e447490b502420f441e98dd70682245c49d860f05a603a205ccf1902f2008c30e8169238207fc29f80b9018a42d40e8809d018e2384228860311d6166c12440c7a38a3b42062d1bd0be614bc0ff853f07a6375c11789191da238a4281840300a2048411b859d0549030e003837f010e0e141168f1902f2008c328861d013e47040ff80b11cde1d3c37f853f0c8605a427f8151126a42d409085f303ea0f443f881651bae183c78e8914817307e408f81ce816f47040ff853f1e3205e40118643071a05a40fd90b503a2031c06282d71da100ae01587848163001c1bf8385045a0dc414182bd036a24ba003c383070a021c456801b114a191c003852f0a720a4409f88a303fe18b41d09172800f0e141c1808700362294456827303fe39bc3a68683115a001c0eb9161113d021e1c28030809f1d9c1058170809715640f740079152227c6f580068063021c4a082230096021c4a280c30ea21bec369910d041e180c4868719006222ac05b8deb07ba249c39989368097021c11189451282030c3a786d10ea21b2401888ab009e0adc2cc8dd901d602dc78b89370b3624f432885ff0b2608cc025820f048a23b44e780b0816f02e402740b1812e07fa043c371009f013c04388fc809f240447e88ff11e237ac02788f4810f001c04340a784f624a2051ced723323b52044ca7d1da2262c4e28a5f01122a1a00fc3b71daa3b5c0ab80af024e226425a8017003e194c1a98a6d0cc6093483480a31ba202da051c28705b6180c20d84f8813f09fc6f581608123166403f408b897e33b2044c2390bee05ba043ca19070a23c203fc0210cd9018e0318cf70fde33ea031c0631b7613ac6d740638fde3c2202fc24b1de501661478a7e80af33cc19d8cea808b0724170402f94560c0c509402386120ce2010c02100ae0d3c1a886690036002c01181f10aae045c01780570cd2008400580230cc2196c02c81a7012d008e01186690cc2196c02b80210016016400d834f06a2199c02f8f17008a045c8aa80ff00c6022412d83bd019e00b4006821280fb0cfc15640639e32432c021405f8cd2198432d80570042002c02c801b00060d3c1a88045022e04ac13e810303fa045413e80f70d3a029426080f2808b19a40108250804719a402b8021069e008c73a8250805f088c08783831151008e334805700420d3c01182f901ce0942011c66900ae0084005835102fa04c404b91f300ae0d443338f170cd2198432d80210016016401182cb1de6033c02240238262015c1a8817d05e2199c78b82e30cd2198432d80210016016400d90ef0aae124c162802f0046005478c405981320c8c26e404581fe42c404383fb0116096a017c6610cb6015c00d80030cd20084005835109921b8c07f814d005e01146a7825b23a6022c0a580a7035d01160c1800c805f1dfc13f82850a7a353a011c0cf04ba45e412787510df6008c4b083711315008e51e860c8043015c1a7865b0cd2199c010845108aa115c0518059096212ac04f807f0aaa00bc01180e323620be43828296805f008432d8057014601fc2918457008a11448b285bf06a2198408d809314460ef40678063128d008603e81450a9a198432d805706a20d3c7cc812501320084022811b0cd2199c6ff823b01ca269c04d80d701ba14a43548ef307ea017c017806d04fe022c0eb402f805e0e846d9840d04c2076c38a402f811602440d582d9033e00ba02fc25d04f202c41cd805f1b2902c64ad89591da203b415c407d828a1534330865b00ae0d441a78f99024a026400e8019004201140fa8667077a03241458dff047603944d390990136035c1e0852900fa02c40b482cf0422085c11282db07f217a40ba818d02560624768812f09de0684096418d850a36cc13081b0831342d4121871503070e1475e417583fe09fc12986b7057505162a6814521de14a400a8246828b011402b83510cb6198433486671e2e15548d690ef0a52149404d8dff0476269c7ce801507be037435f84f7077a033c270808b038a0b6412d8a4d04c200ba022c54d008a14a40bb82470a9a025c098c65b00ae0d441a78f990132069a022c55500ae196c2a690ef012e00641568523013e11443308351069e3e640928099003a19a4333828d02ea0a5c022832e81e7094408b90cb032a096a045c08b01e636242608c9281e7131425f8c9881171ec46ca405f9932366c6728d99086a139c02f40138622004a044c18f05ca1af202bc2a1056e19843b1865b0206378415382730ec63b5c04480570cc2))) (q (ReplayFast.packedGroup 6 0x3d8401c815b220201140ce800f029e050c102866719f9003e22e8431019a424c34b86c7093a009c007406f98a206ec67a405580520004033802b01ba0b7c6ff87c9007213047b086a70d96155402a81bb0b46314202acf610d4e1b2c26085a319e9014619282df007330240dd8c60806b321c6b88d6d09821174028402980ce154c0008067005200d401c8f1b050100d615b80f900ce00040148bff00aa36dc06682b71b76117484986970d8e1a4c4d3803504521944033800100522ffc06690930d2e1b1c85689a7005636c4212807b0932314c2338153047e3d1c3e687dd05a20b547918ee6806b019c000802917fe36dc0668027215a269c015806f0932119c20f80350d66054c433823f1e8e1f3467c80c71b060b4481a82570d1501be212842b1b621c9c6d340558aaa019a01cc00100ce00ac0148cf9050206ec4338c52805342b44d3802b00aa3e840aa82cc8003019c03780290002154c2aa8025052a347c68e84310112343c06986071a46197432b86671a22053c12f8e830976130404d8c6a805300a40138c6b05be2f02000c0390002309a044c06f00ce155468e85531a3e0a54880813b02aa056c65c8c6b0982068405f408780363d22037c067056e05740158081056e013c00d82b7001b00ac006905900dd020615b8080801b44c4006406f84c244c4048802c80cf01bc033802b00160024040c52701f20cd2037c0670056002400d838a80cf006c040808700de00ac15b8557004a199406f80670e75021e040838b04a102060ef80da80a30524068403f80a200fc60981b7198100ce019819280e701cc3df4017802e029403b822c80ff14fc00d82e680ef068434e405f80be0136026823b2202056c176407583e200c2039c2770ee101be03981ed0055017602e81db18aa071c67d4061a36a11f40024051807e06e40e68c0c809702ac03f402d814e0984061402b800e0094025802d061200ac11a8deb011500ae4c6895d0c920e6c71a87510e3201444c1897700de261c0308599005501be2cd802a80c301bc016830900c23be2037c02d131a0f04779827112910186328863b02060c2403786010fc6442c1f1824506590146095802d09fe012e1108954809327fc1a489d680270c3c009404599b2343c0dd8c38800b12e4002403f8396011201ac0010fa100be0d280a8804b001c00d8a13004a262c0118940804b2a340d28a7d0c9e14fc1d98025138a3cbc3a686db006a28ac017804906b100d653e853f0c9e00944e28f2f0e9e1bfc1d98121034a00fc53884a709e200d407183c119cd00fe0288309004a069404c8deb0ca20222012ca7d0a7e0694012803f1456012c115403f928207dc53e853f1e6229f40128a71094e0ecc29f81210c9e1d3c3a986ff0d6a13c40e983ff013a00d43018312806b29f452f803508062a1a012c0510c7629f409081a5095600fc08889410ca207dc54380250d6e05a478c89a51486145c29c8deb011e1b8c17b808114be3b842018bae80a329f44f68f350a7e1b44115403594be2a34790874f0dfe19c453e81210a7a193c328805114e2018427883ff1cae2a0401a89ed06120262030ca5f151a3c843a786d114fa12940888f3513d901463288a7d0242297c29e81a50c9e12ec253806109e20ffc72b859715021564318805080c3262c53e8a5f0a7a29c42538ed10242193c1198075150e01845408a8d07663c842fc874f07e21b442828343068e1f72030c98b1da20e6453e8a7114be18c42ac898b1da20484253853d046601d4543864f00c20d1436786110ce22a3203ac4030bea042a030ced105fe27b431d82fd14e218c42b285590466262c53e8a5f0a7a129c090864f00a201841ff858f1c0213c4037870307c61b548469143068501865468ed105fe27b431d82fd131629f452f853d14e2129c09085f907e2141432890a700de04e42d383df056e021a028c98b0a7a129c76881210c9e171c30091cb151a3cbc1da80a10ce21d343a986110d6a0bf40ea816906d1012e4c58ed114e229f40288a5f0a7a012a028c98b1da20e941aa8a7d02422a3429f80e3077a339a025c6d1139e08cc37f81210c9e129c028804b09e22a1c54083ff0b2901264c5816b128100fe515836f128100f6498812111d9007e2898136802f30ac18c80a4800701dc79d81c08003005c0018037003e000c00080170176000c0008017035200dc168803f0791007e13380ae802f00dc0ee81e90006023404f4003800200dc001801703ba3d1a00bc03d006e34a400b81e9078e357200bc03d1a5200040018731017a356400b803d006e3b540244003807a00dc00181e91aba07741e38d288007000401b803f00c200f4694801f1aba00047b88bdd000634340c080e080c300f46948287007a007c6ae80370796028c6ad401f807a00dc1648d5900c234a41de83d51ab6007c1a780ae80c3000401b803f807e4592024c3d51ab500fe00b8f02800311440008dc703be00dc0008dd103c601847d08451016e00fc0248c9f0f9608046c78bf701ae01d40c88d46809300dc0008dd1010603ec242821b1f3e012203ac1ff075a1e6a024c061009200dc0008dd103c602cc03a83c8816701840008dd1010600dc07d81e3007a00fc6af848509020ac410d40498002374408280368007079401b400180c200dc0008049007a3f9c07181a503c6) (q (ReplayFast.packedGroup 5 0x1144007801f003200148778227054205dc0bd802701b202b47d080250056001c6f5815f07821af413f822d073a01fc39040198a9e0012003c665000b003c6f5800b04a244c46eb80210c4a3ec401780051efa09d408b4005801e002c128913108a243bc00f800500e200540158061095a0ef40014005801e002c8988451003e001403a86a8800b0064035802f001e002c6eb80211f62166430e845104a200142508493226243bc012801f1bd6011c0bb80c9005600cc3ee8225010a427c10e87d91062090400383a1005a018c3bf40078d5a00ac032863f000e0162019c5e7079a3ff2017c00f0016375c0108fb11bd60944898845121de47cc00f82a1205200540bb81670942045c13480b8804f1f2c02080f10169003e2aa800f054200c40118001223e1aa4228802701ae020c3e5807d134e421a013c00f003600c40118001223e13dc24485ff0555003e007817703e63f7489881e10c2e18740ef85470095003e2a68001004e001c6f5916921ce11448778dd71bb242f403480330aaa00bc01080570092003a013c5130a8e43bc01340338002005406a8deb0036009c18490e70aaa1534010805f1bae08f47d88225041a179c08c81d8805f04747af802f007a00ac019854d226100be08e8f5f1bd6008c015802f006a29a40908a04805f04747af8023005600040fb837d03ce279c01789ca806b37ac0118001006a40a408e8f5f006e0df40f34037800245a403c8c8f009214cc2a6812c806b37ac011802b023a3d7c08480350242272a01aca690212279a019c1f1005305dc01840278aa2058c7ce8226801f322c26d820905b1003688e8629036606dc5c24003807e01ca000c067056e05740338555056e154c0158001000606fc0e18081009e306460d8431001a138c30986530b0a043404d8c02801b0adc006800380ce021c014800100ce00ac01b800300663e840078027008a00d403681bd19ba336412f80cb0076030407782b700721d84260907c8077219c0334035800601146b48ce7005600040198fa1001e00dc014806710ce08fc01a80c11aea1d841ae825f0d42041c01d40458056000400180331f42003c01480672202056c06080350ec23d84352869509be00e40de803b8aaa364a01cc55519e900d62a68066804f00ac000800300663e840078067030a219c060400f976e06f45f940038052000403390ad001e3e8406b8867047e40d4103803b0316009c01a8293000602c418a8043054100d615b85550069009e64783cf190d003e00080670056003c0c3818b00a1003e033854d006e00a400080670056013c2aa8055064a01bc066845d21261a4c34b86c70d46) (ReplayFast.packedGroup 4 0x12800700120a8431d80010a72145c1184001800e000c004801b000a0adc000916921ce00c412a90b7077a033c00640098006001c4d3800b0002001410c800902f6006c15b80210aa643bc009841907ea0004873916904aa42dc706800f018a09840d087151d6a28c2007c2bf00c6295c1c489d8801b00ac02e80c504c9002e0038001000614e43a085170f1206b431c86e3020243bc2df919b07ee195c1128f7e8013001c0018005021e088c1bf804d0459000e00d80250006001400380011ee237dc0048043021e000c0038001000a07f412880831ee20adc00090ef0d7a00440298fbc801300147b88031236a03d415b86bc800f008c00380930061000e00e802b056e000c00780090016145c0af400b8016003c0128005014a01dc087400b801e0024877800b002a145c0af80210246005a005c009034a00c400680188007003c00282510016000a006c07702e60292001d0ef001200840018179002a007c09182031cea19ac04a800d03360a4c058401f802e462c0894003a0c6000a00ec00f000e07aa00cc009034a1aa40188195026603d402d400f856e00641288159053e003a00cc1df001e025c00e8005231604d2007c4ad0001001e0118028800b001415b9130800b001c00285451bae18940294007856e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23159 : (runProg 6 (evenMask 217) (s23159,get4 s23159 0) p23159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s23159 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4354 u91 91) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z780 u48 48),(R Z5455 u91 91),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1776,(R Z6878 u111 111),Z1776,Z1776⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z208 65),(R Z4735 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1058 117),(R (R Z5858 u120 120) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2010,Z7084,Z2010,Z2010⟩,Z3325⟩,⟨⟨(R u65 Z430 65),(R (R Z4825 u78 78) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z6266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2240 u111 111),Z7298,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3721⟩,⟨⟨Z654,Z5042,Z654,Z654⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z6702 u111 111),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2634,Z7723,Z2634,Z2634⟩,(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4474 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,(R Z5549 u126 126),Z895,Z895⟩,⟨Z1817,Z6917,Z1817,Z1817⟩,(R u121 Z2942 121)⟩,⟨⟨Z301,(R Z4757 u78 78),Z301,Z301⟩,⟨Z1121,Z5994,Z1121,Z1121⟩,⟨(R u112 Z2065 112),Z7159,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3413⟩,⟨⟨Z512,(R Z4862 u78 78),Z512,Z512⟩,⟨Z1316,Z6350,Z1316,Z1316⟩,⟨(R u109 Z2330 109),(R Z7392 u111 111),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3794⟩,⟨⟨(R u30 Z671 30),(R Z5182 u127 127),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u32 Z1563 32),Z6744,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2678,(R Z7800 u111 111),Z2678,Z2678⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4576 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z947,(R (R Z5700 u102 102) u126 126),Z947,Z947⟩,⟨(R u68 Z1859 68),Z7005,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u4 Z335 4),(R (R Z4780 u78 78) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1157,Z6074,Z1157,Z1157⟩,⟨Z2149,Z7193,Z2149,Z2149⟩,Z3493⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1364,Z6458,Z1364,Z1364⟩,⟨Z2421,(R Z7458 u111 111),Z2421,Z2421⟩,Z3874⟩,⟨⟨Z719,(R Z5281 u120 120),Z719,Z719⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z6776 u111 111),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u117 Z2741 117),(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4695 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z989 4),(R (R Z5752 u126 126) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1945,(R Z7050 u111 111),Z1945,Z1945⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u68 Z373 68),(R (R Z4802 u78 78) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1181,Z6162,Z1181,Z1181⟩,⟨Z2188,Z7259,Z2188,Z2188⟩,Z3620⟩,⟨⟨(R u68 Z589 68),(R Z4975 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6614,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7634,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z3982 u78 78)⟩,⟨⟨Z739,(R Z5378 u120 120),Z739,Z739⟩,⟨(R u65 Z1698 65),Z6830,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2761 53),(R Z4240 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4362 u91 91) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z5476 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z6898 u111 111),Z1790,Z1790⟩,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z218 65),(R Z4740 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),(R (R Z5865 u120 120) u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2025 u111 111),Z7120,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3352⟩,⟨⟨Z459,(R (R Z4844 u78 78) u102 102),Z459,Z459⟩,⟨(R u121 Z1268 121),Z6294,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z7304 u111 111),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3727⟩,⟨⟨Z659,(R Z5050 u127 127),Z659,Z659⟩,⟨(R u30 Z1519 30),Z6722,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2645,Z7772,Z2645,Z2645⟩,(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4506 u102 102) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z908,(R Z5579 u126 126),Z908,Z908⟩,⟨(R u4 Z1828 4),Z6934,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2946⟩,⟨⟨Z315,(R (R Z4764 u78 78) u120 120),Z315,Z315⟩,⟨(R Z1126 u94 94),Z6010,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),Z7168,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3422⟩,⟨⟨Z518,(R (R Z4867 u78 78) u127 127),Z518,Z518⟩,⟨Z1329,Z6382,Z1329,Z1329⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z7420 u111 111),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3826⟩,⟨⟨Z707,(R (R Z5192 u126 126) u127 127),Z707,Z707⟩,⟨Z1567,Z6750,Z1567,Z1567⟩,⟨(R u124 Z2701 124),(R Z7812 u111 111),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z4084⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4588 u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z966,Z5708,Z966,Z966⟩,⟨Z1865,(R Z7013 u111 111),Z1865,Z1865⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z345 4),(R Z4785 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1163,Z6106,Z1163,Z1163⟩,⟨Z2160,Z7197,Z2160,Z2160⟩,Z3540⟩,⟨⟨(R u4 Z561 4),(R Z4919 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1395 32),(R Z6481 u111 111),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u128 (R u112 Z2494 112) 128),Z7472,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3880⟩,⟨⟨Z723,(R (R Z5323 u91 91) u120 120),Z723,Z723⟩,⟨(R u32 Z1611 32),Z6784,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u117 Z2747 117),(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4708 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1006 68),(R Z5759 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1981,Z7064,Z1981,Z1981⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z384,(R (R Z4808 u78 78) u91 91),Z384,Z384⟩,⟨(R u32 Z1197 32),Z6198,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2198,Z7266,Z2198,Z2198⟩,Z3647⟩,⟨⟨Z599,(R Z4993 u102 102),Z599,Z599⟩,⟨(R Z1499 u125 125),Z6634,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2581,(R Z7657 u111 111),Z2581,Z2581⟩,(R Z3988 u78 78)⟩,⟨⟨Z748,(R Z5404 u120 120),Z748,Z748⟩,⟨Z1712,Z6835,Z1712,Z1712⟩,Z2806,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4377,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R (R Z5502 u91 91) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,Z6906,Z1802,Z1802⟩,(R u57 Z2929 57)⟩,⟨⟨Z249,(R Z4746 u78 78),Z249,Z249⟩,⟨Z1088,Z5958,Z1088,Z1088⟩,⟨(R Z2029 u111 111),Z7126,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3373⟩,⟨⟨Z482,(R Z4849 u78 78),Z482,Z482⟩,⟨(R u121 Z1280 121),Z6314,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2273 112),(R Z7350 u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3763⟩,⟨⟨Z663,(R Z5072 u127 127),Z663,Z663⟩,⟨(R u32 Z1555 32),Z6732,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2660,Z7783,Z2660,Z2660⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4538 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z915,(R (R Z5661 u102 102) u126 126),Z915,Z915⟩,⟨(R u4 Z1836 4),Z6940,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2954 57)⟩,⟨⟨Z322,(R (R Z4769 u78 78) u91 91),Z322,Z322⟩,⟨Z1132,Z6030,Z1132,Z1132⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7179,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3439⟩,⟨⟨(R Z540 u91 91),(R (R Z4874 u78 78) u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1337 u94 94),Z6414,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2365,Z7428,Z2365,Z2365⟩,Z3830⟩,⟨⟨Z711,(R (R Z5221 u91 91) u127 127),Z711,Z711⟩,⟨Z1571,Z6758,Z1571,Z1571⟩,⟨(R u53 Z2721 53),(R Z7824 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4107 u120 120)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4613 u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z970,Z5719,Z970,Z970⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z7024 u111 111),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z352 4),(R Z4790 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1172,Z6122,Z1172,Z1172⟩,⟨Z2175,(R Z7212 u111 111),Z2175,Z2175⟩,Z3575⟩,⟨⟨Z569,Z4942,Z569,Z569⟩,⟨(R u124 Z1436 124),Z6510,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u112 Z2498 112),(R Z7486 u111 111),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3884⟩,⟨⟨Z729,(R Z5338 u126 126),Z729,Z729⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6788,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,Z2753,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4718 u120 120) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1013 68),(R (R Z5784 u120 120) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1995,Z7070,Z1995,Z1995⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4814 u78 78) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1211,Z6214,Z1211,Z1211⟩,⟨Z2215,(R Z7275 u111 111),Z2215,Z2215⟩,Z3683⟩,⟨⟨(R u109 Z638 109),(R Z5010 u126 126),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z6654,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2599,(R Z7682 u111 111),Z2599,Z2599⟩,(R Z3994 u78 78)⟩,⟨⟨(R Z756 u111 111),(R (R Z5419 u91 91) u102 102),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1746,Z6852,Z1746,Z1746⟩,(R u53 Z2810 53),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4413 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z885,(R (R Z5530 u102 102) u126 126),Z885,Z885⟩,⟨Z1813,Z6911,Z1813,Z1813⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4751 u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1108,Z5974,Z1108,Z1108⟩,⟨(R Z2052 u48 48),Z7141,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3382⟩,⟨⟨(R Z491 u78 78),(R (R Z4855 u78 78) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u30 Z1300 30),Z6330,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u124 (R u112 Z2285 112) 124),Z7366,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3780⟩,⟨⟨Z667,(R (R Z5134 u102 102) u120 120),Z667,Z667⟩,⟨(R u32 Z1559 32),Z6737,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2666,(R Z7791 u111 111),Z2666,Z2666⟩,(R (R Z4046 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4549 u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,(R Z5675 u102 102),Z935,Z935⟩,⟨(R u68 Z1851 68),(R Z6979 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z330,(R Z4774 u78 78),Z330,Z330⟩,⟨Z1151,Z6050,Z1151,Z1151⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7185 u111 111),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3470⟩,⟨⟨(R Z545 u91 91),(R (R Z4893 u78 78) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1346,Z6430,Z1346,Z1346⟩,⟨(R u112 (R u109 Z2375 109) 112),(R Z7441 u111 111),(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,Z3861⟩,⟨⟨Z715,(R Z5264 u120 120),Z715,Z715⟩,⟨(R (R Z1600 u91 91) u96 96),Z6764,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2736 53),(R Z7837 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4678 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z980 4),(R Z5724 u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1935,Z7042,Z1935,Z1935⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R u68 Z366 68),(R (R Z4797 u78 78) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1177,Z6142,Z1177,Z1177⟩,⟨Z2183,(R Z7235 u111 111),Z2183,Z2183⟩,Z3585⟩,⟨⟨(R u68 Z581 68),(R Z4956 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,Z6594,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7575 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R Z3976 u78 78)⟩,⟨⟨Z733,Z5364,Z733,Z733⟩,⟨(R u1 Z1663 1),Z6799,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2757 53),Z4214⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4730 u126 126) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),(R Z5805 u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2003,Z7077,Z2003,Z2003⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4820 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6234,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2236 u111 111),(R Z7284 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3691⟩,⟨⟨(R u109 Z644 109),(R Z5020 u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u30 Z1510 30),(R Z6678 u111 111),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2610,Z7707,Z2610,Z2610⟩,(R Z4005 u78 78)⟩,⟨⟨(R u32 Z764 32),(R (R Z5429 u91 91) u126 126),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1762,Z6870,Z1762,Z1762⟩,(R u53 Z2820 53),(R Z4314 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4355 u91 91) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u112 Z791 112),(R (R Z5462 u91 91) u126 126),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1782,Z6884,Z1782,Z1782⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z212 65),(R (R Z4736 u78 78) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1059 117),(R (R Z5859 u120 120) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2016,Z7107,Z2016,Z2016⟩,Z3331⟩,⟨⟨(R u65 Z431 65),(R (R Z4838 u78 78) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z6270,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2241 u111 111),Z7301,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3724⟩,⟨⟨(R u30 Z655 30),(R Z5045 u126 126),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z6713,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2635,(R Z7724 u111 111),Z2635,Z2635⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4480 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R Z5550 u127 127),Z897,Z897⟩,⟨Z1818,Z6923,Z1818,Z1818⟩,(R u121 Z2943 121)⟩,⟨⟨Z302,(R Z4758 u78 78),Z302,Z302⟩,⟨(R Z1123 u94 94),Z5998,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7160 u111 111),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3415⟩,⟨⟨Z514,(R Z4863 u78 78),Z514,Z514⟩,⟨Z1317,Z6358,Z1317,Z1317⟩,⟨(R u109 Z2339 109),(R Z7395 u111 111),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3803⟩,⟨⟨(R u30 Z672 30),(R Z5186 u127 127),(R u30 Z672 30),(R u30 Z672 30)⟩,⟨Z1564,(R Z6745 u111 111),Z1564,Z1564⟩,⟨(R Z2690 u60 60),Z7804,(R Z2690 u60 60),(R Z2690 u60 60)⟩,(R Z4076 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4581 u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z950,(R (R (R Z5703 u102 102) u120 120) u126 126),Z950,Z950⟩,⟨(R u68 Z1860 68),(R Z7006 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2999⟩,⟨⟨(R u4 Z339 4),(R (R Z4782 u78 78) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1158,Z6078,Z1158,Z1158⟩,⟨Z2150,Z7194,Z2150,Z2150⟩,Z3498⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1366,Z6462,Z1366,Z1366⟩,⟨(R u112 Z2491 112),(R Z7465 u111 111),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3875⟩,⟨⟨Z720,(R Z5303 u120 120),Z720,Z720⟩,⟨(R u32 (R u30 Z1607 30) 32),Z6777,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,(R u117 Z2742 117),(R Z4143 u102 102)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4701 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z999 68),Z5755,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1947,Z7053,Z1947,Z1947⟩,(R u124 Z3094 124)⟩,⟨⟨(R u68 Z377 68),(R (R Z4803 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1182,Z6170,Z1182,Z1182⟩,⟨Z2189,Z7260,Z2189,Z2189⟩,Z3641⟩,⟨⟨(R u68 Z590 68),(R Z4977 u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6618 u111 111),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7636,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z3984 u78 78)⟩,⟨⟨Z742,(R Z5381 u127 127),Z742,Z742⟩,⟨(R u65 Z1700 65),Z6831,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2762 53),(R Z4245 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4367 u91 91) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5477 u91 91) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,Z6901,Z1796,Z1796⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z4741 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R (R Z5868 u126 126) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2026,Z7123,Z2026,Z2026⟩,Z3353⟩,⟨⟨Z461,(R (R (R Z4845 u78 78) u102 102) u120 120),Z461,Z461⟩,⟨(R u121 Z1270 121),Z6298,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2268 u48 48) u60 60),Z7305,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3729⟩,⟨⟨(R u30 Z660 30),(R (R Z5052 u120 120) u126 126),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u30 Z1520 30),Z6725,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2649,(R Z7773 u111 111),Z2649,Z2649⟩,(R (R Z4033 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4512 u102 102) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z911,(R (R Z5582 u120 120) u126 126),Z911,Z911⟩,⟨(R u4 Z1831 4),Z6935,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2951 57)⟩,⟨⟨Z316,(R (R Z4766 u78 78) u126 126),Z316,Z316⟩,⟨(R Z1127 u94 94),Z6014,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7170 u111 111),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3424⟩,⟨⟨Z523,(R Z4870 u78 78),Z523,Z523⟩,⟨Z1330,Z6394,Z1330,Z1330⟩,⟨(R (R u109 Z2346 109) u125 125),Z7423,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3827⟩,⟨⟨Z708,(R Z5193 u91 91),Z708,Z708⟩,⟨Z1568,Z6755,Z1568,Z1568⟩,⟨(R u124 Z2706 124),Z7813,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z4088⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4604,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z967 u91 91),(R Z5713 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,Z7018,Z1871,Z1871⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z346 4),(R (R Z4787 u78 78) u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1164,Z6110,Z1164,Z1164⟩,⟨Z2161,Z7198,Z2161,Z2161⟩,Z3550⟩,⟨⟨(R u4 Z563 4),Z4921,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1400 32),Z6486,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u112 Z2495 112),(R Z7476 u111 111),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3881⟩,⟨⟨Z724,(R (R Z5325 u91 91) u126 126),Z724,Z724⟩,⟨(R u32 Z1612 32),Z6785,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u117 Z2748 117),(R Z4181 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4713 u120 120) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1008 68),(R Z5760 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1982,(R Z7065 u111 111),Z1982,Z1982⟩,(R u124 Z3098 124)⟩,⟨⟨Z387,(R (R (R Z4809 u78 78) u91 91) u120 120),Z387,Z387⟩,⟨(R u32 Z1200 32),Z6202,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2207,Z7268,Z2207,Z2207⟩,Z3651⟩,⟨⟨Z602,(R (R Z5000 u102 102) u126 126),Z602,Z602⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6638,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2582,(R Z7670 u111 111),Z2582,Z2582⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R Z753 u111 111),(R Z5408 u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1718,(R Z6836 u111 111),Z1718,Z1718⟩,(R u53 Z2807 53),(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4382,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5504 u91 91) u120 120) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,Z6908,Z1803,Z1803⟩,(R u121 Z2930 121)⟩,⟨⟨Z250,(R (R Z4747 u78 78) u120 120),Z250,Z250⟩,⟨(R u30 Z1090 30),Z5962,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2030,Z7137,Z2030,Z2030⟩,Z3375⟩,⟨⟨(R Z487 u78 78),(R Z4850 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1282 u91 91),Z6318,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z7362,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3775⟩,⟨⟨(R u30 Z664 30),(R Z5084 u120 120),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u32 Z1556 32),Z6733,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2661,(R Z7784 u111 111),Z2661,Z2661⟩,(R (R Z4041 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4539 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,(R Z5663 u102 102),Z917,Z917⟩,⟨(R u4 Z1837 4),Z6941,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2955 57)⟩,⟨⟨Z327,(R Z4770 u78 78),Z327,Z327⟩,⟨Z1134,Z6038,Z1134,Z1134⟩,⟨(R u121 Z2123 121),Z7182,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3441⟩,⟨⟨Z541,(R (R Z4875 u78 78) u127 127),Z541,Z541⟩,⟨Z1338,Z6418,Z1338,Z1338⟩,⟨Z2366,(R Z7431 u111 111),Z2366,Z2366⟩,Z3835⟩,⟨⟨Z712,(R Z5233 u126 126),Z712,Z712⟩,⟨Z1572,Z6759,Z1572,Z1572⟩,⟨(R u53 Z2722 53),(R Z7827 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4616 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z973 4),Z5720,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),(R Z7028 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z353 4),(R Z4793 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1174,Z6126,Z1174,Z1174⟩,⟨Z2177,Z7220,Z2177,Z2177⟩,Z3577⟩,⟨⟨(R u68 Z574 68),(R Z4948 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6570,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7501,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3885⟩,⟨⟨Z730,(R Z5339 u127 127),Z730,Z730⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6789,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R u53 Z2754 53),Z4198⟩⟩,⟨⟨⟨Z175,(R (R Z4719 u120 120) u127 127),Z175,Z175⟩,⟨(R u68 Z1015 68),(R (R Z5785 u120 120) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1998,Z7071,Z1998,Z1998⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z415 65),(R Z4815 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u96 96),Z6218,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2224,Z7279,Z2224,Z2224⟩,Z3684⟩,⟨⟨Z639,(R Z5011 u127 127),Z639,Z639⟩,⟨(R u30 Z1506 30),(R Z6662 u111 111),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2606,Z7699,Z2606,Z2606⟩,(R Z3996 u78 78)⟩,⟨⟨(R Z757 u111 111),(R Z5420 u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1752,(R Z6853 u111 111),Z1752,Z1752⟩,(R u53 Z2817 53),(R Z4298 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4414 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z887,(R (R Z5531 u102 102) u127 127),Z887,Z887⟩,⟨Z1814,Z6912,Z1814,Z1814⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4752 u78 78),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1114,Z5978,Z1114,Z1114⟩,⟨(R Z2055 u48 48),(R Z7142 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3384⟩,⟨⟨(R Z492 u78 78),(R (R Z4857 u78 78) u126 126),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1302,Z6334,Z1302,Z1302⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z7367 u111 111),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3784⟩,⟨⟨(R u30 Z668 30),(R (R Z5136 u102 102) u126 126),(R u30 Z668 30),(R u30 Z668 30)⟩,⟨(R u32 Z1560 32),Z6739,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2667,Z7792,Z2667,Z2667⟩,(R (R Z4047 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4552 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,(R (R Z5678 u102 102) u126 126),Z938,Z938⟩,⟨(R u68 Z1853 68),(R Z6989 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z332,(R Z4775 u78 78),Z332,Z332⟩,⟨Z1153,Z6054,Z1153,Z1153⟩,⟨Z2136,Z7186,Z2136,Z2136⟩,Z3471⟩,⟨⟨Z546,(R (R Z4894 u78 78) u120 120),Z546,Z546⟩,⟨Z1349,Z6434,Z1349,Z1349⟩,⟨Z2418,Z7455,Z2418,Z2418⟩,Z3866⟩,⟨⟨Z716,(R Z5266 u126 126),Z716,Z716⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z6767,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u117 Z2737 117),(R Z7843 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4679 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z984 4),(R Z5742 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,Z7044,Z1937,Z1937⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u68 Z367 68),(R (R Z4798 u78 78) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1178,Z6146,Z1178,Z1178⟩,⟨Z2184,Z7244,Z2184,Z2184⟩,Z3591⟩,⟨⟨(R u68 Z583 68),(R Z4957 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,Z6602,Z1485,Z1485⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7585 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R Z3977 u78 78)⟩,⟨⟨Z734,(R Z5369 u120 120),Z734,Z734⟩,⟨(R u65 Z1689 65),Z6801,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2758 53),Z4220⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4732 u126 126) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),(R Z5809 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2004,Z7078,Z2004,Z2004⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4821 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6242,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2237 u111 111),(R Z7287 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3696⟩,⟨⟨(R u109 Z645 109),Z5023,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z6682,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2611,Z7708,Z2611,Z2611⟩,(R Z4008 u78 78)⟩,⟨⟨(R u32 Z766 32),(R (R Z5430 u91 91) u127 127),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R Z1763 u102 102),(R Z6871 u111 111),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u53 Z2821 53),(R Z4315 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4356 u91 91) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 Z793 112),(R (R Z5471 u91 91) u126 126),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1787,Z6886,Z1787,Z1787⟩,(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u65 Z213 65),(R Z4737 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),(R (R Z5862 u126 126) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2022,Z7109,Z2022,Z2022⟩,Z3339⟩,⟨⟨Z436,(R (R Z4839 u78 78) u102 102),Z436,Z436⟩,⟨(R u57 Z1250 57),Z6274,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2242,Z7302,Z2242,Z2242⟩,Z3725⟩,⟨⟨Z657,(R Z5046 u127 127),Z657,Z657⟩,⟨(R u32 (R u30 Z1516 30) 32),Z6714,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2637,Z7728,Z2637,Z2637⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z4499 u102 102) u120 120),Z35,Z35⟩,⟨Z899,(R Z5557 u126 126),Z899,Z899⟩,⟨(R u4 Z1825 4),Z6928,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2944 121)⟩,⟨⟨Z303,(R Z4759 u78 78),Z303,Z303⟩,⟨(R Z1124 u94 94),Z6002,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,(R Z7164 u111 111),Z2083,Z2083⟩,Z3417⟩,⟨⟨Z515,(R (R Z4864 u78 78) u120 120),Z515,Z515⟩,⟨Z1322,Z6370,Z1322,Z1322⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z7400,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3806⟩,⟨⟨Z705,(R (R Z5188 u120 120) u126 126),Z705,Z705⟩,⟨Z1565,Z6746,Z1565,Z1565⟩,⟨(R u124 Z2694 124),(R Z7805 u111 111),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z4077⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4582 u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z956,(R (R (R Z5704 u102 102) u120 120) u127 127),Z956,Z956⟩,⟨(R u68 Z1862 68),Z7009,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4783 u78 78) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1160,Z6082,Z1160,Z1160⟩,⟨Z2151,Z7195,Z2151,Z2151⟩,Z3500⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1367,Z6470,Z1367,Z1367⟩,⟨(R u128 (R u112 Z2492 112) 128),Z7468,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3876⟩,⟨⟨Z721,(R (R Z5308 u120 120) u126 126),Z721,Z721⟩,⟨(R u32 (R u30 Z1608 30) 32),Z6781,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R u117 Z2744 117),Z4170⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4702 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1002 68),Z5756,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1948,Z7056,Z1948,Z1948⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u68 Z378 68),(R (R Z4804 u78 78) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1184 32),Z6174,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2194,Z7261,Z2194,Z2194⟩,Z3642⟩,⟨⟨(R u68 Z592 68),(R Z4978 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6622,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2560,Z7637,Z2560,Z2560⟩,(R Z3985 u78 78)⟩,⟨⟨Z743,(R Z5386 u120 120),Z743,Z743⟩,⟨(R u65 Z1703 65),Z6832,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2786 117),(R Z4250 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4368 u91 91) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R Z5479 u91 91) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z6902,Z1797,Z1797⟩,(R Z2883 u64 64)⟩,⟨⟨Z225,(R Z4742 u78 78),Z225,Z225⟩,⟨(R u117 Z1069 117),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2027 u111 111),Z7124,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3355⟩,⟨⟨Z462,(R (R (R Z4847 u78 78) u102 102) u126 126),Z462,Z462⟩,⟨(R u121 Z1271 121),Z6302,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2269 112),(R Z7329 u111 111),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3732⟩,⟨⟨Z661,(R (R Z5056 u126 126) u127 127),Z661,Z661⟩,⟨Z1553,(R Z6728 u111 111),Z1553,Z1553⟩,⟨Z2658,Z7776,Z2658,Z2658⟩,(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4517,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z913,(R (R Z5586 u126 126) u127 127),Z913,Z913⟩,⟨(R u4 Z1833 4),Z6937,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2952 57)⟩,⟨⟨Z317,(R (R Z4767 u78 78) u127 127),Z317,Z317⟩,⟨(R Z1128 u94 94),(R Z6018 u111 111),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),Z7173,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩,⟨⟨Z526,(R Z4871 u78 78),Z526,Z526⟩,⟨(R Z1335 u94 94),Z6402,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z7425,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3828⟩,⟨⟨Z709,(R Z5208 u91 91),Z709,Z709⟩,⟨Z1569,Z6756,Z1569,Z1569⟩,⟨(R u124 Z2707 124),Z7819,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z4104⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4607 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z968 u91 91),(R Z5715 u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),(R Z7019 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z347 4),(R Z4788 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1165,Z6114,Z1165,Z1165⟩,⟨Z2166,(R Z7199 u111 111),Z2166,Z2166⟩,Z3566⟩,⟨⟨(R u4 Z564 4),(R Z4936 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1418 u60 60),Z6498,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z7480 u111 111),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3882⟩,⟨⟨Z725,(R Z5328 u102 102),Z725,Z725⟩,⟨(R u32 Z1614 32),Z6786,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u117 Z2751 117),(R Z4182 u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4714 u120 120) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1010 68),(R Z5778 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,Z7066,Z1984,Z1984⟩,(R u124 Z3102 124)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1205,Z6206,Z1205,Z1205⟩,⟨Z2212,(R Z7269 u111 111),Z2212,Z2212⟩,Z3675⟩,⟨⟨(R Z621 u45 45),(R (R Z5001 u102 102) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z6642 u111 111),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2585,(R Z7675 u111 111),Z2585,Z2585⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R Z754 u111 111),(R (R Z5413 u120 120) u126 126),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1729,Z6848,Z1729,Z1729⟩,(R u53 Z2808 53),(R Z4266 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4406 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R (R (R Z5505 u91 91) u120 120) u127 127),Z859,Z859⟩,⟨Z1805,Z6909,Z1805,Z1805⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z275 u78 78),(R (R Z4749 u78 78) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u30 Z1093 30),Z5966,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2033,Z7139,Z2033,Z2033⟩,Z3376⟩,⟨⟨(R Z488 u78 78),(R Z4853 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1288,Z6322,Z1288,Z1288⟩,⟨(R u124 Z2276 124),Z7364,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3776⟩,⟨⟨Z665,(R Z5086 u126 126),Z665,Z665⟩,⟨(R u32 Z1557 32),Z6734,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2663,Z7787,Z2663,Z2663⟩,(R (R Z4042 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4540 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z922,(R (R Z5670 u102 102) u126 126),Z922,Z922⟩,⟨(R u4 Z1838 4),Z6942,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2956 57)⟩,⟨⟨Z328,(R (R Z4772 u78 78) u102 102),Z328,Z328⟩,⟨Z1135,Z6042,Z1135,Z1135⟩,⟨(R u121 Z2125 121),Z7183,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3465⟩,⟨⟨(R Z543 u91 91),(R Z4889 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1339 u94 94),Z6422,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2367,Z7435,Z2367,Z2367⟩,Z3837⟩,⟨⟨Z713,(R Z5234 u127 127),Z713,Z713⟩,⟨Z1573,Z6760,Z1573,Z1573⟩,⟨(R u53 Z2726 53),Z7833,(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4620 u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z976 4),(R Z5721 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z7031 u111 111),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z361 68),(R Z4794 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1175,Z6134,Z1175,Z1175⟩,⟨Z2178,(R Z7224 u111 111),Z2178,Z2178⟩,Z3579⟩,⟨⟨(R u68 Z577 68),(R Z4950 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,Z6578,Z1447,Z1447⟩,⟨(R u128 (R u112 Z2500 112) 128),Z7514,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3886⟩,⟨⟨Z731,(R (R Z5359 u102 102) u120 120),Z731,Z731⟩,⟨(R u32 Z1623 32),(R Z6790 u111 111),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 Z2755 53),Z4199⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4720 u120 120) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1016 68),(R (R Z5788 u126 126) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2000,Z7073,Z2000,Z2000⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4816 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z6222 u111 111),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2230,(R Z7280 u111 111),Z2230,Z2230⟩,Z3689⟩,⟨⟨(R u109 Z640 109),Z5012,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u30 Z1507 30),Z6666,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2607,(R Z7702 u111 111),Z2607,Z2607⟩,(R (R Z4001 u78 78) u102 102)⟩,⟨⟨Z758,(R Z5421 u91 91),Z758,Z758⟩,⟨(R Z1760 u102 102),(R Z6860 u111 111),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u53 Z2818 53),(R Z4305 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4416 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z891,Z5533,Z891,Z891⟩,⟨Z1815,Z6913,Z1815,Z1815⟩,(R u121 Z2937 121)⟩,⟨⟨Z281,(R Z4754 u78 78),Z281,Z281⟩,⟨Z1115,Z5982,Z1115,Z1115⟩,⟨(R Z2056 u48 48),Z7148,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3385⟩,⟨⟨Z493,(R (R Z4858 u78 78) u127 127),Z493,Z493⟩,⟨(R u30 Z1305 30),(R Z6338 u111 111),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u109 Z2326 109),(R Z7385 u111 111),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3787⟩,⟨⟨(R u30 Z669 30),(R Z5146 u126 126),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u32 Z1561 32),Z6742,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2669,(R Z7794 u111 111),Z2669,Z2669⟩,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4556,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R (R Z5696 u102 102) u126 126),Z940,Z940⟩,⟨(R u68 Z1854 68),Z7002,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2980 121)⟩,⟨⟨Z333,(R Z4778 u78 78),Z333,Z333⟩,⟨Z1154,Z6066,Z1154,Z1154⟩,⟨Z2145,Z7190,Z2145,Z2145⟩,Z3488⟩,⟨⟨(R u4 Z548 4),(R (R Z4896 u78 78) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1358,Z6442,Z1358,Z1358⟩,⟨Z2419,Z7456,Z2419,Z2419⟩,Z3868⟩,⟨⟨Z717,(R Z5275 u126 126),Z717,Z717⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z6770,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u117 Z2738 117),Z7844,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4685 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z986 4),(R Z5743 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1939,Z7048,Z1939,Z1939⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u68 Z371 68),(R (R Z4799 u78 78) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1179,Z6150,Z1179,Z1179⟩,⟨Z2185,(R Z7245 u111 111),Z2185,Z2185⟩,Z3613⟩,⟨⟨(R u68 Z586 68),(R (R Z4964 u91 91) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,Z6606,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7602 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z3978 u78 78)⟩,⟨⟨Z736,(R Z5371 u126 126),Z736,Z736⟩,⟨(R u65 Z1692 65),(R Z6815 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2759 53),(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4733 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1053 117),(R (R Z5812 u120 120) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2007,(R Z7079 u111 111),Z2007,Z2007⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4822 u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z6258,Z1235,Z1235⟩,⟨(R Z2238 u111 111),(R Z7290 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3710⟩,⟨⟨(R Z646 u78 78),(R Z5025 u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z6690 u111 111),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2613,Z7710,Z2613,Z2613⟩,(R Z4009 u78 78)⟩,⟨⟨(R u32 Z770 32),(R (R Z5445 u91 91) u102 102),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1764 u102 102),Z6874,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u53 Z2822 53),(R (R Z4322 u91 91) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4361 u91 91) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z5472 u91 91) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1789,Z6892,Z1789,Z1789⟩,Z2878⟩,⟨⟨(R u65 Z214 65),(R (R Z4739 u78 78) u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),(R (R Z5864 u120 120) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2024 u111 111),(R Z7115 u111 111),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3351⟩,⟨⟨Z440,(R (R Z4840 u78 78) u102 102),Z440,Z440⟩,⟨(R u57 Z1251 57),Z6286,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2264 u48 48),Z7303,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3726⟩,⟨⟨(R u30 Z658 30),(R Z5049 u126 126),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u30 Z1517 30),Z6716,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2639,Z7771,Z2639,Z2639⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4505 u102 102) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z903,(R Z5575 u126 126),Z903,Z903⟩,⟨(R u4 Z1827 4),(R Z6929 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨Z304,(R Z4763 u78 78),Z304,Z304⟩,⟨Z1125,Z6006,Z1125,Z1125⟩,⟨(R u57 Z2086 57),(R Z7167 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3420⟩,⟨⟨Z517,(R (R Z4866 u78 78) u126 126),Z517,Z517⟩,⟨Z1328,Z6378,Z1328,Z1328⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z7404,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3823⟩,⟨⟨Z706,(R (R Z5189 u120 120) u127 127),Z706,Z706⟩,⟨Z1566,Z6749,Z1566,Z1566⟩,⟨(R u124 Z2700 124),(R Z7809 u111 111),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z4080⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4586 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z964 u91 91),(R (R (R Z5707 u102 102) u126 126) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z7010,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z4784 u78 78) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1161,Z6094,Z1161,Z1161⟩,⟨Z2154,Z7196,Z2154,Z2154⟩,Z3505⟩,⟨⟨(R u4 Z560 4),Z4907,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,Z6474,Z1394,Z1394⟩,⟨(R u112 Z2493 112),(R Z7471 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3877⟩,⟨⟨Z722,(R (R Z5309 u120 120) u127 127),Z722,Z722⟩,⟨(R u32 (R u30 Z1609 30) 32),Z6782,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,(R u117 Z2745 117),(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4706 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1004 68),(R Z5757 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,Z7062,Z1977,Z1977⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u68 Z379 68),(R (R Z4807 u78 78) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1191 32),Z6182,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2196,(R Z7262 u111 111),Z2196,Z2196⟩,Z3644⟩,⟨⟨Z595,(R Z4992 u102 102),Z595,Z595⟩,⟨(R (R Z1498 u94 94) u125 125),Z6630,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2576,(R Z7640 u111 111),Z2576,Z2576⟩,(R Z3987 u78 78)⟩,⟨⟨Z745,(R Z5388 u126 126),Z745,Z745⟩,⟨Z1706,Z6833,Z1706,Z1706⟩,(R (R (R Z2805 u102 102) u120 120) u126 126),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4374 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R (R Z5497 u91 91) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z6905,Z1799,Z1799⟩,(R u57 Z2928 57)⟩,⟨⟨Z248,(R Z4745 u78 78),Z248,Z248⟩,⟨Z1076,Z5954,Z1076,Z1076⟩,⟨(R Z2028 u111 111),(R Z7125 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3357⟩,⟨⟨Z476,(R (R (R Z4848 u78 78) u102 102) u127 127),Z476,Z476⟩,⟨(R u121 Z1279 121),Z6306,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2271 124),(R Z7340 u111 111),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3756⟩,⟨⟨(R u30 Z662 30),(R Z5071 u126 126),(R u30 Z662 30),(R u30 Z662 30)⟩,⟨(R u32 Z1554 32),Z6731,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2659,(R Z7779 u111 111),Z2659,Z2659⟩,(R (R Z4035 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4520,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,(R (R Z5659 u102 102) u120 120),Z914,Z914⟩,⟨(R u4 Z1834 4),Z6938,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2953 57)⟩,⟨⟨Z321,(R Z4768 u78 78),Z321,Z321⟩,⟨Z1129,Z6022,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z7176,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3430⟩,⟨⟨Z532,(R (R Z4872 u78 78) u120 120),Z532,Z532⟩,⟨(R Z1336 u94 94),Z6406,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2348,Z7427,Z2348,Z2348⟩,Z3829⟩,⟨⟨Z710,(R (R Z5218 u91 91) u120 120),Z710,Z710⟩,⟨Z1570,Z6757,Z1570,Z1570⟩,⟨(R Z2715 u120 120),Z7823,(R Z2715 u120 120),(R Z2715 u120 120)⟩,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4608 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z969 u91 91),(R Z5716 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),Z7023,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z351 4),(R Z4789 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1167,Z6118,Z1167,Z1167⟩,⟨Z2173,Z7200,Z2173,Z2173⟩,Z3574⟩,⟨⟨(R u4 Z566 4),(R Z4937 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1435 124),Z6502,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7483 u111 111),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3883⟩,⟨⟨Z728,(R Z5336 u120 120),Z728,Z728⟩,⟨(R u32 (R u30 Z1617 30) 32),Z6787,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,(R (R u117 Z2752 117) u125 125),(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4716 u120 120) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1012 68),(R Z5782 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1986,Z7068,Z1986,Z1986⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1209,Z6210,Z1209,Z1209⟩,⟨Z2214,Z7274,Z2214,Z2214⟩,Z3682⟩,⟨⟨Z637,(R Z5008 u120 120),Z637,Z637⟩,⟨(R u32 (R u30 Z1503 30) 32),Z6646,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2598,Z7678,Z2598,Z2598⟩,(R Z3993 u78 78)⟩,⟨⟨(R Z755 u111 111),(R (R Z5417 u126 126) u127 127),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1734,Z6850,Z1734,Z1734⟩,(R u53 Z2809 53),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4407 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R (R Z5508 u91 91) u126 126) u127 127),Z864,Z864⟩,⟨Z1808,Z6910,Z1808,Z1808⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4750 u78 78) u127 127),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1105,Z5970,Z1105,Z1105⟩,⟨Z2046,Z7140,Z2046,Z2046⟩,Z3380⟩,⟨⟨Z490,(R Z4854 u78 78),Z490,Z490⟩,⟨(R u30 Z1299 30),Z6326,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u124 (R u112 Z2280 112) 124),Z7365,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,Z3778⟩,⟨⟨(R u30 Z666 30),(R Z5113 u126 126),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u32 Z1558 32),Z6736,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2665,(R Z7788 u111 111),Z2665,Z2665⟩,(R (R Z4044 u78 78) u126 126)⟩⟩,⟨⟨⟨Z88,(R Z4545 u126 126),Z88,Z88⟩,⟨Z926,(R (R Z5671 u102 102) u127 127),Z926,Z926⟩,⟨(R u68 Z1848 68),(R Z6943 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z329,(R Z4773 u78 78),Z329,Z329⟩,⟨Z1146,Z6046,Z1146,Z1146⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7184,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3467⟩,⟨⟨(R Z544 u91 91),(R (R Z4892 u78 78) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1340 u94 94),Z6426,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2368,Z7438,Z2368,Z2368⟩,Z3854⟩,⟨⟨Z714,(R (R Z5256 u102 102) u126 126),Z714,Z714⟩,⟨Z1593,(R Z6761 u111 111),Z1593,Z1593⟩,⟨(R u53 Z2735 53),(R Z7834 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4674,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z978 4),(R Z5723 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z7038,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u68 Z365 68),(R (R Z4795 u78 78) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1176,Z6138,Z1176,Z1176⟩,⟨Z2180,Z7234,Z2180,Z2180⟩,Z3581⟩,⟨⟨(R u68 Z580 68),(R Z4952 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u30 Z1450 30),Z6582,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z7536 u111 111),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,(R Z3959 u120 120)⟩,⟨⟨Z732,(R (R Z5361 u102 102) u126 126),Z732,Z732⟩,⟨(R (R u32 Z1631 32) u64 64),Z6791,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u53 Z2756 53),(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4729 u126 126) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1023,Z5802,Z1023,Z1023⟩,⟨Z2001,Z7076,Z2001,Z2001⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4817 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6226,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2235,Z7283,Z2235,Z2235⟩,Z3690⟩,⟨⟨(R u109 Z641 109),(R Z5019 u126 126),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u30 Z1509 30),Z6674,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2608,Z7706,Z2608,Z2608⟩,(R (R Z4002 u78 78) u102 102)⟩,⟨⟨(R u32 Z761 32),(R (R Z5427 u91 91) u120 120),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R Z1761 u102 102),(R Z6866 u111 111),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u53 Z2819 53),(R Z4306 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4419 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,(R Z5540 u126 126),Z892,Z892⟩,⟨Z1816,(R Z6914 u111 111),Z1816,Z1816⟩,(R u121 Z2938 121)⟩,⟨⟨Z289,(R (R Z4756 u78 78) u102 102),Z289,Z289⟩,⟨Z1118,Z5986,Z1118,Z1118⟩,⟨(R u112 Z2061 112),(R Z7155 u111 111),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3412⟩,⟨⟨Z500,(R Z4859 u78 78),Z500,Z500⟩,⟨Z1312,Z6342,Z1312,Z1312⟩,⟨(R u109 Z2328 109),(R Z7389 u111 111),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3789⟩,⟨⟨Z670,(R Z5163 u126 126),Z670,Z670⟩,⟨(R u32 Z1562 32),Z6743,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2670,Z7797,Z2670,Z2670⟩,Z4056⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4574 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z942,(R (R Z5697 u102 102) u127 127),Z942,Z942⟩,⟨(R u68 Z1857 68),Z7003,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2981 121)⟩,⟨⟨Z334,(R Z4779 u78 78),Z334,Z334⟩,⟨Z1155,Z6070,Z1155,Z1155⟩,⟨Z2147,Z7191,Z2147,Z2147⟩,Z3489⟩,⟨⟨(R u4 Z551 4),(R (R Z4897 u78 78) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1363,Z6450,Z1363,Z1363⟩,⟨Z2420,Z7457,Z2420,Z2420⟩,Z3873⟩,⟨⟨Z718,(R Z5276 u127 127),Z718,Z718⟩,⟨(R (R Z1603 u96 96) u127 127),Z6773,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u117 Z2740 117),Z4134⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4686 u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z987 4),(R (R Z5748 u120 120) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1942,Z7049,Z1942,Z1942⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4801 u78 78) u91 91) u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1180,(R Z6158 u111 111),Z1180,Z1180⟩,⟨Z2186,Z7257,Z2186,Z2186⟩,Z3619⟩,⟨⟨(R u68 Z587 68),(R (R Z4965 u91 91) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1490,Z6610,Z1490,Z1490⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7615 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z3980 u78 78)⟩,⟨⟨Z737,Z5376,Z737,Z737⟩,⟨(R u65 Z1694 65),(R Z6826 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2760 53),(R Z4239 u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4734 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1056 117),(R (R Z5816 u126 126) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2009,Z7080,Z2009,Z2009⟩,Z3237⟩,⟨⟨(R u65 Z428 65),(R (R Z4824 u78 78) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z6262,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z7295,Z2239,Z2239⟩,Z3719⟩,⟨⟨Z653,(R Z5027 u126 126),Z653,Z653⟩,⟨(R u32 (R u30 Z1513 30) 32),Z6694,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2623,Z7719,Z2623,Z2623⟩,(R Z4010 u78 78)⟩,⟨⟨(R u32 Z772 32),(R (R (R Z5452 u91 91) u102 102) u126 126),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1765,(R Z6875 u111 111),Z1765,Z1765⟩,(R u117 Z2844 117),(R Z4325 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23159 ok23159)
