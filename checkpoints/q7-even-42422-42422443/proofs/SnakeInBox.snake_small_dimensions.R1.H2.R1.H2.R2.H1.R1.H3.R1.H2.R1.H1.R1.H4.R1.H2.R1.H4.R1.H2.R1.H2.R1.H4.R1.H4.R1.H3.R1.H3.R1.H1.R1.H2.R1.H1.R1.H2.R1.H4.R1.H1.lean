import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s38728 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1148555360443678910) (lf 1859804) (lf 90117)) (node (lf 10773348927599102173188) (lf 963869285229969460) (lf 8560172046994641551398) (lf 10773348927599102173188)) (node (lf 104466222547104) (lf 1117019159478976540) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709823844560) (lf 139651801890894) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1646725) (lf 3211569) (lf 84671925010446) (lf 1646725)) (node (lf 15906250917) (lf 139651668041804) (lf 118761215164496) (lf 15906250917)) (node (lf 15638077641) (lf 9150666020136072118318) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 9298276023513268551766) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7674638256168252850316) (lf 3391835) (lf 96766955749396) (lf 7674638256168252850316)) (node (lf 3691405347) (lf 1117018059967332357) (lf 3691405347) (lf 3691405347)) (node (lf 62127843434573) (lf 139651667558454) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 1130485979371716622) (lf 7449927759) (lf 7449927759))) (node (node (lf 50031738707979) (lf 95666571690012) (lf 103364428267546) (lf 50031738707979)) (node (lf 16711622837) (lf 117653515976732) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748167) (lf 1116994970223018042) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 1022418281623388198) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597573) (lf 3293449) (lf 990873291277369356) (lf 1597573)) (node (lf 127005338427555) (lf 139650057412660) (lf 14765391920) (lf 127005338427555)) (node (lf 55531042086981) (lf 1080959575597170734) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 1144050658619359310) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476770955) (lf 3227961) (lf 8560081961807954444302) (lf 11476770955)) (node (lf 34637904994343) (lf 117656670355540) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388921869) (lf 1144016572013559860) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052578913616040) (lf 1135039055815114842) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1220629) (lf 3506533) (lf 7674737328758622568468) (lf 1220629)) (node (lf 33538661720085) (lf 139653412601861) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573325) (lf 1008923970718318646) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992464) (lf 1022431474555158548) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10478020867438799962132) (lf 125351036682245) (lf 7674638256163890004000) (lf 10478020867438799962132)) (node (lf 103916399583387) (lf 139650459451420) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526963769431) (lf 8486511182484352008250) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 138003474677808) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1220741) (lf 3211543) (lf 87970325725196) (lf 1220741)) (node (lf 7046897705) (lf 17046093829) (lf 8560172059089269456956) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 8855364992568851546158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 139653009899604) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43433863553039) (lf 3342661) (lf 108861181181966) (lf 43433863553039)) (node (lf 105015105904807) (lf 17046339591) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306155323533) (lf 963869282344288308) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 9298276029010826690656) (lf 1941675) (lf 1941675))) (node (node (lf 10256777044238822162438) (lf 3441009) (lf 7674638250666331865110) (lf 10256777044238822162438)) (node (lf 103915996881045) (lf 139654889177095) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855378520966094717072) (lf 139653009899574) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958515) (lf 138003474464790) (lf 958515) (lf 958515))) (node (node (lf 104464343285902) (lf 17045880839) (lf 7674728328156437577760) (lf 104464343285902)) (node (lf 139100906021045) (lf 6040485916) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904298930329) (lf 8265105227498765598796) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775325369) (lf 1130507972691607612) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 139269) (lf 3277089) (lf 990899679556829196) (lf 139269)) (node (lf 1433771) (lf 1135009369605242938) (lf 8560262132181328658494) (lf 1433771)) (node (lf 5973286983) (lf 1144031964773924910) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 1117010363385856086) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 3293521) (lf 6493974571253223391252) (lf 2214731789)) (node (lf 11879702673) (lf 136347495645189) (lf 11879702673) (lf 11879702673)) (node (lf 100949364581849158054887438) (lf 8486529193584326639668) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315693645) (lf 1144050660229972070) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268893333) (lf 3539321) (lf 6936696432321592819738) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 139649654046748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 8265060181606887161914) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023603) (lf 1022425977802244128) (lf 2023603) (lf 2023603))) (node (node (lf 15100813457) (lf 1116988373152940037) (lf 7674692301558441803812) (lf 15100813457)) (node (lf 140200551866543) (lf 126450683035676) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510305359) (lf 1035941170838667342) (lf 6510305359) (lf 6510305359)) (node (lf 2056379) (lf 15235317828) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 6493893502061884063756) (lf 155655)) (node (lf 15369412773) (lf 1026919677798285317) (lf 101166881374256) (lf 15369412773)) (node (lf 4765294659) (lf 1135039055815114780) (lf 4765294659) (lf 4765294659)) (node (lf 123709555343520) (lf 9298167932724164952142) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1384601) (lf 3326257) (lf 7674584203072756809742) (lf 1384601)) (node (lf 12684927117) (lf 1035941170838618117) (lf 14765719640) (lf 12684927117)) (node (lf 6107537483) (lf 1144052855495163950) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803301) (lf 1035951066443415642) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812127763) (lf 3539291) (lf 990893083023835156) (lf 1812127763)) (node (lf 92484965266054652776169490) (lf 1135032459349426276) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843418185) (lf 1008919572671742006) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 1130512367651176462) (lf 17114734831) (lf 17114734831))) (node (node (lf 12550627467) (lf 9060139036) (lf 114359544709146) (lf 12550627467)) (node (lf 16711622809) (lf 126450682740764) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415255) (lf 8486466146488078221370) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114357) (lf 1130512369261789222) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1204363) (lf 3260685) (lf 82472767504396) (lf 1204363)) (node (lf 1035923583082487942) (lf 8926167094) (lf 103366441533496) (lf 1035923583082487942)) (node (lf 97926681115943860034904068) (lf 7896044228741662457902) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307766132933) (lf 139652338729044) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624270987) (lf 3391803) (lf 101164599672846) (lf 13624270987)) (node (lf 34637770743823) (lf 125353251864660) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249124497688531386380) (lf 927840484922605620) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 892971) (lf 139654889177178) (lf 892971) (lf 892971))) (node (node (lf 83418980732527781374738436) (lf 3457383) (lf 8560262109091584475156) (lf 83418980732527781374738436)) (node (lf 93091568007182266614972436) (lf 1135039055815114757) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132506252353743) (lf 1135024762163740726) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312604388730732592) (lf 1044959918052671508) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805797007) (lf 126452897726492) (lf 7969822190140798730272) (lf 10805797007)) (node (lf 9224227824150619963546) (lf 1135019264605519900) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426865737) (lf 1144037463137452090) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783959) (lf 11812167728) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 188423) (lf 3326231) (lf 990888684440387596) (lf 188423)) (node (lf 15637749927) (lf 918836583665713157) (lf 7969930291925018607676) (lf 15637749927)) (node (lf 127008023060679) (lf 95663552102446) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777063) (lf 1135032458745249876) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9961593105863866925062) (lf 3260743) (lf 14765113358) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 1026938369496236039) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 8855401024664405458996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 9298194966416557129828) (lf 1958059) (lf 1958059))) (node (node (lf 963853893275631750) (lf 3359091) (lf 7010609507207108591638) (lf 963853893275631750)) (node (lf 9002857885867424759956) (lf 837765192095219740) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1135032458745249846) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1022420479841370138) (lf 811091) (lf 811091))) (node (node (lf 1297054836503805968) (lf 95666571755566) (lf 990900780410650656) (lf 1297054836503805968)) (node (lf 2072765) (lf 136347495596060) (lf 2072765) (lf 2072765)) (node (lf 1117012018962432152) (lf 8486511192379956658252) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136904835801273) (lf 1022435875286089788) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 335897) (lf 3195173) (lf 114358605185036) (lf 335897)) (node (lf 11745452195) (lf 139650459451399) (lf 7674737355146901635140) (lf 11745452195)) (node (lf 7047028805) (lf 1116988373153300526) (lf 7047028805) (lf 7047028805)) (node (lf 66527500754985) (lf 8486511197877514797142) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436088337) (lf 3391829) (lf 7674566191972782178324) (lf 5436088337)) (node (lf 16174686383) (lf 17046388743) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 9298194940028278063156) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177933) (lf 1144052860461219960) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805780629) (lf 3391869) (lf 87971265249306) (lf 10805780629)) (node (lf 31339772813353) (lf 927840484519739420) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974708232082422267924) (lf 7896134307331279798330) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859763) (lf 15235022880) (lf 1859763) (lf 1859763))) (node (node (lf 3422855203) (lf 139649654046725) (lf 114360215797796) (lf 3422855203)) (node (lf 12819341489) (lf 17046388764) (lf 12819341489) (lf 12819341489)) (node (lf 192420978049102) (lf 8265105228598277226574) (lf 192420978049102) (lf 192420978049102)) (node (lf 1711436586065756220) (lf 15235334214) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 78074720927756) (lf 548875)) (node (lf 56628540153895) (lf 1035926879268028468) (lf 7674728336952530599984) (lf 56628540153895)) (node (lf 14161584323) (lf 139654889177116) (lf 14161584323) (lf 14161584323)) (node (lf 811075) (lf 8855473096552094679118) (lf 811075) (lf 811075))) (node (node (lf 1138699) (lf 3424565) (lf 7305658328797149446158) (lf 1138699)) (node (lf 1062952877965000868) (lf 1080977169327194190) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 13893214411) (lf 1035926877187260468) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 139653009899610) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013707411) (lf 3408225) (lf 990895282047123476) (lf 12013707411)) (node (lf 12550824099) (lf 139653278654564) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192721) (lf 1117005965339246646) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 15234875406) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537319477275) (lf 112159112134684) (lf 990882088712699936) (lf 33537319477275)) (node (lf 32439015923739) (lf 17046093852) (lf 32439015923739) (lf 32439015923739)) (node (lf 972895731106496662) (lf 1144031965579231290) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1135043461982748852) (lf 1044959919260631078) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1597587) (lf 3260687) (lf 990876589812301836) (lf 1597587)) (node (lf 3288670247) (lf 125353251864630) (lf 108863999754296) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 8855274920576303972398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705543946405) (lf 131948912263252) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1155085) (lf 3522875) (lf 990896381156114446) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 131950321729620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510062301387) (lf 8855364995867386429492) (lf 121510062301387) (lf 121510062301387)) (node (lf 811083) (lf 1144039664710877280) (lf 811083) (lf 811083))) (node (node (lf 810731505810817156) (lf 3309929) (lf 127553281785876) (lf 810731505810817156)) (node (lf 101716973740181) (lf 139654083772423) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579145) (lf 131948912263222) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 1022408384944848918) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12819112079) (lf 136348368306204) (lf 7010609512704666730528) (lf 12819112079)) (node (lf 33539064504349) (lf 113255738097692) (lf 33539064504349) (lf 33539064504349)) (node (lf 103971162662587912732344344) (lf 1144039662160740410) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66528440164409) (lf 1130512370469748792) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1237127) (lf 3277083) (lf 101164465455116) (lf 1237127)) (node (lf 12416589993) (lf 1008908577555300357) (lf 118759872987196) (lf 12416589993)) (node (lf 127008023109831) (lf 1135002771931168814) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 1135039055815114836) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13892706443) (lf 3457357) (lf 990874391325884436) (lf 13892706443)) (node (lf 8781442908838841073806) (lf 1117010363385823237) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 1008905279020679220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056363) (lf 1144046262049177700) (lf 2056363) (lf 2056363))) (node (node (lf 3825410071) (lf 3506547) (lf 104463671476246) (lf 3825410071)) (node (lf 31339772796967) (lf 963865983540641820) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107586579) (lf 1117024657037197366) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 124809334964250) (lf 2023669) (lf 2023669))) (node (node (lf 1297089471455625232) (lf 95666437783598) (lf 118757993938976) (lf 1297089471455625232)) (node (lf 174826577117230) (lf 1008923970718318620) (lf 174826577117230) (lf 174826577117230)) (node (lf 139103322218701) (lf 1144039663368699980) (lf 139103322218701) (lf 139103322218701)) (node (lf 9187586568371679461560) (lf 15235252284) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1106053) (lf 3260711) (lf 127552744914956) (lf 1106053)) (node (lf 12550758539) (lf 112159112249420) (lf 8560226106682844512324) (lf 12550758539)) (node (lf 13490512069) (lf 8855446057362144362542) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738601) (lf 1144037465016500310) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879456911) (lf 3424599) (lf 7231862348601457147924) (lf 11879456911)) (node (lf 1974449) (lf 1117015860944044039) (lf 1974449) (lf 1974449)) (node (lf 1071971074416656582) (lf 1144050656874528820) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1941733) (lf 1022408384273760268) (lf 1941733) (lf 1941733))) (node (node (lf 14563942553) (lf 3506557) (lf 990888685379911706) (lf 14563942553)) (node (lf 66524279136281) (lf 1035926877187244060) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106587207) (lf 8855364999165921312826) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389599349) (lf 1022420480512458788) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476983971) (lf 98964972421172) (lf 6936768496512700645414) (lf 11476983971)) (node (lf 12819243169) (lf 1117015860944044060) (lf 12819243169) (lf 12819243169)) (node (lf 6510288929) (lf 9150548944137946316878) (lf 6510288929) (lf 6510288929)) (node (lf 139104664527069) (lf 13959454800) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 6051198665889813790732) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1116991671687872519) (lf 990906279042613296) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1144013273075974190) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 9150666037728258162766) (lf 1859779) (lf 1859779))) (node (node (lf 5033287691) (lf 3424567) (lf 91268994875406) (lf 5033287691)) (node (lf 1062952877964951692) (lf 1135020364855738446) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 13893197963) (lf 7896044232040197341236) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 1080990361923141722) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161207443) (lf 3375461) (lf 104463537258516) (lf 14161207443)) (node (lf 33538661834773) (lf 1117019160351539302) (lf 33538661834773) (lf 33538661834773)) (node (lf 101553901350691461298487312) (lf 126450682986550) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040714415) (lf 1022408384810631188) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143888187405) (lf 8926216220) (lf 8560036935707285307424) (lf 18143888187405)) (node (lf 94905178115550791936065562) (lf 1008908577555300380) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1108003719927611542) (lf 1080966172667232314) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147447) (lf 1022418282294476848) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 172037) (lf 3227925) (lf 6936696424625011425292) (lf 172037)) (node (lf 3825541157) (lf 136347495350277) (lf 7305766440476973973564) (lf 3825541157)) (node (lf 1630279) (lf 7896134300734210031662) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 1035951066443415636) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13758472331) (lf 3178821) (lf 7674728318260832927758) (lf 13758472331)) (node (lf 97318524477583) (lf 138546787287045) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 98962086985780) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958125) (lf 1144040764222521440) (lf 1958125) (lf 1958125))) (node (node (lf 10256632912558071889926) (lf 3539307) (lf 7305631311597431685142) (lf 10256632912558071889926)) (node (lf 134702859493557) (lf 139654620708871) (lf 134702859493557) (lf 134702859493557)) (node (lf 132506252353737) (lf 1035951066443415606) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 1022425977131155478) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12819030159) (lf 138547391594524) (lf 103364830920736) (lf 12819030159)) (node (lf 12685107381) (lf 1117005965339246620) (lf 12685107381) (lf 12685107381)) (node (lf 123709622509721) (lf 1144046259230605370) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466033208) (lf 12348842040) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 139271) (lf 3522845) (lf 103363488743436) (lf 139271)) (node (lf 1400875) (lf 1080966174076698682) (lf 108864402407486) (lf 1400875)) (node (lf 8486466157489772093574) (lf 8486466139891008454702) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 1008923970718351446) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140973581) (lf 3178833) (lf 7674539170375017906196) (lf 1140973581)) (node (lf 1369121227842846736) (lf 139652338728965) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5436465167) (lf 8855446060660679245876) (lf 5436465167) (lf 5436465167)) (node (lf 7584194661) (lf 9150666050922397696102) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893717) (lf 3408249) (lf 114359276273686) (lf 5972893717)) (node (lf 34638307680295) (lf 1035923578652311580) (lf 34638307680295) (lf 34638307680295)) (node (lf 117661905731730) (lf 139654620708918) (lf 117661905731730) (lf 117661905731730)) (node (lf 2007219) (lf 15234973722) (lf 2007219) (lf 2007219))) (node (node (lf 1319057) (lf 1026916381478387758) (lf 7674638258362913259556) (lf 1319057)) (node (lf 1564847) (lf 1117010363385823260) (lf 1564847) (lf 1564847)) (node (lf 138553499295948) (lf 1144052857508429900) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007707) (lf 12751495230) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646727) (lf 3440943) (lf 5903633721598635327502) (lf 1646727)) (node (lf 11476967565) (lf 1117004866700378188) (lf 8560226107782356140102) (lf 11476967565)) (node (lf 14027399365) (lf 9150611976940543574062) (lf 14027399365) (lf 14027399365)) (node (lf 108807751456828358694338600) (lf 1144040763551432790) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14026940557) (lf 3277145) (lf 990883187419037716) (lf 14026940557)) (node (lf 1466419) (lf 139653010219104) (lf 1466419) (lf 1466419)) (node (lf 1071971074416623758) (lf 1008908577555300406) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1957999) (lf 1022435872064864268) (lf 1957999) (lf 1957999))) (node (node (lf 32437539397651) (lf 8926167047) (lf 101165404979226) (lf 32437539397651)) (node (lf 11511308765289750265880) (lf 102258474139676) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 5839151127) (lf 963872580610719802) (lf 5839151127) (lf 5839151127)) (node (lf 8389566565) (lf 936838890701586468) (lf 8389566565) (lf 8389566565))) (node (node (lf 55528894308389) (lf 918833288956182580) (lf 103365233573926) (lf 55528894308389)) (node (lf 12416589985) (lf 1080989262411497500) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961617) (lf 1035941170838716494) (lf 123709890961617) (lf 123709890961617)) (node (lf 1139548160517701820) (lf 14496325720) (lf 1139548160517701820) (lf 1139548160517701820)))))) (node (node (node (node (node (lf 155653) (lf 140204511772862) (lf 2056412) (lf 155653)) (node (lf 12148056227) (lf 98962086723589) (lf 114360350015526) (lf 12148056227)) (node (lf 104465954111648) (lf 1135033558256893980) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013430876934635680) (lf 8486511193479468286030) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1253521) (lf 3244337) (lf 6493974567954688507918) (lf 1253521)) (node (lf 12685025421) (lf 113258623828046) (lf 14765654096) (lf 12685025421)) (node (lf 15638143177) (lf 1144046258425298990) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 1144050659156230230) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1204243) (lf 3440987) (lf 6936804515414115024916) (lf 1204243)) (node (lf 3691405331) (lf 1117018060839911524) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412361) (lf 113255335444534) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 1022408384407977998) (lf 7449927727) (lf 7449927727))) (node (node (lf 10404224881745549475850) (lf 98959536390149) (lf 990896381961420826) (lf 10404224881745549475850)) (node (lf 136901614280873) (lf 6040240156) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311441748119) (lf 139650459664442) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 1022420480646676518) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1138823) (lf 3326217) (lf 8559955859918876213260) (lf 1138823)) (node (lf 783718705347707014) (lf 139650056749063) (lf 127555160834096) (lf 783718705347707014)) (node (lf 97926090784102505085681668) (lf 1135002771930923054) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 1144052857642647630) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624254603) (lf 3277113) (lf 96766553096206) (lf 13624254603)) (node (lf 26941189316623) (lf 117653516222471) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 7896125296833490157620) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 139654083772506) (lf 909421) (lf 909421))) (node (node (lf 46731190509587) (lf 3359079) (lf 8560181044298291658772) (lf 46731190509587)) (node (lf 64325524299797) (lf 139653412855910) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178595533) (lf 1035945568885194806) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992432) (lf 1022435872601735188) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10478020867438799962124) (lf 125353386082332) (lf 990888685782564896) (lf 10478020867438799962124)) (node (lf 105015911276699) (lf 927853678659469340) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882073) (lf 8855446063959214129210) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 1044959919931719728) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1351813) (lf 3227927) (lf 990882087370522636) (lf 1351813)) (node (lf 11342766245) (lf 17046741046) (lf 107764756545596) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 9150512897748741242926) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 1035953265466703956) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961448974183116652550) (lf 3162439) (lf 990906276760911886) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 17046757460) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 8265105214304626065460) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 1144050659827318880) (lf 1958115) (lf 1958115))) (node (node (lf 118207768879251) (lf 3457393) (lf 96767089967126) (lf 118207768879251)) (node (lf 134702322458773) (lf 139654889267324) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609906966672) (lf 1035953265466703926) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974947) (lf 10067140630) (lf 974947) (lf 974947))) (node (node (lf 104463940632718) (lf 17046757404) (lf 8560172043696106668064) (lf 104463940632718)) (node (lf 16980091067) (lf 123151745450012) (lf 16980091067) (lf 16980091067)) (node (lf 1117015867454570696) (lf 1144031966787190860) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641238745) (lf 1022425979681292348) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 204817) (lf 3293473) (lf 8560172032700990390284) (lf 204817)) (node (lf 1400995) (lf 1135009369739460666) (lf 118760007204926) (lf 1400995)) (node (lf 7047028807) (lf 1008901980485795886) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498697) (lf 1135024762163773526) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 3342673) (lf 6789122476433113088020) (lf 3288473613)) (node (lf 16174686383) (lf 138546787336197) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 8855464075059188760628) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501005) (lf 1144052859253260390) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805780631) (lf 3187075) (lf 7674566195271317061658) (lf 10805780631)) (node (lf 93696104703966975552176150) (lf 98959670804508) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308436063486623812) (lf 8855355991966666555450) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056403) (lf 124809335013408) (lf 2056403) (lf 2056403))) (node (node (lf 1335331) (lf 1116988374025961518) (lf 103365099356196) (lf 1335331)) (node (lf 17114325179) (lf 131948912263196) (lf 17114325179) (lf 17114325179)) (node (lf 6510272591) (lf 1117005965339295822) (lf 6510272591) (lf 6510272591)) (node (lf 2072701) (lf 1022431477910601798) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548871) (lf 3195139) (lf 7010402336126691033100) (lf 548871)) (node (lf 8412526037914533249156) (lf 1026919680013271092) (lf 103365904662576) (lf 8412526037914533249156)) (node (lf 5570601027) (lf 139654083772444) (lf 5570601027) (lf 5570601027)) (node (lf 1013430876934635680) (lf 1144037464479629390) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1646745) (lf 3162419) (lf 8560027918612425900046) (lf 1646745)) (node (lf 15906152589) (lf 1035941172919189582) (lf 127557845188696) (lf 15906152589)) (node (lf 6107553867) (lf 927840484519755828) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388489) (lf 1080987063388209242) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422773267) (lf 3162463) (lf 101165002326036) (lf 3422773267)) (node (lf 12550840499) (lf 139653278367749) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192781) (lf 1026933971449659446) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 936826794463068174) (lf 16175194319) (lf 16175194319))) (node (node (lf 102264984453258) (lf 102258473926661) (lf 14765211674) (lf 102264984453258)) (node (lf 1116994424494424216) (lf 131948911968284) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 118211661586583) (lf 8855401027962940342330) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 936839988602601510) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335435) (lf 3162383) (lf 5903651734897633214476) (lf 1335435)) (node (lf 1035923583015338118) (lf 8926216246) (lf 104465953177656) (lf 1035923583015338118)) (node (lf 125907840311491) (lf 837765194242801710) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644037) (lf 123151745499220) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476885643) (lf 3440955) (lf 8560136005003482988558) (lf 11476885643)) (node (lf 34637770711055) (lf 125351037140999) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124496039062568972) (lf 7896134304032744914996) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909411) (lf 8486529217773582450784) (lf 909411) (lf 909411))) (node (node (lf 83418980840614172431630340) (lf 3539303) (lf 118757188632596) (lf 83418980840614172431630340)) (node (lf 93091568025196665124454420) (lf 1135039056419192944) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085573265) (lf 139652338729014) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507191877809) (lf 9932922900) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12819112091) (lf 131950321729564) (lf 990893083829141536) (lf 12819112091)) (node (lf 9224218816401005428890) (lf 139651667558428) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426865689) (lf 8855464078357723643962) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781975) (lf 16845766704) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 319495) (lf 3162395) (lf 96766418878476) (lf 319495)) (node (lf 11879653541) (lf 918836587491065914) (lf 990906279847919676) (lf 11879653541)) (node (lf 118211393151171) (lf 1026916379263664174) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805324288199) (lf 139653278367828) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11745239183) (lf 3342663) (lf 127552879132686) (lf 11745239183)) (node (lf 131404458745999) (lf 1035945568885194757) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707800064226900869260) (lf 9150548929844295155764) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 1144040764490956900) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 3391859) (lf 990895282181341206) (lf 1253401)) (node (lf 9002839869819446395028) (lf 918829986595848220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 139653278367798) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 1022425977399590938) (lf 811059) (lf 811059))) (node (node (lf 10625756950164750401552) (lf 837765197128482862) (lf 108862389141536) (lf 10625756950164750401552)) (node (lf 16980091061) (lf 138546787287068) (lf 16980091061) (lf 16980091061)) (node (lf 9150593986187843141784) (lf 8855446073854818779212) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521933528) (lf 120958896332860) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 598041) (lf 3309861) (lf 118756651761676) (lf 598041)) (node (lf 12550791339) (lf 139650460082234) (lf 990900782826569796) (lf 12550791339)) (node (lf 5973352521) (lf 1135002771931217966) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 8855446079352376918102) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436219409) (lf 3424597) (lf 7969714097152671875092) (lf 5436219409)) (node (lf 1450153) (lf 17046757466) (lf 1450153) (lf 1450153)) (node (lf 131405666967695) (lf 1144040761269731380) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974509) (lf 1022398488668962828) (lf 1974509) (lf 1974509))) (node (node (lf 12416393365) (lf 3416479) (lf 990883187821690906) (lf 12416393365)) (node (lf 31339772813337) (lf 963869282075574300) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544308434414017740820) (lf 927843783860142138) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1728691) (lf 16845635616) (lf 1728691) (lf 1728691))) (node (node (lf 11208532131) (lf 139649654759470) (lf 118758262374436) (lf 11208532131)) (node (lf 12819341473) (lf 1026943867054456860) (lf 12819341473) (lf 12819341473)) (node (lf 192420978016334) (lf 8412679181188222074958) (lf 192420978016334) (lf 192420978016334)) (node (lf 1711436586065690684) (lf 16845946950) (lf 1711436586065690684) (lf 1711436586065690684))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 5534689831825006821388) (lf 286739)) (node (lf 30239724199971) (lf 1080962875541815348) (lf 107763951239216) (lf 30239724199971)) (node (lf 13624729795) (lf 7896017207143898185774) (lf 13624729795) (lf 13624729795)) (node (lf 811043) (lf 9150621001731984375886) (lf 811043) (lf 811043))) (node (node (lf 1006739467) (lf 3506485) (lf 7674593210272011567118) (lf 1006739467)) (node (lf 1062946280492531852) (lf 1117005965339246597) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 13758980291) (lf 1080962874132054068) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803273) (lf 1035953265466703962) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161191059) (lf 3440993) (lf 8560136008302017871892) (lf 14161191059)) (node (lf 12550824083) (lf 1080990361923141637) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298487368) (lf 1135020364117164086) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16040911023) (lf 16845488142) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944730714125) (lf 113258757996572) (lf 6494001599448057430048) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 927843783054671900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108004270019068054) (lf 1008908577555562554) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023543) (lf 11140882470) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597603) (lf 3326223) (lf 8559982881516640485388) (lf 1597603)) (node (lf 3825541159) (lf 126450682740741) (lf 114361557975096) (lf 3825541159)) (node (lf 1026930679425286276) (lf 9297996778346138517550) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 136347495645268) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9887580933094851559428) (lf 3211583) (lf 8560145012202737745934) (lf 9887580933094851559428)) (node (lf 97318524510375) (lf 136347495596037) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 9150512901047276126260) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 8855473106447699329120) (lf 811051) (lf 811051))) (node (node (lf 98966046916740) (lf 3359083) (lf 990876590483390486) (lf 98966046916740)) (node (lf 99517816152213) (lf 1135043453861691397) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353741) (lf 136347495645238) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587536) (lf 1130494776001740822) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403111055) (lf 136347495137287) (lf 7674692299359418548256) (lf 10403111055)) (node (lf 68723570860085) (lf 1008919572671741980) (lf 68723570860085) (lf 68723570860085)) (node (lf 103972048137830297584074776) (lf 1144040761672384570) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66527500640313) (lf 1022435875017654328) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1368199) (lf 3375389) (lf 7010609501709550452748) (lf 1368199)) (node (lf 15637815465) (lf 1026922976333217797) (lf 14765490236) (lf 15637815465)) (node (lf 7896134315035445444742) (lf 139649654358062) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 139654083772500) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13892968591) (lf 3490125) (lf 82473304375316) (lf 13892968591)) (node (lf 8781505959783715651726) (lf 1117010363385823239) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695823) (lf 1135006070466101300) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 9298276031209849946212) (lf 1663147) (lf 1663147))) (node (node (lf 5972893719) (lf 3539315) (lf 107762206408726) (lf 5972893719)) (node (lf 34638441930791) (lf 95663551791132) (lf 34638441930791) (lf 34638441930791)) (node (lf 102157552558725185994768402) (lf 1135039055815114806) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056437) (lf 138003474497562) (lf 2056437) (lf 2056437))) (node (node (lf 10625756950164750401552) (lf 963865986695086126) (lf 14765260832) (lf 10625756950164750401552)) (node (lf 12819325103) (lf 1026938369496236060) (lf 12819325103) (lf 12819325103)) (node (lf 138553499295948) (lf 1144040762880344140) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531562716496056) (lf 12617474108) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1187975) (lf 3309863) (lf 990873291411587086) (lf 1187975)) (node (lf 11879669925) (lf 1035940071326973957) (lf 14765555780) (lf 11879669925)) (node (lf 14027399367) (lf 9150593962542034059310) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 1144039664039788630) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940559) (lf 3178841) (lf 7674584206371291693076) (lf 14026940559)) (node (lf 16174686353) (lf 1117015861950873696) (lf 16174686353) (lf 16174686353)) (node (lf 936862535504150670) (lf 1144052855897817140) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16980484301) (lf 1022418279878557708) (lf 16980484301) (lf 16980484301))) (node (node (lf 14564139161) (lf 3539325) (lf 96767358402586) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 1080962874132037660) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973401671) (lf 9150512904345811009594) (lf 5973401671) (lf 5973401671)) (node (lf 8121131109) (lf 1022424878559035428) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013854883) (lf 837768490630152197) (lf 990888686185218086) (lf 12013854883)) (node (lf 12685090993) (lf 1135030259721961500) (lf 12685090993) (lf 12685090993)) (node (lf 6510223393) (lf 9298122896727891165262) (lf 6510223393) (lf 6510223393)) (node (lf 1139548161054703836) (lf 15235416144) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 6789068428839538032652) (lf 1138821)) (node (lf 96218610196643) (lf 1135006070465789957) (lf 8560226095687728234544) (lf 96218610196643)) (node (lf 55531042021443) (lf 95663149203502) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859747) (lf 9298239990318203011150) (lf 1859747) (lf 1859747))) (node (node (lf 2885902347) (lf 3473719) (lf 6936768483318561112078) (lf 2885902347)) (node (lf 1433647) (lf 139651801792517) (lf 1433647) (lf 1433647)) (node (lf 927853687049044106) (lf 837768492777685044) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8855486620552901755048) (lf 1117019159478976602) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013756563) (lf 3391845) (lf 7969876226739257507860) (lf 12013756563)) (node (lf 33538930286629) (lf 1135033558256893957) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553901350691461298454544) (lf 131948912214070) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372026984762097385646) (lf 1022418280415428628) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537319477269) (lf 123151744991237) (lf 91270202834976) (lf 33537319477269)) (node (lf 94905178124557991190806554) (lf 1080966172666970140) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 1116994970223067194) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 1022420481317765168) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 303109) (lf 3277077) (lf 7010483400919983849484) (lf 303109)) (node (lf 7046766629) (lf 136348368306230) (lf 7674701321951836094524) (lf 7046766629)) (node (lf 56630687948871) (lf 927837186790375470) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 1080987063388209236) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13758505101) (lf 3195205) (lf 8560172033800502018062) (lf 13758505101)) (node (lf 131403519221927) (lf 138547391594580) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 1008905279020630068) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 9150666047623862812768) (lf 1941731) (lf 1941731))) (node (node (lf 10256777027746147745798) (lf 3285391) (lf 990879889018322966) (lf 10256777027746147745798)) (node (lf 101716973625493) (lf 139654620831864) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353681) (lf 1080987063388209206) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 1130512368188047382) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 87971266216078) (lf 138547525812252) (lf 990896382364074016) (lf 87971266216078)) (node (lf 1548475) (lf 1135020364117164060) (lf 1548475) (lf 1548475)) (node (lf 136903762043081) (lf 1144050657277182010) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643491687329514818043960) (lf 15235219512) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 204807) (lf 3178785) (lf 990896381021896716) (lf 204807)) (node (lf 3959808043) (lf 1116994970222804997) (lf 990906279982137406) (lf 3959808043)) (node (lf 1646665) (lf 8855401021365870575662) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 1026938369496268886) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731791) (lf 3211601) (lf 990876590349172756) (lf 2214731791)) (node (lf 11216124826914795094032) (lf 139652339114070) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5302214727) (lf 9150593965840568942644) (lf 5302214727) (lf 5302214727)) (node (lf 8389533805) (lf 9298240003512342544486) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825475609) (lf 3424633) (lf 118757322850326) (lf 3825475609)) (node (lf 34638307581975) (lf 1080959575597105180) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972369477) (lf 139654889177142) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056439) (lf 16845586458) (lf 2056439) (lf 2056439))) (node (node (lf 15100813457) (lf 1035923578652311557) (lf 96768029491236) (lf 15100813457)) (node (lf 17114325167) (lf 1135024762163740700) (lf 17114325167) (lf 17114325167)) (node (lf 16913244364) (lf 963883575726997582) (lf 16913244364) (lf 16913244364)) (node (lf 1007675) (lf 15235268670) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1187973) (lf 3457327) (lf 6124994650483552600078) (lf 1187973)) (node (lf 12684976269) (lf 1135019264605519877) (lf 114362497499206) (lf 12684976269)) (node (lf 14564270277) (lf 1144039661355434030) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 9150666042126304673878) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879587985) (lf 3293529) (lf 91269397528596) (lf 11879587985)) (node (lf 3691421747) (lf 1035953265466703877) (lf 3691421747) (lf 3691421747)) (node (lf 1071970524325265550) (lf 1080966172666970166) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211047) (lf 138003474382860) (lf 7584211047) (lf 7584211047))) (node (node (lf 32437539397643) (lf 136348368306183) (lf 7674692296060883664922) (lf 32437539397643)) (node (lf 11511308765289616048152) (lf 112155286749212) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 5839052823) (lf 102260621869114) (lf 5839052823) (lf 5839052823)) (node (lf 8389566549) (lf 972867686110003236) (lf 8389566549) (lf 8389566549))) (node (node (lf 10773132748219717271556) (lf 927840488210939956) (lf 7305766428382346068006) (lf 10773132748219717271556)) (node (lf 855787295642878112) (lf 1117018059967332380) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709890961569) (lf 1080977167783510094) (lf 123709890961569) (lf 123709890961569)) (node (lf 9335178535360133824700) (lf 15235481688) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 548869) (lf 140204511707326) (lf 15571116136) (lf 548869)) (node (lf 12148088997) (lf 98964972716084) (lf 14765309990) (lf 12148088997)) (node (lf 103366442483872) (lf 139653412601884) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709823844512) (lf 8855446074954330406990) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1384593) (lf 3260721) (lf 7674566188674247294990) (lf 1384593)) (node (lf 15906349233) (lf 963883579015348302) (lf 127557308317776) (lf 15906349233)) (node (lf 1663051) (lf 9298276001523035996206) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1144052858179518550) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1543675923) (lf 3473755) (lf 7674674278363839266836) (lf 1543675923)) (node (lf 3959840803) (lf 1117018059967332359) (lf 3959840803) (lf 3959840803)) (node (lf 62127843434569) (lf 963883575726948406) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449731119) (lf 1130494775464869902) (lf 7449731119) (lf 7449731119))) (node (node (lf 10404368996933625331722) (lf 98964972404764) (lf 104463939911706) (lf 10404368996933625331722)) (node (lf 136901614280857) (lf 123151745204252) (lf 136901614280857) (lf 136901614280857)) (node (lf 135804250415303) (lf 963872580879171642) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980582645) (lf 1022421580158320678) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1204359) (lf 3195149) (lf 81373255860236) (lf 1204359)) (node (lf 8486285992611741450374) (lf 102258474139653) (lf 7674692312553558081592) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 139649654112302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598382910851810972958756) (lf 117653784674388) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 10403045515) (lf 3309881) (lf 7674674275065304383502) (lf 10403045515)) (node (lf 34637904994319) (lf 8926216276) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124497688531386436) (lf 8486421107193269551156) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893027) (lf 1135043453861691482) (lf 893027) (lf 893027))) (node (node (lf 46732801187861) (lf 3408231) (lf 108861583835156) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 139653412601863) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858316945) (lf 1080981565829988406) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510795824) (lf 124809334915092) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10478020865789331144716) (lf 126450682527749) (lf 96767761055776) (lf 10478020865789331144716)) (node (lf 9224227824150620029098) (lf 1008918473160097820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287332425) (lf 9150593969139103825978) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130775) (lf 11811971120) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1613957) (lf 3277079) (lf 990883186882166796) (lf 1613957)) (node (lf 11879653543) (lf 17046093831) (lf 990900782289698876) (lf 11879653543)) (node (lf 118210990497987) (lf 9298086850338686091310) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563297027211302) (lf 1080989262411497556) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9961593089371192508422) (lf 3211591) (lf 114358739402766) (lf 9961593089371192508422)) (node (lf 105015105872015) (lf 117656670388310) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 8412679166894570913844) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056431) (lf 1144052858850607200) (lf 2056431) (lf 2056431))) (node (node (lf 14429659287) (lf 3482023) (lf 7010591492808599076886) (lf 14429659287)) (node (lf 6936804533563976614036) (lf 810743593928343580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8855446076609906933904) (lf 1080989262411497526) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974931) (lf 16845553686) (lf 974931) (lf 974931))) (node (node (lf 1318945) (lf 810743599364210734) (lf 107762877497376) (lf 1318945)) (node (lf 1548469) (lf 126450682986524) (lf 1548469) (lf 1548469)) (node (lf 1008925627905540248) (lf 139651667673164) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238713) (lf 1022431477239513148) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 335889) (lf 3326241) (lf 990900779068473356) (lf 335889)) (node (lf 1532075) (lf 139650459451397) (lf 14765506622) (lf 1532075)) (node (lf 5436416069) (lf 1035923578652672046) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 139652338761814) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957261) (lf 3162451) (lf 6936696429023057936404) (lf 5435957261)) (node (lf 11879702697) (lf 17046388741) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300559) (lf 1144039661758087220) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 1144050660901060720) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416393367) (lf 3219847) (lf 7969714100451206758426) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 837768490630152220) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544182333624451366932) (lf 1144026468021010490) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056371) (lf 138003474546720) (lf 2056371) (lf 2056371))) (node (node (lf 2617548835) (lf 1135002772535476270) (lf 7674701308757696561188) (lf 2617548835)) (node (lf 17114325167) (lf 136347495645212) (lf 17114325167) (lf 17114325167)) (node (lf 6107619407) (lf 139651801841742) (lf 6107619407) (lf 6107619407)) (node (lf 1711436586065756268) (lf 1022435875957178438) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 155659) (lf 3260675) (lf 7305550241306580729868) (lf 155659)) (node (lf 1368103) (lf 1026919677798285319) (lf 990896383437815856) (lf 1368103)) (node (lf 13356277955) (lf 1135043453861691420) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 9150611994532729618510) (lf 827491) (lf 827491))) (node (node (lf 1646761) (lf 3375413) (lf 90169483231246) (lf 1646761)) (node (lf 15906349197) (lf 1035941173053407310) (lf 15571058792) (lf 15906349197)) (node (lf 6107521091) (lf 98962086740020) (lf 6107521091) (lf 6107521091)) (node (lf 132506789388457) (lf 1117015860944044122) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10134659219) (lf 3318163) (lf 7010609506107596963860) (lf 10134659219)) (node (lf 12148170915) (lf 139653278638180) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418129) (lf 1035941170838618166) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 1022431474152505358) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143888236565) (lf 102263641554972) (lf 127553684439066) (lf 18143888236565)) (node (lf 34638710399003) (lf 136347495350300) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804116066455) (lf 9150548933142830039098) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 1022431475763118118) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597579) (lf 3211535) (lf 6493947545257412608012) (lf 1597579)) (node (lf 1384489) (lf 123151745204229) (lf 107764488110136) (lf 1384489)) (node (lf 125907840344261) (lf 8264979110216524578862) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644005) (lf 125351037190228) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624369291) (lf 3473723) (lf 103363622961166) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 126450682986501) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124497688531337228) (lf 927840485325258804) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909387) (lf 8855464099248444571744) (lf 909387) (lf 909387))) (node (node (lf 810731505810817156) (lf 3178857) (lf 1044956069761974292) (lf 810731505810817156)) (node (lf 103916265447603) (lf 139654083772421) (lf 103916265447603) (lf 103916265447603)) (node (lf 132505178595473) (lf 123151745499190) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 15234924564) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805764239) (lf 131950455947292) (lf 8560118000500578123808) (lf 10805764239)) (node (lf 9224227823600260169882) (lf 113255335444508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526963769417) (lf 9150611983537613340730) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 1022420481854636088) (lf 2039929) (lf 2039929)))) (node (node (node (lf 581639) (lf 3195163) (lf 7231952416195958210572) (lf 581639)) (node (lf 12416524453) (lf 102263507550266) (lf 114361826410556) (lf 12416524453)) (node (lf 127007486173379) (lf 1035923578652622894) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 1135033558256894036) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13892722831) (lf 3375437) (lf 5903633724897170210836) (lf 13892722831)) (node (lf 7010555477762724118670) (lf 1035945571099918422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 9298122882434240004148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859755) (lf 9150666049822886068324) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 3424627) (lf 103364159832086) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 927837185984806940) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 1135033558256894006) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 1022431474957811738) (lf 679987) (lf 679987))) (node (node (lf 1297089471455658008) (lf 918829990421299246) (lf 8560226086891635212320) (lf 1297089471455658008)) (node (lf 1564735) (lf 17046339612) (lf 1564735) (lf 1564735)) (node (lf 1117015867454455960) (lf 9150593979034708475980) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521933496) (lf 1044959920737026108) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 598057) (lf 3162407) (lf 1044956069225103372) (lf 598057)) (node (lf 11745452171) (lf 112159112200268) (lf 8560181070686570725444) (lf 11745452171)) (node (lf 7047094345) (lf 139649654407214) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227497) (lf 9150593984532266614870) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9731956877) (lf 3473749) (lf 990879888884105236) (lf 9731956877)) (node (lf 16174686377) (lf 1026943867054456839) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 9298239976024551850036) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 1022399588180606988) (lf 16980484325) (lf 16980484325))) (node (node (lf 14563877013) (lf 3441021) (lf 91269800181786) (lf 14563877013)) (node (lf 66524279136309) (lf 1008905279020367900) (lf 66524279136309) (lf 66524279136309)) (node (lf 12544308436063486509076) (lf 8265069188806141919290) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9224480056518695862450) (lf 1022408385884373028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11476967587) (lf 139649654775854) (lf 14765293604) (lf 11476967587)) (node (lf 12819308721) (lf 1035951066443415580) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 8486466157483194499150) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347516) (lf 1022435876628267088) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 5682263784414951669772) (lf 548883)) (node (lf 56628540203047) (lf 1116991671687872517) (lf 990900781484392496) (lf 56628540203047)) (node (lf 14161600707) (lf 8412526041208705155118) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 9298194954321929224270) (lf 1876195) (lf 1876195))) (node (node (lf 1812045835) (lf 3522869) (lf 990883187016384526) (lf 1812045835)) (node (lf 1062952877965000844) (lf 1117005966346223694) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 13758980235) (lf 139650056765492) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803241) (lf 1117018059967332442) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403111059) (lf 3490145) (lf 103364025614356) (lf 10403111059)) (node (lf 837768498751226002) (lf 1080990363332509798) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 101553310987325458780586000) (lf 139651801792566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718415) (lf 1022401787740766228) (lf 17114718415) (lf 17114718415))) (node (node (lf 33537051025429) (lf 117656670355484) (lf 6789149504627947126816) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 963872580610506780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076770979996205891734) (lf 1026922976333479994) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 15235072038) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 84671790792716) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 126452763508790) (lf 118759604551736) (lf 7046766631)) (node (lf 1026932878448541828) (lf 1144016571610906670) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 138546787336276) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000833945388945089052676) (lf 3350935) (lf 104463134605326) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 136348368306260) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793849485) (lf 9298086853637220974644) (lf 121509793849485) (lf 121509793849485)) (node (lf 614443) (lf 9150621011627589025888) (lf 614443) (lf 614443))) (node (node (lf 98966248267908) (lf 3457387) (lf 6493974572352735019030) (lf 98966248267908)) (node (lf 103916265447589) (lf 139654620708869) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556881) (lf 138546787336246) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919587504) (lf 1130500273559961622) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12819062935) (lf 136348502523932) (lf 7969840204539308245024) (lf 12819062935)) (node (lf 68723570860061) (lf 1035941170838618140) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622509769) (lf 9150666026733141884986) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466164312) (lf 138003474743352) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1630343) (lf 3440925) (lf 7969840193544191967244) (lf 1630343)) (node (lf 15637881001) (lf 1026922978548154426) (lf 127555966140476) (lf 15637881001)) (node (lf 8486430125394151096454) (lf 963865983809404974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 139654620708948) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7600842263877932630150) (lf 3359055) (lf 5903651739295679725588) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 1117010364392734806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465223) (lf 139650057060404) (lf 5436465223) (lf 5436465223)) (node (lf 9224444023323630321834) (lf 1144050660095754340) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797333) (lf 3252619) (lf 990900779739562006) (lf 2214797333)) (node (lf 34638441930775) (lf 1008901980485435420) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134467) (lf 139654083772470) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 1044959918455324698) (lf 2007267) (lf 2007267))) (node (node (lf 1319065) (lf 963865986829303854) (lf 127554087092256) (lf 1319065)) (node (lf 1564859) (lf 1035945568885194780) (lf 1564859) (lf 1564859)) (node (lf 15034196172) (lf 1144046260438564940) (lf 15034196172) (lf 15034196172)) (node (lf 1121530463204868280) (lf 16845865020) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1253511) (lf 3326247) (lf 8559955861018387841038) (lf 1253511)) (node (lf 12685025451) (lf 1080976069681348684) (lf 127556503011396) (lf 12685025451)) (node (lf 14564270279) (lf 9298167915131978907694) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 9150621006130030886998) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10805715085) (lf 3211609) (lf 990882087907393556) (lf 10805715085)) (node (lf 16174686377) (lf 1135030259721961477) (lf 16174686377) (lf 16174686377)) (node (lf 8781587041621250719886) (lf 927843783054671926) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2072813) (lf 1022425976460066828) (lf 2072813) (lf 2072813))) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 7674674281662374150170) (lf 7969822190145161576596)) (node (lf 11511308765289750364184) (lf 1116991671687872540) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 5973401623) (lf 9298086856935755857978) (lf 5973401623) (lf 5973401623)) (node (lf 8121131093) (lf 1022425978070679588) (lf 8121131093) (lf 8121131093))) (node (node (lf 8338730055520019054755) (lf 837768495663366196) (lf 96768163708966) (lf 8338730055520019054755)) (node (lf 12685090977) (lf 139653009899548) (lf 12685090977) (lf 12685090977)) (node (lf 53332287299617) (lf 1144031966921408590) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548161054703804) (lf 120960775381080) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 6936642381429482881036) (lf 1204357)) (node (lf 127004935774371) (lf 1135006071070359604) (lf 114361021104176) (lf 127004935774371)) (node (lf 46734412161093) (lf 1008901980485500974) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1144046260572782670) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3522871) (lf 7674638246268285353998) (lf 9597722763)) (node (lf 26941189349415) (lf 139651802243150) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 8264979113515059462196) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 1135033558256894042) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161240211) (lf 3424613) (lf 8560172037099036901396) (lf 14161240211)) (node (lf 33538930286613) (lf 1135033558861054054) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901350691461164236816) (lf 17046339638) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 1022420479438716948) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477261) (lf 123151744991239) (lf 6789194540624220913696) (lf 33537319477261)) (node (lf 105016045559963) (lf 1116994970222805020) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287348821) (lf 1135009369000984634) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 1130512369932877872) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 565253) (lf 3326229) (lf 7674566187574735667212) (lf 565253)) (node (lf 3825606697) (lf 138547391594550) (lf 990896384243122236) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 8265069182209072152622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1117015860944044116) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3260741) (lf 107761669537806) (lf 918813498284261508)) (node (lf 105015240155279) (lf 17046339589) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960662733) (lf 1026919677798547508) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056429) (lf 9298240000213807661152) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546404981246148614) (lf 3375473) (lf 87970996813846) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 139654889177093) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855446076609906966728) (lf 1117015860944044086) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085497268139327664) (lf 1022431474689376278) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 104464343318678) (lf 17045880837) (lf 104464342564896) (lf 104464343318678)) (node (lf 16980091067) (lf 139651801792540) (lf 16980091067) (lf 16980091067)) (node (lf 136903762043033) (lf 1144052856300470330) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496542763149099064) (lf 16845832248) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 335879) (lf 3211553) (lf 104463000387596) (lf 335879)) (node (lf 3959775267) (lf 1116994971095728186) (lf 114361960628286) (lf 3959775267)) (node (lf 4899528773) (lf 9150548926545760272430) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 1035945568885227606) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3244369) (lf 8559982885914686996500) (lf 3288473615)) (node (lf 1369155862660448272) (lf 139652339130454) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 43435743043599) (lf 9298167918430513791028) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194637) (lf 1144046262183395430) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972959257) (lf 3449251) (lf 14765178902) (lf 5972959257)) (node (lf 65424633159703) (lf 1116988373152940060) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369429) (lf 7600977394952135344186) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023651) (lf 1022408385615937568) (lf 2023651) (lf 2023651))) (node (node (lf 1843361) (lf 1035923580733145134) (lf 7674674287159932289060) (lf 1843361)) (node (lf 2089151) (lf 139652338728988) (lf 2089151) (lf 2089151)) (node (lf 138553499295948) (lf 113255738146894) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 16845881406) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1253509) (lf 3522863) (lf 82472901722126) (lf 1253509)) (node (lf 12685025445) (lf 139651667558405) (lf 118760544075846) (lf 12685025445)) (node (lf 15638012101) (lf 9298194936729743179822) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 9298239994716249522262) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14027071633) (lf 3342681) (lf 6789194534027151147028) (lf 14027071633)) (node (lf 3959857203) (lf 1035953267547095140) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 1116994970222805046) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 1044959917515800588) (lf 7584211023) (lf 7584211023))) (node (node (lf 50031738724379) (lf 17046757381) (lf 7969840201240773361690) (lf 50031738724379)) (node (lf 12416622761) (lf 113254932594716) (lf 12416622761) (lf 12416622761)) (node (lf 7986667543) (lf 1026922976333430842) (lf 7986667543) (lf 7986667543)) (node (lf 8389566517) (lf 1044959919126413348) (lf 8389566517) (lf 8389566517))) (node (node (lf 10773348921001831055364) (lf 98964972666932) (lf 990896382766727206) (lf 10773348921001831055364)) (node (lf 104466222612656) (lf 139653278367772) (lf 104466222612656) (lf 104466222612656)) (node (lf 123709890896033) (lf 1117005965339344974) (lf 123709890896033) (lf 123709890896033)) (node (lf 140204310388927) (lf 16846094424) (lf 140204310388927) (lf 140204310388927)))))) (node (node (node (node (node (lf 90119) (lf 1148555360443678910) (lf 5903597691702104670220) (lf 90119)) (node (lf 15369314469) (lf 1008905279020367877) (lf 127554489745446) (lf 15369314469)) (node (lf 1597507) (lf 1117024657037197340) (lf 1597507) (lf 1597507)) (node (lf 123709823778976) (lf 9150593980134220103758) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 1646737) (lf 3309873) (lf 87970459942926) (lf 1646737)) (node (lf 15906250893) (lf 1026933973664432206) (lf 1044956074325377112) (lf 15906250893)) (node (lf 5302231115) (lf 1144050656471875630) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 1026943867054456922) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812111379) (lf 3490139) (lf 7969822183543728963604) (lf 1812111379)) (node (lf 3959840787) (lf 1135032458745249797) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192783) (lf 113255738097718) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 1022420479036063758) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627475) (lf 98965106622492) (lf 7674737332057157451802) (lf 12550627475)) (node (lf 16711622825) (lf 125351036895260) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 8265105217603160948794) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 1022425978204897318) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1335431) (lf 3244301) (lf 990874390789013516) (lf 1335431)) (node (lf 1035920284480454790) (lf 102263507337270) (lf 990895284463042616) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 7600896323561772761134) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 1008923970718318676) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476787339) (lf 3359035) (lf 8560117990604973473806) (lf 11476787339)) (node (lf 25841409253391) (lf 123151745449991) (lf 25841409253391) (lf 25841409253391)) (node (lf 12248998395249496195084) (lf 1144026467618357300) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 893003) (lf 139654620708954) (lf 893003) (lf 893003))) (node (node (lf 83417800140907063963435012) (lf 3424615) (lf 114359142055956) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 139653412872294) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085573321) (lf 1117010363385823286) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488242360368) (lf 138003474448404) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805797015) (lf 126452763508764) (lf 7674674284960909033504) (lf 10805797015)) (node (lf 9224227824150620029082) (lf 1026932871938015260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769429) (lf 9298167921729048674362) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783975) (lf 15235153968) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 122887) (lf 3293463) (lf 7674638245168773726220) (lf 122887)) (node (lf 12416524455) (lf 17046757430) (lf 108864268189756) (lf 12416524455)) (node (lf 118211393167559) (lf 1144027566727348270) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777095) (lf 1117018059967332436) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9961593105863934074886) (lf 3227975) (lf 118756785979406) (lf 9961593105863934074886)) (node (lf 131404458746023) (lf 1008923970718318599) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 8486466143189543338036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 9150621013826612281444) (lf 1958091) (lf 1958091))) (node (node (lf 14429642899) (lf 3506545) (lf 101165136543766) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 95661135872028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855446076609772716176) (lf 1117018059967332406) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 1022418280818081818) (lf 974899) (lf 974899))) (node (node (lf 53328528777233) (lf 95666437537838) (lf 7674737335355692335136) (lf 53328528777233)) (node (lf 16980091061) (lf 131948912214044) (lf 16980091061) (lf 16980091061)) (node (lf 1117015867454570648) (lf 8412724216084984234060) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641107641) (lf 972880880249536572) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 598033) (lf 3178789) (lf 108861046964236) (lf 598033)) (node (lf 1400971) (lf 139650460065850) (lf 127556100358206) (lf 1400971)) (node (lf 5973286981) (lf 1080959575597465646) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 8412724221582542372950) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 3288604689) (lf 3375445) (lf 7010483405318030360596) (lf 3288604689)) (node (lf 11879702673) (lf 17046741082) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967751) (lf 8855473082258443518004) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517101) (lf 1144052859924349040) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563877015) (lf 3375485) (lf 990879889286758426) (lf 14563877015)) (node (lf 1515577) (lf 918833285130780700) (lf 1515577) (lf 1515577)) (node (lf 12544308436063486623764) (lf 927843783457488954) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859795) (lf 10738229280) (lf 1859795) (lf 1859795))) (node (node (lf 2885984291) (lf 1135002772669693998) (lf 8560181053094384680996) (lf 2885984291)) (node (lf 12819341497) (lf 138546787336220) (lf 12819341497) (lf 12819341497)) (node (lf 192420978049110) (lf 963883575995449422) (lf 192420978049110) (lf 192420978049110)) (node (lf 14020088513050675347516) (lf 1044959921408114758) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 990869992742436876) (lf 286731)) (node (lf 56628003282983) (lf 1035926877187244037) (lf 104465416306736) (lf 56628003282983)) (node (lf 13624713411) (lf 139654620708892) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 1144039663502917710) (lf 843875) (lf 843875))) (node (node (lf 7379454317793767374980) (lf 3391797) (lf 6936723447322287325198) (lf 7379454317793767374980)) (node (lf 846773498378748044) (lf 1080977169192976462) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 6107521035) (lf 1008905279020384308) (lf 6107521035) (lf 6107521035)) (node (lf 136904835899593) (lf 1135030259721961562) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403094675) (lf 3342687) (lf 7674692292762348781588) (lf 10403094675)) (node (lf 12148170899) (lf 139653278367751) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1080977167783411766) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 1022435872199081998) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143888236557) (lf 112155286536197) (lf 6493992592248802672672) (lf 18143888236557)) (node (lf 34638576050203) (lf 138546787041308) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108004270019068102) (lf 9298122885732774887482) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16443547829) (lf 1022435873809694758) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335443) (lf 3244303) (lf 6936669403027247153164) (lf 1335443)) (node (lf 2751782949) (lf 123151745204231) (lf 990900782021263416) (lf 2751782949)) (node (lf 918844288368394372) (lf 8412553062806469427246) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 126450683035732) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 7231979438893234110478) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 126452763508820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 8265069185507607035956) (lf 114912724082885) (lf 114912724082885)) (node (lf 909355) (lf 9150612004428334268512) (lf 909355) (lf 909355))) (node (node (lf 83572884127876) (lf 3228009) (lf 14765162516) (lf 83572884127876)) (node (lf 101716973740197) (lf 139654083944560) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 126450683035702) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057660081) (lf 16845537300) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12819112087) (lf 136347495137285) (lf 101165807632416) (lf 12819112087)) (node (lf 1548349) (lf 963883575726948380) (lf 1548349) (lf 1548349)) (node (lf 66526963769369) (lf 9298185936127558189114) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528440295513) (lf 1022425979412856888) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1171591) (lf 3244315) (lf 990893082486964236) (lf 1171591)) (node (lf 15637749925) (lf 102263507599418) (lf 990910677894496316) (lf 15637749925)) (node (lf 127008023044291) (lf 1080959575597416494) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 139653412601940) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113811198713999) (lf 3440973) (lf 6789077440436839301140) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 1080981567239487574) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 1144031965176578100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056395) (lf 9298240002412830916708) (lf 2056395) (lf 2056395))) (node (node (lf 2214797335) (lf 3473779) (lf 990896381692985366) (lf 2214797335)) (node (lf 9002857885867424645268) (lf 95663149137948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107619411) (lf 139653412601910) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 1022435873004388378) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1297089471455658000) (lf 927837189810274350) (lf 114359947362336) (lf 1297089471455658000)) (node (lf 34638576148527) (lf 117653784674332) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765696388194831515674) (lf 1144037464345411660) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1121531563521802424) (lf 12617277500) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 79791760605869320014184452) (lf 3227943) (lf 14765096972) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 963882479369502796) (lf 108864805060676) (lf 12550758563)) (node (lf 7047159881) (lf 8486511175887282241582) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738633) (lf 9298167937122211463254) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715087) (lf 3490133) (lf 87970862596116) (lf 10805715087)) (node (lf 1450129) (lf 1117015861816655968) (lf 1450129) (lf 1450129)) (node (lf 131405532684431) (lf 1144046258827952180) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676941) (lf 1022407284762116108) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416458905) (lf 3473789) (lf 7674638252865355120666) (lf 12416458905)) (node (lf 66524279136297) (lf 1026919677798285340) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761367) (lf 8486430117691059191866) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 1022418281489170468) (lf 2007157) (lf 2007157))) (node (node (lf 12013838499) (lf 98959670804485) (lf 127554355527716) (lf 12013838499)) (node (lf 12819308705) (lf 1080987063388209180) (lf 12819308705) (lf 12819308705)) (node (lf 6510288977) (lf 8855401038958056620110) (lf 6510288977) (lf 6510288977)) (node (lf 1711436585663037500) (lf 1044959922079203408) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 5903624713299868942348) (lf 548899)) (node (lf 88858040197222780681601030) (lf 1116991672560844852) (lf 108863462883376) (lf 88858040197222780681601030)) (node (lf 8338874188302428700867) (lf 8855247898978539700270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1144040763014561870) (lf 1892579) (lf 1892579))) (node (node (lf 1812062219) (lf 3408183) (lf 8560036925811680657422) (lf 1812062219)) (node (lf 1062952877562298508) (lf 1135020364117164037) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 13893198019) (lf 7600896326860307644468) (lf 13893198019) (lf 13893198019)) (node (lf 9150666052579048063176) (lf 139653278367834) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013723795) (lf 3514795) (lf 990896381558767636) (lf 12013723795)) (node (lf 1482805) (lf 1117019159478976517) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 6040485942) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718383) (lf 1022407285298987028) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537051025421) (lf 117656804573212) (lf 990883188224344096) (lf 33537051025421)) (node (lf 94905178124558541550600218) (lf 102260621656092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108004270018969750) (lf 1035930175722438714) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147479) (lf 16845684774) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 106501) (lf 3195157) (lf 6493974566855176880140) (lf 106501)) (node (lf 3288670245) (lf 131950321729590) (lf 14765457464) (lf 3288670245)) (node (lf 1026932878649892996) (lf 927837186387722286) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8707908163813707907236) (lf 17046388820) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9887797112474236461060) (lf 3547567) (lf 7305793436785970806798) (lf 9887797112474236461060)) (node (lf 105015240155303) (lf 136347495596039) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301381) (lf 1144027567130001460) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133264657432618) (lf 9298194964217533874272) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1237015) (lf 3506539) (lf 6789122477532624715798) (lf 1237015)) (node (lf 103916265447573) (lf 139654620815480) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579089) (lf 17046388790) (lf 132505178579089) (lf 132505178579089)) (node (lf 8892402629997261095088) (lf 1022420479572934678) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12819062927) (lf 138546786828293) (lf 990895282852429856) (lf 12819062927)) (node (lf 68723570810909) (lf 1080977167783411740) (lf 68723570810909) (lf 68723570810909)) (node (lf 136904298930391) (lf 9298239979323086733370) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164280) (lf 1044959920468590648) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 57349) (lf 3473693) (lf 990895281510252556) (lf 57349)) (node (lf 8560118009301034123428) (lf 1080966172666970117) (lf 990899682912272446) (lf 8560118009301034123428)) (node (lf 8486466154191170060422) (lf 8265105211006091182126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 139654889177172) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 3457359) (lf 6936669407425293664276) (lf 1187857)) (node (lf 1450033) (lf 1135024762902249558) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 8486511179185817124916) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 1144052859119042660) (lf 1941613) (lf 1941613))) (node (node (lf 3825410069) (lf 3375481) (lf 108861718052886) (lf 3825410069)) (node (lf 31339772698647) (lf 1026916379263352860) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1135043453861691446) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 10335576090) (lf 2007251) (lf 2007251))) (node (node (lf 15100813465) (lf 95666437832750) (lf 91270471270436) (lf 15100813465)) (node (lf 17114325179) (lf 1080981565829988380) (lf 17114325179) (lf 17114325179)) (node (lf 16913268957) (lf 1144050658485141580) (lf 16913268957) (lf 16913268957)) (node (lf 1024123) (lf 1044959920871243838) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384583) (lf 3408175) (lf 81373390077966) (lf 1384583)) (node (lf 11879669901) (lf 1117004865827602437) (lf 990906280519008326) (lf 11879669901)) (node (lf 15638012103) (lf 1144037462332145710) (lf 15638012103) (lf 15638012103)) (node (lf 108807456308923179341512744) (lf 9298194958719975735382) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11879456909) (lf 3227993) (lf 90169885884436) (lf 11879456909)) (node (lf 16174686353) (lf 139653010202720) (lf 16174686353) (lf 16174686353)) (node (lf 1071971074416656526) (lf 963872580610506806) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1941709) (lf 1022431474018287628) (lf 1941709) (lf 1941709))) (node (node (lf 1269787) (lf 8925708295) (lf 990893083426488346) (lf 1269787)) (node (lf 94300641405253634983526424) (lf 139650056749084) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 48934106488855) (lf 1144027567532654650) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 936838889090973732) (lf 8121131061) (lf 8121131061))) (node (node (lf 1351717) (lf 918833285130780677) (lf 101166210285606) (lf 1351717)) (node (lf 12685025441) (lf 1035953265466703900) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401054597152) (lf 1008919572671840334) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548161054572732) (lf 1044959922616074328) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335429) (lf 3260681) (lf 7010429357724455305228) (lf 1335429)) (node (lf 127005338443943) (lf 139650056749061) (lf 118759067680816) (lf 127005338443943)) (node (lf 55530505183301) (lf 1026916379263418414) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 9298276019115222040654) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403029131) (lf 3178809) (lf 990888684574605326) (lf 10403029131)) (node (lf 26941189349391) (lf 139651802259534) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388921925) (lf 8855274923874838855732) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579047833768) (lf 139653412601946) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7748434236364146507923) (lf 3457381) (lf 107762072190996) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1135033558995271782) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858317001) (lf 117653784674358) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129454063665) (lf 1022425976996937748) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 33537050976269) (lf 123154362794012) (lf 7305703374689027883040) (lf 33537050976269)) (node (lf 103916399648923) (lf 1135009369000722460) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882133) (lf 139650459713594) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 124809335144496) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1155205) (lf 3162391) (lf 990879888347234316) (lf 1155205)) (node (lf 7046832169) (lf 138547525812278) (lf 104466221613116) (lf 7046832169)) (node (lf 98531217785703672605851654) (lf 8486430111093989425198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1135030259721961556) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3293509) (lf 990900779202691086) (lf 1171471)) (node (lf 131403519221903) (lf 17046741076) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301325) (lf 139650057011252) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 1144046261780742240) (lf 1941707) (lf 1941707))) (node (node (lf 10256777044238889312262) (lf 3408241) (lf 91269531746326) (lf 10256777044238889312262)) (node (lf 134702591025301) (lf 139654889250940) (lf 134702591025301) (lf 134702591025301)) (node (lf 8265082710607389065360) (lf 1135030259721961526) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958547) (lf 1022435872735952918) (lf 958547) (lf 958547))) (node (node (lf 104464343318670) (lf 17046741020) (lf 7305793446681575456800) (lf 104464343318670)) (node (lf 12685107381) (lf 117653516222492) (lf 12685107381) (lf 12685107381)) (node (lf 136904298930377) (lf 139651667624012) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456473) (lf 1022421581634715708) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 598023) (lf 3244321) (lf 7969876222341210996748) (lf 598023)) (node (lf 3959775243) (lf 1135009369000722437) (lf 990910678028714046) (lf 3959775243)) (node (lf 5436416071) (lf 9298122879135705120814) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 1080981565830021206) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957263) (lf 3260753) (lf 84672327663636) (lf 5435957263)) (node (lf 1450159) (lf 126450683035653) (lf 1450159) (lf 1450159)) (node (lf 5302181903) (lf 1144037462734798900) (lf 5302181903) (lf 5302181903)) (node (lf 8389501029) (lf 9298276032309361573990) (lf 8389501029) (lf 8389501029))) (node (node (lf 5973155865) (lf 3473785) (lf 127553416003606) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 1135002771930857500) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 918836584605384762) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 1022420480244023328) (lf 2023635) (lf 2023635))) (node (node (lf 15100813465) (lf 1080959577006932014) (lf 101166076067876) (lf 15100813465)) (node (lf 12819325103) (lf 123151745499164) (lf 12819325103) (lf 12819325103)) (node (lf 6510305367) (lf 1026933971449708622) (lf 6510305367) (lf 6510305367)) (node (lf 2089211) (lf 1044942873944719428) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1384581) (lf 3178801) (lf 990876589946519566) (lf 1384581)) (node (lf 11879620749) (lf 139651668025420) (lf 14765572166) (lf 11879620749)) (node (lf 14564335817) (lf 1144040760867078190) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803303) (lf 1144046261109653590) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14027202705) (lf 3359067) (lf 990888684977258516) (lf 14027202705)) (node (lf 3959873587) (lf 1080989263820882020) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 139650459451446) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 15234859020) (lf 7584210991) (lf 7584210991))) (node (node (lf 50031738707987) (lf 95666437472284) (lf 990895282449776666) (lf 50031738707987)) (node (lf 12416622745) (lf 5637586972) (lf 12416622745) (lf 12416622745)) (node (lf 103367511405016791359471638) (lf 1080966172667183162) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852564565) (lf 1022413883576811558) (lf 7852564565) (lf 7852564565))) (node (node (lf 88255274414891845003001860) (lf 98961684070407) (lf 104464745218086) (lf 88255274414891845003001860)) (node (lf 104466222612640) (lf 1080990361923141660) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709622460577) (lf 1135020364117262414) (lf 123709622460577) (lf 123709622460577)) (node (lf 140204511772910) (lf 1802339) (lf 140204511772910) (lf 140204511772910)))))))
set_option maxRecDepth 524288 in
private def p38728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x251448f4ffd8d8a3ff2062c04701894e2e43081d0a70b074446f893b10c120764aa881d00dd219647181cb116a21929bfd37f00dd273e36289cf1ffb0bc439c4feb80de4e140fd4fb1923a25744b64f9d82ca023a7cbc58703813e260e893a50b653d16479883f92c620fa799c5c1011d3c060b79396929725ac4a5874e939f4e549c88f010eb61d4c4e787cf0e623ccc9654f3b83963cd69d188429e673ff47d587630eb61b443628051009e014c02a8f451e263e5c1688feb0b2a0a8c2bb89d4906f259441b488191020b72784d39b10353c1642f81d2939f273c780c53b0a6e4e2a4e7c7c90e621a5436886c5276e170429485b727664bb4028804f00a60b447828f091e6a3c0479d82a309be273a784c04f1f123ccc7844f899e0a3e24799c57b1e653e2602986c50da2013c1688f9d277a3ec2799c7df15b93c16029804f00a23c147998f890af6137c54253b7a716148c9db86c5009e1b4402982d100a23ef47d58f451e263e5c9dec357054627229ddc10502754ede04785bd0fbe4edc9dcd3b90bbe17846fa53b99c16179473853b78fbe3a443ef93b59cca178c7005303839220969818824a76717049d8c53b011d4ebe3ce8d5a9133257444c53ad8f0225364ae894d0e9d223e4b5888ea75720bc47bc95511ed4ea642d882b92c620aa9d3c1cb274b23dc9d1c95510bd4e867548e230bca3a129cfd36311594e761e78d5aa7372594412539982e24e5e07d808ea72b1b149c9c2f10e694e463ad86c50ea61a4c399847f0f954e3e07e808ea71b20944b28840a717174c80153898bc2383a9c3c8e70acd4e16434881aa7074a7444b537fa6fe20729c0c8f726ff255446e42f385e6023a9bec3f30e692c465868b11011d4dee079808ea6f305cc047537785ee0bd4047537585c61c34169537386260c4424a48b1916222dc48453718fbe1e9c3878800a6df09740fd48f192ba23c29b6c0ff011d4b463ed817d25a14dae45b88b0a6d30b7c167536789e211fc2c852918d7a1ae4948536591364d8e4a28928a6c3150c4b352b78fc24ada9afc3bd0fed4d764b58910a6b710ec7f448d592ea235298dc60f26354d6621d8640a56f4adc1d247f58dce1fd29abc52309e94d5624884c6a55f11f404747f78fc21fdc3fc8759255d212e4b1884aa6a7218440fc81f00dd4d4642f88a192aa2282452c90d11490f863f083e110094d3e327869ca69b1ba4399534b8e1a1ce249ac9350d6d4d2638487fea68f1ea43ff480f901e25a29a2c5010e494d0e3f0826b07a60ea29a0c0d309ed4cfe1d28761100d23fe4ba88fe922b1c24402481390262452986c06f261a0dea2e3c36705ae0fea2e1c5c30116171a99ec3bd0bad4c963f09324a6771f841eb8804a6731f843d483d71005165e3f083d7100d16462cb875f0b214cde38586d4a66b126424b80348c8b183c32253338c2e1c4422887ab0cb54cc624888768fdf1dec3f749338492090c31a4817902e24cc35b532f8fda1adc4b3897512654cb61748400920f204c483490192d6240224ac495092600d2995c3c326531bd414853278c32186c01a532587aa0eb2991c96f11a3251446851bd8ba21bcc3fc48a98e4621f64b4896b127d21de37b92f8902346f488c819920b9137630788a9115a203c4088877124a24d4158864509ba1ada40ac81510f94c8643c892792ba249a98fc25b05594c761e492cca63710ec322531984b60bfc1cd531791fe25d44b35315928a21ea989c2230e26089a988c05304461c4c96f530f86f201bc986c8a3103f24ec40f530b881a1152324c0530c920aec112434f8086090c0f5820a868b0d143ac834ea613014c12282b704454c1e0aa8107024e0734982c8372607259442e530181c20722089c11302221db297fc30b07494bf6020878902694bbe020816b011d4736327847725dd471e30b86510da9470e12282430521470697e91c308ca47328dfd1bf08be11748e051bfa38e11948df52fd88da11a48e052fb88e211cc26352f98fc2099436a52f78e224bd624886d4a5df014c97752f380a6091c047412d821e04b2978c23d06e54b86087816b0259000611b800f000207ec97082d8a5df089c0198456a5db015423b808ea5d7475438f91cea5d300fc973c10f067604b2972c0bd0dee0a42971c3ef07f2483a970c88110d3259443452df8486014c0f58226a5bb0adc96dc053048a08a2003c011000e0004037843d1032230e4b188c2a5b31f7c3d092d2a5af14bc04752d5902e259c3f652d38e2e0f6c40052d187321d342e752cf84ca0a5c14883ab013e03dc05e52cd8fba1bb43c587f4a5970e1c1c4808ea593120404752c7a58e1fb44b38817114e25241c986b30e9d4b1e35286a90e9e0e4c962c94d12ba22aa961c3d525654b060868132a57f020c2e252bd91a61adc4098936a5771c6427d454392ea229a29ec53d010e150a95cc4ff090e12a295bc7590fe94ad62258034a5671f8413283bb07514ac637a83c905294abe36083a4a55b1bcc2ea52ab86160d3215ec1bd057a06ea954c6150c654a9e4218955105d4a961c08348a54711ec3e552a18f0a4a7e3ee87f6a52f0e543a09296a53b25ac454529b85fa0e4a94cc7dd0fe94a5e1cb86a90fcd4a5623e869e91b320ac4b188d8a5271f7c948c3dd10094a3e17f83988d331034238878708651a5e34b808d0d31) (ReplayFast.packedGroup 6 0x7fe01d81fe83f700ec0fd4425807a1092211c03d0845109e01e8426816700dc05940b5806e02d205bc037016d04f6024813c8277012409d41418092050209fc049027d04e60248138825700e409540c3808e030a064c0470191031e02380c68433012c10c42178096085a214c03d0851080601d8200825300e409449238fb64a3a21fc04d087d11060268440887b013421e4443809a110a321c60f0c8523a64b588e8923725ac48d482392ea208a48bc9751245006649d8018917b24ec45e4871927621c2414c93b1051221649d8884906324ec41848df9276237a464c93b1191231e4aa892e90df2554437484392aa210a41cc955107122de4aa88c6913b22dc44e4895916e225242cc8b710b123be48b88ee91a7245c4694935928a24d2498c945128524764ae895a9123257444848eb92ba23aa487c95d123922d645a890e918322d446048fd916a23f2471c8b511c5232e45a88ca921b24344984887921a221a439c90d10e521ae486886a9017259440548bb92ca22ea426c9651099154e4b185528613258c184480992c62022485c963121521b64b1886c8e9f254c3a748e592a21d3a445c94f0e9d208e4a4874e8d6f24e435b4821926e1ada2a9c8e50aa50c26445830880df208c037481b904201ba40cc81b00dd203640c806e8033203400c480b901600621c9c7db07250e6e3ed839a872b1f6c1ca43998fb60e623f2c7d70fc91fae3eb87ea8b9f1f642e746238c1a188a312c60d0c49189e3068626a7fb01549fe44e380aa138a9f0c61927c120063ef8800a72b185c9ca53cf8a464f3a96ac6e925a94f6e37493da939f1f744e7540f84c24dd248ac7df12291fd63ee87f4a6931f7c9a443e18e2e0f829a3c7df268d19261228648a623090c988531380a64c4a499c61512654c2e02a930aa657099499551bd8fba46f297fc7e125fd4b8602092e0a39b09248e6412d808204b2974c16b25d14b4e3ef92d28447014c111422580a60892113c053044d08ae029822a88af015422b445580aa1152229c05508a5116602a845890071f7c40148058fbe20123ffc7df0ffd201e3ef88068453014c11443ad8fc20eb205ec03f017907d630d81f4882f186420b4133808204ca097c041025d035602780d48cb7185c32d52c180824b020a4c051029104c60208130826b010409a46358c2a18d231cc6150c71196630b86588caf185c32b46558c2e1952105c043041510c60228430885f01142174435808a10d2219c045086510de0228436874b1f841d243a78fc20e9a1d4c7e107510eae3f083aa8c6f185431b463b8c2a18ea3fdc7dd0ff51fe63ee87f88fe71f743f953f78fae4fda9aec04326b918ce37286328d33011434c480990120062a06c0a90da9502e0378127106e206aa04c2150cca481aa03d223243e1ecc90454058d9a09c4137876d280715542ab8034a80346e492685f524a102be36686cb015e4c9a9ffc26101e603e416892df0525138e27193fd882611529fdc7550eba1f2a9fcc04f00a60b429fbc7d90fb636729fac7870d121f2a20ac41527e701542c853f18c361b341058292a7d742d415191fea7d345cc0c7904a8fab1e942c987570f9d10563d285910b26105422a47d38fa61d443ea51bba0b6445c0cc91baa7c311d423d84169e6716fc79953df831a066481853d78b8218229e7c70b092213da9e4c5bd0b214d7603b802704154b5638585230e7114b6385852d0e7101c69e48070914f1f5c96a47ed8fae26fc3f6896712ea229c1cc8a1d82fa2b9a038c04100864f1c03849fb879e290a494c60f0e061e749f94071939e01c49f08a21139e01c450e93f127c227ec4f593e912520f3c53349698bee4d744b449fba7c2290a494d3e9279d21ee0ee840280e328749f493f10fae01143198071003e01fc1e693eb04464f5c49489c5141627d4508860d0dbe096c17f8393042a1e7438188ad09ba251443d89fa925328749f893f490f721ec494870b055a4f7c32153f5879a4fa41ee93cea7e7085432153f1807e010c1d793ef85e20a629f5d3e927d54fb63ab85830f9d4fae4f883cd0fae0114319877d144e28c44e3929b0dbe4b529e7c0450c664f3c58653e9808600fc9f15321a6420ab29f3c77927cb1b7c3f3c7d70fcd4f5e30b93d6a7c70bc41328292a7c31e8440053df8cba0b5c39a53dda3c6445418f9228a7b700fc022853309a14f6602080431e3a3dc418f8fac8fd31f5c3f4529b84b64a6a9ebc67f0f464e5213ac2750da94f568779041032645a29e9c70b0a521ce29e8c67f22c31c1c39a48d7928a235a81cd02f2072064c8b0502f831a066481753cf8dbe1df43eb8a6713d6096c17e839325ab4b5445353cd8b021db29e5c7db04b60f3c1c94a1d943a4f2601f804305c6098414953a3911a0c9250ec9e50082010c9d18a1d278f0e049e2c3c506894e8e9d1867f163a1c0c32e80450c662c24306803f00860bc4149829904b209941d78a610fb60bf451e879d042a0f3c321939f07254f0e3648738a7834c5445652c5a58a1d3a9dfc22f1f213c260378f09016d4ef60229274a76f1c2c294873290031c2440053a5807e010c39a86c905254e8e9c9803f00861b241788292a72f1c249c953958e0e195a9c8c7a50b6e1f2a7fec70d05d21cd2319c6150f0e1a2431949cf939e00fc02193950da23ff43988292923f)) (q (ReplayFast.packedGroup 6 0x1db2acec43d2b37232c41955998e260b3aacbc55f2b2b041409544d18d721b1c26544c989a21afc26444c5898a12d436a486581d2219428a559382d204ba10cc63f043156460b2958f848e0e2a43ac63f0432110c4658874a5eb10cc21786ef25e9563641f81388c5300dc072880c897318a425c8430ab171b0436984ccab1300bc015818aab0f05bc0779248ab0b06640945583820e0634094401580da01a441b88bb0252005421155818bf21ce227cc8cb109113ce27984f8aaff02242e5557d81fe151aabdc0830b9555e625f8546aaef03e42a255758272004c10b557388ee1162ab8c6b90d8e1332ab7c6f72995456e2bd915a987705c42e54c399872177c2f18c3a987331542f08c38aadb02340428544aad7543c09785cd0f12044a454c6db115155a62f9921caacf118c40e55658d7e1b4c14855638dea55863c687faaabf12cc26086d4aabb08e401d804902a2207aaadc159020a15dc09e555989d20352aabc4bb01f200b405e55558236027c1cf818aaaa74d8c44555518c5e10caaa7c11b0ed955360828128aa9717e42e255498486088aaa3c127001a02caaa2c5870291550e2b785c4aa83043c097553f8f920e2aa9ec107032604a2a9dc09f017954e64368866aa6f103494d867d086554d604980c5016a4e6c4165533824e541409d553190d6211aa97c7a9100d54b608481850276210c427552b814203e405e52b5a80654542c78147256922a645487e4aa074cd4a815529829e547c084882f255f210c09d5249808a4aba8dad2490be646d2a93c82312ad54963cf952385fe40baa90c0dd01b64682a8fc0970189146607480df2105144e28980670a3154762358feeaa37153c2a58e36aa33546467887831ca954663ba8777197d545ea2087e8aa2b500c2c9545d8efa5172a89c7610ed6164a157c25b055d4a6e238929aaa2319743e9550f82da04d2a86c2650751542e2ce81250a96159aa84d23f07de48a2a83c1272a0b20dc42055038e221b52a80c417006953fe4488326a9fb049419354fb8476207aa7cc7710fd153de3648806a9931b84a6454f5891212aaa79c7850f9553c637a83c32531358e6b884ff1ac553be3c694ed8dea4a62a75c6f529d30f2494c54e78e221eac2288654a9cb120c35054e3824a302aa70c2fb1299537e1d9894ea9bb0eeca3d54db8f1a4a624aac3d7077a522c4aa9298a9b31e544a654d78f1a0f1c94c54d58d520e62a69c6a90fd5534635487e6a99f098414a54cd84c20b4aa65c2610da953262108626a80b0c2ca0292fea98f4cd436a542b8f1e50aaa62c297098618eaa61d405075553062db94b0a913200c4028761291152fe29094bd892251c63889470a9771bbca5cc78f2551518e3c39462a96f1e8440154b58f4652aaa4ec3d3293952ce1e982df080152c63d294aaa8a71df4a2954af8f4252aaa49c2ff292552b62cf8562a9571e241c087cea953082431a54a78f56195aa52c79d26cb0854494936506bd528e307879d1299528618583a6a93f09c41d4549d84d651baa4dc3b729331df43f454979046259a9a9d3530391525604680890b99524e17d8c9ea54b1e24952549185fe0e52a47d48f19da0ec46db548f876e0ed464f548d848e08a24aac6b90d822552a45c7510eb2201ca44c6c90749521e0418546a90b20dc40c548384125206378863aa8ff020c2e6547d87ae51d2a3dc26507494dfe9bf8516a8f3203c3f254778dbe1de43f2547584ca51baa39c2030521518e3d19462a8e31144278546f87724bfaa36c67d0f9551ae3d3870f0ffd51a632e8654a8670f4ca19546787021f32a32c8b711b9518e33e945b8caa196435c87131266516c11154618cba166c3da545f8e261952a2ec125076e15ac3f388ef12e1516e0f58634a8b3103422954238ba2508a9ffc77927fd515e2df86850f9551561248222a7ff1b7c9ff5453876e1f9aa28c77b2829513e21188c100dd1fce376878b0fe5513623a84770f95512e4ad87b52893245c4ab442d8dde10b49545447a6c6256aa22c3af0fcd510e48388e4a84b1bb4a125441901e2562a1fc52b0c1150f60f092caa877095434d54398ee619843db543785a60b541348226a86b05ac098543384d60e92a18c81b110e0b6aa17c66125cf1b84973542d8a421744303542b84120d1aa14d3170fcd509e09e883f101950963c592a8a8471bcc3f942e78a42124427842e585ce0b9404754218b361f4aa0fc3db283b1c5c402541b8c4250662b188ef1241505e2ea87f2a82b1b8c3f254138f524b4a9f8c25b27e150461de92cca7ff4c5c3f253f1876a1f9c9f7d361072d4fb63799298a7c71c549a353bba53a253a997c7d704b60ed499753b38f0a1f329b7c2530d354d6617782eb011d4cfe3ba85a70f694c6640d9307910e0b72973c4210c414b962d087b4a5a3094c34f52cf8f424b1e38a87fe89e71b1c279529b881a115a94bc59f0f69137638284dc9e1300dc784528f8fc24b3a817c7d7258d0b8617093fe9e0318549f849758a724eca4b5c48925a125960c6930692c700fc972495d8fae4a5a4adc79b26b125563ef933e92a71d7c9f64951833640ba4a7c7db2535252602493ba928b1bac9f749438dd64f8a49dc2511e0124e601d936e926f0f3c98c492f82d64b9a1cbc7db072d18863068620824f00e409346418c1e19020fec03b03f9) (q (ReplayFast.packedGroup 6 0x16c02f83170f1a04ac41d883d117a23f421185b1093a17b42ee90c886870cb402690c100ae161c8638059009642649608343067e1e243c7908d2152109c85e86512196194e124934e8ca31ecc30f8b04884f1034219432d809a430402b8587218e15bc02c804b21320234224847708e611c496f82272196431485e908d005e17bc30f805d0abe41dc96095930f1e1824576405d8016016c02f85b1084e22f447c405780b2012c84c804d2182015c8e690cb00ba431c328808b011a11c40a490bd005e04540868227210241dc196855f156e2a8c3d985a121522a9cac881dd062e2594843465180ba431c02690c1009642648e690cb0ca205240b1816102ca41dc85487d30f662adc569855f0b3a42f48648af1081a10bc25b86088ca3016402690c1006200bc086845720ee0cb4318878f086642f42af8ab715561ecc30f90a9067a4232318c05900964264ac890a90f662adc50c855f063e42f4846863108650cb602690c10096426432887510f121a643c3962b217a42342af861f1555017602690c1009642648e690cb00b2059c23a81490b9204343c486990f8e1e1c83b90bd21520d3c846831f0c3e283202cc04b213201348608f131e2201640b3858708ea0524018959f0ca6115a02cc04b2132017412382490fa642a486390cb0f6601348608059210e06bc196858d10062ce2196c04b2132017412382490fa642a486390cb0f662adc02c908715a607742ce8ac680bb3c44789804d2182012c84c8059210e058c19690a900ba0524017959f0ca6089a02ec04b2132058c02690c11e263c4402e81f3044e069cb168449210256440ec83f506624bcc8569077032a25da196c059210e076402c908702c6012c84c804d21823c4c788832d044e00bc0f9805d02910cb6863804b2132013486080511e263c4432786532c5a432cacf87b3029225ec224808e80bb162c2c6876c80b307140259099009a43047898f1100ba162c2c6876d03e60164113822b048a091c1ec840280b301348608f111e2616342c5876d0ade431c2f8804b2132002402c805b0c9e58b48658f890f6642a4ac88317065a0cc4856907703a2066cb19c85d106e049a7c4c05900b6017c7c448c791ee19e202ed0c70096426402690c12c6618f432786532c5a0174865467990be074202ecf111e26567c2f8804b21320134860805900b6017c02e963521521ecc55b81490116058483b81d10abe217c85e88c7081a19e430e8432ac6b0594ac88149061e04643b65633a18e012c84c804d21824a6c85e963325be473484686392196187c5558ac90b3e2c12b19d1cd2c6605943e956338292473401787d32c63091c1134ac7a18e012c84c804d21822b1c553859f15e258b494d90bd0abe41dcb17c10d02c20522b16c64f0ca61f2a8f8c2ab23e1196612282530cb158ae105834f049e195ab14c31104de0e92b13c65b28aa1952b12c63b049e4aa2b11c6f7052d58860b6812cab7f1dccadf561f8f42165a397c72f0e561b52b0ec051009e070a3fec7fd16b62d841eb8914ac3758243f356198e760fe43e95617a596023c34a87d2ac2b176c30354718922148ca38560b8f0a53c2b02c7070cfe1ccaaf5c83110a1536e3848596a8970f04a6d473da6ee1cee39e86b90e754cee37485330e65256e307895a969b1e143fa4b458e2a165a3fecb610ffa512c5ac47fdac162d445a98b610ffa1794b0247fd96c2582c5a895eb16ba1bec5a28b5f26761ff45a656138fca5846a2087b4ac1f0bec3cf8822abd72d4cb0595eb16a158363d48802ac172d843d4880307ae2d82aebc02f0445512e1eb9370a88f1bf4307866528952d3636d8b612bae51ac402948916b21c541d7860f0cca2d34a2387e6ac13245c4b35447a88e25bab03c96f12621c82b02d2c71699580e1eb94b6ac0311443d5858e9e0b207478255ff8de20a52af7c65d0e414bde33587b496af185c97b4b4bab7a1ed2447c88f12b1222e4458b49168b25545b0488babfa53ac3c68b4505fa1f6c3c58b57169e0f248de8b4b08421b843c28b5d2bde1834aeb87f116a61534244882312321884335888b16b557f61e486f50ff157ee448891d129a0c9c2ae87b8928324744a04559823a1562afcc7ab0ca9222e32e95d70c1a1b84210866111162d644688707094a13f439955f78cf657d63838732abe7075c2dc8608a68f1c249a355ef8f2a57bc5ac55f1926a222aaf7d46b16c157b60ed943eabd717945b092cf169957a648f8904abcf234c49052a3886e11f495155e385f6208aaebd5d716ae1dfc5a755d7abc62d7c37695d7169d579633e87d0abc71dec5a755e18f42577e1ee8802abbb0d9c2cd87ceabb7142c39055d98de6535aaebc78329ae2d12aeac65d05ae1c8aae9c1dd0c0d5746148829705de02f29aac52126a9573e3b08346ab9b1b6c3f555cb86164aac1a3816b025d57263b083aaab8b0994ae255c784121bc414855c587aa4bfaae1c91b127d570633586232b7a1edaadfc66b0c4156f648d8958ab770ed43f555b98db61f92adbc77d07661f9aa54c6f1295150163f09404ab6b1dec3f255b392520854495889d06c956c634a8071011d56be29e854701e613eaad6c5450cfe1162ad5c117023256a63e187bf0ed9050e017802902865452ad3c1132b25569606d81c8ab4705943e387c12b430524acfc119022e) (ReplayFast.packedGroup 6 0x3409c42d5810e55ea166c2d50d920b32bacc60f0df6205ababc6f7098d5d564b7891f0c4d5d4e1d88394a88f1e6c2cf9446aea31b6cadb574f8ebe1d5c3e5574d830a212c41a565b820a596ab6fc46508121354b6f554d829a5532ba5c81f11f216caba4c42f2e02103c278574781d23c12ba2c6e50c695d0e1bb9741ad0a04e2b9fc4532d6a115aaa7c11d2a9d5cf604980d9016909e613c86d4ae77005c0fe573988125bd2b9bc4d52de95cd60f28216ae6700f4232881eac7358e405a57318bea0742b97c475011d5a9604b96a4ae5b063c01b80e92d8f053cb63572b8f821f1c0895729809a3c12b93c49d0a295c9625d80bcae4721840e5565d81f25972b90c18d039556162fd829982e21732147c28f0d820a6220ec0930332019c9cd8837016a1074ac2571f89f21102953d2a702715c760b8969eae3718bc34e571983325c5e0e9954710b954fe0b9953eae2b193c1135633ac66072ab89d4a92e233cd40e8570f83265be2b86c47d08655c2e23b845680bb0174105570981ea5c1e26180bcae0b05cc3e484830b9158deb1b81c8ae0703d405e5305824e4c140e45701881a11c421756ff897614fab7ec47b0b895bee07284a301695be604a80b4adef1ea4b4d56f588be10f279dc14f1e7604eab79c255011d5bc60a8824102725bbe1bc9685914a211ab2dc14d2d0a596ab76c6bf09f55bae06c84a309b254d2b74c09301b20312b73c6892dcb1b9439a535183924d441bc56e3822a0522b70c09d01da02f2b6fc57b08795b7612792ecadb7043402d56d9a54e547ab6bc71510095b562328514ada711fc2ff85caada3027c4b156cf821e5a22ab3c04d2acd5b3600e8025011d5b2e00d8023011d4bf697e812e867b044c097432f867a0cbc3b656c988be135428a5547a736551ab63c04926a55b1623f80fd0a7d5b0e2078430ad83003405a56bf82624bf697e8112ad7b130c21756bb8f4a1e8c22b544f809a1024a2756b9865e082a19fc13106620cfc3b656b78a563ccab5ac7110cad5ace19b9434ab070554ac156b1866e4b82b57c0a101461b52b56c62f08615aae26c80c4aaa311f4aa856a98556030ab53c85f03915a9626b80c4ad470a8c0615669807259a2b50c4090c7e10fab4fc03f01ea023ab4ec4e509d61b52b4dc715100d558e3b887e687970f2cab142bf89da13bc36a42b5856a0afc36a56998aee04eab4bc107063e049ab4ac0890116193c34f53bf84664efa316c62d069d5a4e40d88a506e55a460438085086600cc10554fb8076054c024846f29f55a3e0a781091e7604e2b46c35506e55a2e01680d4ad1305b409752bf810e4afab43c22f03ca07fab42d50502510016464881f000a10f2551c0e715455a0e2a2853f0dd2133ab40c1cb260a04a2964c0ff259159fe01e8467103d59f623c84b7085d59ee04b80c2a02b0cfc563495192a240540c8901cacf31e343c5820aa9d31bd43aa94e8acef082c148491b8c46246c4925675814a4c9aa94c0db2a5159ce06d8f0cace3128c07280b6acdf0c740ab8126acdb0534b2dc10502714efe1a983729efb596c9df8f7cacd705740aa8f22acd3207c41d8128acc3010c01f829692f71b343b486150c361d5414a829112f65982b33c0e12ccb0254059566382da1732b30c34904153c760b0810d025d3c5eb308f1d06363c5ab30c31d063e3dc2318c4090c61597e079809d2cbb12fc05e565b847608d47b64f73807a00ec7b94feb83ca3faa78ad65b0336064478a565b9e3a06347a4565981c203a477b5547906e551ab2bc4c30869595601180730179594e19d9634aca31d5494c4fef9fde17d47fb564f813a03527d1d1c3044d25064a087229eff3dfc7d182311f213dfe11f82351efd59362f985f11fd9592e0b984750b995926422813aac8f1cc4a1d5645926a22b41cc4aeda00a185430b8aecac8705a409a564182763d142d846318ae618c25ffc10f02652bb65768bff2c7f19943358bf6ac7b036440f563b9056030ab1cc825039558deac6885aac6b185430d89feaaf319843328eacaa8b00a405e54a9829e04ea79cc04d00923ce2a32c0bd005204c2a26c75d0ece164a5ffc6150c2e2ffc3308bf8a837033427b534f8732431e35a85ce9f13185430d824f04153cb6370842128353c4e30a861908653c0603d808501f203fc7804f11a73602ca4c2c985130e023a4bfc97f1302023a603cffb1fe617d47b44b39896e2c1623c843095e30bb412a873492f701044bd4aed8c2a185c569cbfb180e197c6004ac782d604d255bc47901f212ec2a34aab8c2a185c03c80770d352a9e07c95789547207433c4a1981f214fa506c75d0eaa51324ffc24d041525ee087809f264d25e630a861712ef022c044869a92cb3bfc0cc8f2c8f8b03fc2a246538f1e52a2328c4770ca50026024800920f918c623585ef09aa10f4a3285148c571ae436082d286870c7c196c13120ed017e0f9831480bb1bc4954405b82ce551202cc0310291015e0b38587001711d42e4400980b2013486080570b0e431c196834320ee002485e8699081a109c3c7862b0c62432a004c34320ee0cb402690c100ae161c863856f00b2012c84c855f12f200244ff800b00ba18741a7908d0c3e0c7c86590a90f8a5642005c0510be217bc84390c502c603f404792f3048642a418f908c8013157c2b7800b0012)))) (q (q (ReplayFast.packedGroup 6 0x62463cc9522b11f0234112588d92da1fa2c45c84d030557ee3cc95fab113122425455fb85f657eac43c6fb0cca1e5432158858de218dac41c6ad0951620601e8037095961fe062987da752072ab1cc09501c2063cb1c587b8dde4aa2c3cc107024d541ea838138ac67041c0aa9632b0ef00e401e856ab0eb19943ca87b6b07f183cc1f5873822604cac38c8ef112561be2809762b0db4d8c4ad586b81960402c34c7950c81619e00c8844b0cb579ca7a57db8c1a5f6ac31c56330c323bc472585f8e02205a94bc775252d61762e786b5072d5ffe3ba97fea95b152ca56583d8eea60f2c2dc6fd309561664698892b0af1084adf5855813e062ac29c17d302d4d3e47f8543269d4a5e3cb9296b0a3553c0c5584f8116613604486a0b097140439055c38dfa19ac36c84210a0256fcae18720b09323fc2e75847831a45dac22c8ab3087173c358894caba30824c16802d2ba15fb6c1a9816afd30984bf697e926220a42c20c1930ad560fe3cd894c92831b6433589412f7560f630787952fb160ee32e8652af8f0c34be358398e1e1e9c32b58378b3e159ac1ac7db120624244a6936b0d660e6aafdc7752bf560ce23d842eb063153424585ceaf8f098cbe3582f808600fc147582da906194cc15c47d085d60a624884cca9c31e64a705827890e12aac12d11120ae06648db5823833e46dac10c16b2a81607e132830b077e0eaa9a2c6fd2689607610a97dc9db719943914ecf9d9e198476d581b8cd63b7ac0cd0ff22e2064c82458178a9a604ac0ac1252221413e8bb91ab031e413aae0c6d92b81604e24485ceb0235abc05e580fab861c8ac06c8231231602e248896ab0131ae436384c6b00f11ec21955e98efe1b64335854d0842122431095e90b9d5f463d18656881f103c21743df87be5f42c02c06f11c61452c01c7870cfa518c31a863908e21034377842eb003303c5ee97ff8f2e167c3dc57fda34643fc0c69170aff744248bb8193209d5fe60b68130afef01542278034afeb0becbec52878b3e4a1abf9c65f1dc55fc648b893cafdf199476557ed852a5b8416657eb8a9a173abf4c2952dc25332bf3c051009e0702a71d4e319dd5f967538e212fc7179474157e1ac4a1a7c95457df92660892beec7950df6199432194490f6d5f6e4ac97d98fb215344a557d78d4e173aa23c775288d4d0606981be92d71c649a046b789121adc49a936b120a25aabeac78d29d55f4e17886eb0e71226e12d82ff042a0d7c15693151135573e3a895cea8e7098ca3955d58e260b3caea8656afa309ac97f57cf819a13cabe6c70d05c61bac39a82910cba07dcbe5c6df0ef2188abe4c13703755f1e10181f4a5af14d496b57c58dd609941485321842a4c84bd657c38dce20043a89298ac8b1f6cb2257c184aa1a82bdfc66112515ef613086eb0da95eee3c0866b2f515ee637f8e52af6f1fe494f97b58d721d4440357b38ea24d22bd8c02b04c6574295bc6f504ca4ada48dc6d90cbe246cbd653b18a724ec2bd7d5b726c2537abd6c65f12515eae1b383fcaf530db43cc87b6ab631a4cad855038c2e540aa61c7e12985531637794c4af371d64a6e55ad88fe56b220ec15508395a060aa9680a89f1174a27574382a25d0a19fc16b067d25ee35d897a800b0134002487588c621d2ad1c6172b455e4e0af9792af0711acbc14f3b82123ceab51c0972d455c860a79720828701f40a155a582b65692ad9c79d2b654e0e0289382aeb70944bad569782ae5a5ab52c0df2d495aae06f96aaad4311a4b50569982a65a62578c6eb15e154d606c9534ab0f0954ac3559782a6565a10cc235043154de23e9536a8af1e8ca2b54b3877652caa1cc79528715e1623d85c8ae37059cbcd5715849e5c6ab69c24f2f0912e624084b88c8f11dc32356c582e25b4ab5cc24d2d7154fe12a953ead5b11f4b5656bd84925c52b33c47b2d7958ee2ff96c49e031aec78055bf8db256faafbc18f2ccd256e380895aaa431b94afb4b4981be548228cc0eb0a3125260a68948926f1f6c49b492f808224ba16dc0dd05b621feb1d887e8ffb1ff45a457a782d25502004c0470011109e2388426ac9f03b4b2757a588f63c4aa41c78f29055166238945889c711cc27149cf8d7a273a988c1eb26214c2e238930aaedf0c3cbb757a385c6533abd0d36b12e61fa2bcfc7a1269122c64588398af3b120c2e6537984a24de2bcdc58902915e560b59794af3311ac075880caf2f11fc2e4571b88fa5c6abcad01506795e4e3d98378af2302340458223005e0522bc7c04902a620720fec2350c3e07940fe578d8f0e18d2164c26d05925032063c4d9018d5e2e35f84f6af1316dc2c857878e3213d2bc2c62f04155e0e2f784d90a295e06375873691b3236428a577f8d921b4c27d577d904a4c02ad6c0830b7a56b2bbdc0f9097e54eabbcc6b90d920a42bbbc2dd2eeb2214430577381e60352964c253259102ae05680ab0da95dc607e85468c8f191c2738454ae4b03e4b92576f861a00d2aa4c1eb2a915db6206967caed703cc29f57698e16124437486d4a71f1b8c24484a4a707058c9c7436585fe0d949c18392aecf1ea44005765861a0c3c99a5763890e1292bb0c78528455d7ea2982fb292d5d763ab875f0f9d254e2c887a512a6163a33cc0db0cf15d6e12683f5051d4a9ea8f8109254d55ee415883f018a) (q (ReplayFast.packedGroup 6 0xd4cc438cd69b971f6c5e892c5198537263ed942e9b831eb434b85c30f321dd46e5866b30ae37046e4859f310e65ac93054cb8a9a0bfc3ba87db0f3218344a689031156532ac16d82d2c1a3ac2c16ce870a9a368417f87990fb6073c3ba860d129a22ac481960d299715343ee8bf502fa627449b85cf1c1631dc242871929953a1e6d082ff0f32653c3ed87750f5a60b4cb285c31d223a1cbfa8e5926e21834335894b0b3e1a5c492895924c2643ccb5c3530f756596b068e90b2171bd4bf4582db29e3a2ac06d80d30ad50be5f792c519b14a56a41982d0ca6082494a802d010a094cc854dcb9d5a372ca178eb2afd30b7cbf4594f8f5a073cca2c6e729ae0f24178840107fa05bc1c5991d849a5de45785871842a22ac44c835eafeb15342a58e58af870f242004da1839e1dd467c87991b524dc46d097c31b461994bfa8d870b3e507c4028c2d0d7224a4a6b9363328a257c1b687baafeb4dc46d0860f0f52364c9698807185a1ae449494d7124a5fd4ca257c3839e36a467c87750dce5f0cbb394d7075e361cca28b990a96167c1b682fb024a61c2c88c71918e31f74a654c6f8cca1e64493891d310e0d4c3db4bed91865bd21c7c0d332d9073e3ba98f5329e31c40e78d3f1a5a245469d86db0fca25b44b3891d26e234e4332838f252e3424b7b8d20839f63d4ca78c710fb60bfc1e7991d17da31d475e94131cde65949b88c70803300640e74bedb1ea653cc8e8c7126e231bca0987ad0b860bfc3cc87db0eea2fb44b699110a96167c4a685d71fe931be3ba8c6eb23b2454638cd410eea1e647628c711d21073e43081cd839a018c0e74c7198e2153417f87db12da259c4a688ff0d626474bf559659d6e658e3079962b12f625c491591192da24744b793631cd239acc43835332212fb63ed8775322a65943078becb2a31b9433d8ffc98e364545fa4c6f879e31c463786db0fca25bc4b69363123a65aaca7cda9122a653a9a6c5232699653e6d38da91b2633e43eb9951329d65b638c94e708a24aecbbf84f309220b4c24082e92af965aec3a8353310d65a60a2979cb2cf4a7440794d1072565965e88bef17da658e33298d8b2c3199449b939f1251657e1da989ea8f351e44ac595d82ca0522c97c6e5325d656e12d8816b2b34b7c167595784c2571acaac70b0e71431e0be90c70735654e355894cb29f15343ba8da71b461b6c3f2896d29b2653ac4dc7750cd6626a5a5c66b169656faca8c77505fe369c6d186db0fca25b448e995130ea653aca8c77505fe368c36d87e512de4d8c1a89887329f4dc46d052ff97fe04cc18983a687830f0497f86c1289550be3ba942eb29b0924114594b842a621aca4c36d246d651e3328640b28b32744aa8cde8f6305f42a687d9024a1ec2ca1c2f125a96506055818ab1b31dd42a598d8b27f185c34b9004b27b44545ff9180b193152cc64593b813e5c0ac9cc2fd065564de1b38402b18f208c4738957318d23a64748924a6970ba49a559358f2e64ce3ba854b0b3e208c9c3496b81a61c644b586d305a564c60739710b25f19ec39a48178e0a121c40b58a38916628ac38c56730e20c9ac96c2f1080164ae3f386a72fd54b162a681250eea0bf40be83b10f62173c35a86b1258a0e62c94c2e90599649e06981c0b24b1b2414a592392da64864758566885710ac20b5461a9ce5184b00591f8dd60a52c8ec17d17e960561db9814a7df4fbc3f4591b85fa646612d8398b22f19ac75547b185fa1dd44818909120e23ac448936b0ace0c9c1cc87b10d662392c8ac3b50fd163ce1d998f2b2270bf4a4b95b6a497140492559118eea5ffcc3a8e68b21f3a2cc438e88b21b0b5cab2590b817a0a3abe6c2612f99642692892550f6648a2c83c78b0c69641602180410699640e22887ab0e22589ac80c67b29cd63fe06982ccb0831084c2058fda25e4a242af9272b1f71c2c2918736b1cf1f6c94e98e6856302fc15858f9824a44bac7bc1c1037a029406a58f58bae4992c79d7a1129d63c692892430abe4452bdec70d2f7963be23d85ccb1db11dc2c858eb8b2616442aa8454b0bf183c245985eb1d3474c897819920dd639ec5b894a8b2f1ea42cb58e58f4e4e52c71c52331c3124426558df88f210da6e3c6e31b8d541e082814d2a0d40ae0cf902ab1bb5fdcb13584daf3a120cc2655e38f32578ac6dc70f0ca963663cb9527252d532e37a94e92995635e23d8436a57b4af4bb15867b0ce04eac6ac6ed0c755fb62a697ecb1a70114021863ab19b1064c6658d18eea1084a0c9856b06f152cc1b5633831a58cac67c1eb052563364758562b197375cc298c0ea9b3183ca6c58c98b3e631e94b98a9b152158a3d7c8eb0ef61f5c30692e7084225343d78562b18b1fa4c61c89512e5630633d8652b17f09fc1a2584192ce23fcc0b854d12da23ac4b788d1308253d2c4fc2ff0ef6627ac5ec46f2e9562ee3298bfcb1731dec3eb854b307d62de359874b0725627e2a5989eb16b13f430158b38c3e1092c58c46d103962be3298db0b15b1084bb158ab824a2882c54c65d314f1064954580b8a42602ac52c1773061628e3828934871f23fc36d87d73062122c1c79758b1431354320589f8f3e40bac4ec17d3061626e3da855b2b7d62662a188ff0a9a05f4c2e5897831a159ac4ac05300aa196ac49c21710e2211276dc6fb1db5) (ReplayFast.packedGroup 6 0x153417f87db0de61744a6b8fff0fe65f644118959111a3724abc97a9181619ac5fe4dc9b34a0774c334dc18a9a1dd43cc82ff0fb6431c6088c0b32925ec43c586ed259a535c1d78b7731ce0db44ac8dc90f6e301432e8dc0b2931bcc2e891bd29ae49941f3994916ed1fee0be854d0fb664544b689670ff62532a96c0972a5966f6a20933eb37751dcb0497bea8931e64332994b28924cfac54c6ed0f16169c3ba88eb123a62a2cdcc7a92bbd66de2d3854d0eea5f64cd455178f320db41d995170f71642ec85873aa97352e4306860f1dae3b8cc8099af8bc2388aa5cc7990eea15342d382ff0fb65f644118959335e4cfc77186611dae1b94a5c59b5b0c610842cd84a509fa1822cd9c7b906da33ca356c5490eea166c2ad860309fa1294bb186ad1c0262d4b0086651d3d66c6228871116ae640c0f8865ab35f1e644ab933f0cba1784a738e22b35b1e6417f97db0dde52e29e5c2ff279552e62a687750f320bfc3ed97d91046256447387b50f72158c32e836d083252e467959ab8fca505436d8dd4afb71dd47738ed72fb64bdacd4c82312b2239cc54d8a9267d576e6729863194d383e32e86651b823a7a355c7751c1e4cfc4af895912625f6430686a50d563b44aed8dd09c1f15342d3865d334e3b4433285e11d96539c70759a78eea19acc318dd4b34b33bc67295278c1a549c97b5533820a54cacb9c25b072537263ba8dc8a68b1b749a257b197fa60345d555d18f5665ca94ac7ad0412194ca4195d1252a5ec432e97010d9209843db962706ce573acd1ce2b0b423892cd0c2630445667e2068430b33b197499f4ba78dc61b7c5d3599baeea0722a63c70b298d666616f83d907f559060a99640aea705f4ba942138c22084accbc1cd1ecd64be1b3837d06fe64baccac3b51781664e17899918dd64f4ac33c59b0c090d863bb97a884271e641af83610f72084c0a99866a18f05f486352f78ee64bda863c7db0eea1534863598f869e368496f598d8ee61b84311598b86fe4ec2cc2c6eb330966261789976b30b0bc414797793309661e1308290b30b0a44a9597d2b307034c1ec82df0e3253329a0c1dd268166061ec887ab2ff098438682e3059d5e5e2999796b2fb0f64167597b8da60b42a42d485025565e6332895ab2ef1b9c9e9438f87b20e3ac09c17d302565d641f94a8b2e711442cc534d8e164d32cb8c6eb1ff965be3738ffcb08705f4c21596d9982614c65155798eea0bfcabc596b87b206f2cb2d11521de06440ce90df2a764092140c28102e61812363c6bf0d8e1cd2cabc08501060e2abcbc6e926950a0630297970c0d09ce13982810da9653e0cb9040b25f64bc3db57998e461c84bcc87b4b28b101498483feaaa7183caa98928b21f642cc8785330b72176c302592f8cba4ec439d590f85ea4ec4c85d5f30c1216d49bb46818d021eac38384490ca9641e38697d2adef14cc3034cd39cc65bdc66958638c1a1084c3158c9837606f41ec964eb18f220c16c45c78db61f944b6891d0f6e171c45443018c260c0441158b58f6a1c842cd98b4a6830f649a058018eea1eb45bb836d3001629ec2b866b252e370aaded8572b7a5eeaaffc2652bfd626e3c798458eea63220e7c1cf07ba60b46a0580d8eea1834c06581d923a1dd4306981cb05b073c1ea8799039e0f343ba83dd305960de1da9890a55b0f1c3c694d7255a4a7ac16cda917ea3a443ed82ff0a9a05f4863d835308a431a930c77524c16076c4d894caf6f150c4a755f98e2657e26e0c7ab1b815e6e0fb9906adef0db4bff557986da540609283b1064d53fe12d82ff0f321dd42a5894d115624dc1c981953265532e383992f0cf61eac9849394a98b05141c5532b8dd61cd2756c8a707253686383992e970b3fe4a4b4b4b8c1e3ae22cbc77508422d2a1e0c6db0fae1dd43f2942f12de25b448f891d3135073e1e081cf0b2e34fc4aa8d408b2f4cac1e081cf0eea34b47568c8f170a0494a4d896d11d6368469083bb2dee1ea46848801091634ec36d87e512ce23fcbf5817707521b242cb532b878235026d0c775306d0f060e783bb078252240e747fb8d6223fcbf543c1839e1f843ba87ad1b420ef4b148af715f20f0466f836d0dea0994a6e92b3328a5e6c18981771d7e2fd43fd8c77303a3ae4a818e0b1d22049417d87990eea1534480983112b2240cbd497bb11d6197475898a70ad51feea6e83130ed6651413283bd2c521f843fd932aa8b70c2c1a6810f2b951fee37a87fb2cc253a4c8582df298a4ac410380b9098a130c25a805d0e265f8403c84772a014caea6e92b3077a58a416f932b069e5ae416681a907f52406480854d0b9e1ac4bec43c1839e0f046d0c1cf28ea3682a17c60d292e51da930c36d05f60edca7e4eada8ea073a755c44b082d3a1e4b6949a9b431dd47628bf519be0db417d949b024a0edc66bd4ff12d9073e0e78da10fb6335c6a093711a721e546968b85258a323c1e394d7255a5eda66bc1cf263a335a733c59f0eea631a6e5c2df32ad3726c1e895930e93706954970128b5335e6d082ff0f32653c3ba87ad1d0e60b42e18cd71d623ab473393710b3e1a5c7559579307a4984492895932d6621a66bd82d1d0e15346d082ff0f32653c3ed81cf0eea1eb430697d9104624944ac891929964dc434b8dc10de6535c6e4866b24ce372c2cf87bb06da))) (q (ReplayFast.packedGroup 6 0x3fe244ac019305a169c3ba879905fe1f6c4a589590f720db44898ee719e6549c76b88950dde37263c7938892270064c1685a70eea1e643ed82ff129625643dc836d129a244c6e4993331b21eb410985c32b8e669c6e8878b0dda4e226e8cdd1334a2ff4768850b078e17dc0e2818d0332066c8da917d20aa5dec92755c785fe1dd43ed87991046239c4a589591b920064c1686f32b8e1e2cc2255c78b4e1dd43cc82ff0fb656f4a9385df1d2d56f62ef8ea29b930064c1685a70f5a084c2e187750f320bfc3ed8e7f17ba37247428b850b8d37263ed87750b4e549c7398dc91cc94e262d38775129666a26e4c6ed0fb605f49c449058f161bb47334901876a625a44aced7112a33ca2e3c7e5322a1b6c605438f8dfe171a0bfc04d009215fa00cc2130eea1e6417f87db297200643f1817f3356176c4b681819ffe25320bfc7750f32084ca5c87db05fe50bc1c78e6517d23a5c2cf9915111e1bbc4b68cd50f1e23ac48e98448033084c3ba879905fe1f6c48280191d523a14608859f02fa4b14bed890119e6256444a401984261e6400c8e651d4637145f4859f0b2e223c74b99c119a9006610994b90bda1dd43cc82ff03ba372430686b30d6218443098f672b7a006448085cf12b22424c1a97ff26d60f341b38399075e0ffa00cc17d030205fc4e089bd003156f63ed8bdd1ce64b143769561a9ae333a6e4c7750fb625344a588231206256448c88e71b92629cab095bd0f161bb4c2255bd8fb63744c2997b0aac32f74c298dc29b93302cc298dd4920b1e6417f8dc91d523b9c60890c7079e24126e4c21329721dd43cc82ff0fb6174437987f31b923ffc4a5882312b22234c009579199e167ccd254b98a9a152c732547f8dda634aa24c2f1078a520c10495c72ef2251413397252fa5510e33d8636a57b2024bcc5295810e51fa6e4c3c72ac12ba624392bc92c3020c2a048958de21dd41e2929487834d849e54213b372084c5f487750f320f04356982d0b4e223c66a85e71d520ed4c8a896d12ce25c448e854310264cfc3dc93cb0cba0d9c63682e90e1a22542fb84fd2f0122561da93cb18da0f640e283c507f51ab65758ae70eea1e642f38ea9076a64544b68967112224742a195792796335463682e907b264bc43d45e78eea1b9ca6b8cd5076255e444688950a8625849e597a918da1974cb743c184262fa43ba87990f5a3a8c6e48ea9076a64544b68967123a150c9e58c6d07b20f04c1685d70b4e4cfc94492650f72197433283551d3e457402b95f88783084c5f48dc91d521dd4c8a896d112255e466a896f12622344751879905fe0f0474b86db0fb607742f38dc50bb660ec48e87750f6a62d435699528bcf084c751879905fe372475483c11d2e17b45f483b50eea64544b38543279631b44b688912af2335448e896f12621b6c5728ae90ade602c70086fd30761ed43db85ab06de5e6448585e69b9337241098be9305a169c44792ad19a9223e3ba879906da55e444787b89c1f1bf428387209b93084c75186f504261dd46e08dc517d2535c66a95792b7a225474b89610f16383cbd44dc1879246f2109c7750f320bfc3ed854d042650bc3fd8bfd071e1b946e4982d1b821e3ccdb860f180a64042f08bbc9b931dd43fd89bf138615343ed942f17fa1f8c0ee990f1b423014c1e94d912b225b43f483af07661014c978b76871f0bfc3cc87750ff615344de89c10fb61f8c60586db0fca25b44b3894d11fe0c0435886112fd606040bf880b10ba0e3c2eb8ffe871f17b40ee999684270e3c109982d29721b9c3ba879905fe1f6ca6b8dc1218e05f496283cf120230644ac999d1ff937062d387750f322ddc1b687b912b25f64c1e85e10c1a30145de990117f9084e3cc87750a9a0e3c2b782ff0fb61aac1098c110bb6510a109c1dd0f320bfc3ed86e729ae370410990c7258a225e1e78c1884271e643ba854d05fe1f6c4e089bd16c22ddc5d583cf06da1224bf6818102fe37245fe92cd075e4f2cc7388ab112e256410995fa9b931834370894d119e66d26e0c6e729ae1dd43d682e91ffa0f64201865d06ce09541c587b702ca25640de817712011aae3cc82ff2f2e1ba43558c111b923222355c54d0eea1e6417f87db0ba246f4a6b8fff075e253445593cb16c24b1460c438f8a9a1dd43cc82ff0fb63704c16838f0baa1aac3f98c1128873764c298fff28850e3e6e0982d0b4e0e3c2eb8fff33590e3ec1685a70f321dd42a682ff0fb61bcc1c798672a4e5124863817d079e4e2463d54498de61f745b09449180a1eac2f099b11779619e3cc82ff1906302c6e4c3cf218d0e3e3ba87db1b9205f44808959267e4e24c33838ea7131534c5489030b9e1e2c35899b6871f3b443328ecb071e4e22c33c66b0cc23b741c785e11c3937262d3854d0eea302ca938bfd0f1666dc3078c050bc20e3c5de4dc18a9a1dd43cc82ff0fb637041e78dc9329232247738c111bb205f49629853301a33cc48189091dae25349b586b330ce248ace0c6ed29ad65263cc97d532924c74cdfc7db17fa4b1467259498a9a1dd43cc82ff0fb61834bec882312b22234ca495792f76302aca4ccef301a329a6e4cdc1079e1e6417f8dc91dce3044482cc890fb64b14679817d0a9a1dd4c058e23313a24144818909123e2534c0e936b0d663b5c1cc9867875e372a6e4c7990eea) (q (ReplayFast.packedGroup 6 0x1e9cc6d44cd8a661334264957109265c3499d45118a661ce2180c3cf313d084e4818909129a4dac3598398838f085426e417b8a4613c2091c24f068900660bd81230a96153400c82130eea2f3cc8a83b512ce150c0e341ff811625820bdc17b0246152c2a68213179e048c2a5854d0e92006410987db19820db41d895fb1156071e9e5941f18a905ee10981230a961534bea8e628247006410987750f321eb417f817b0246071cc1685c30b4e545c7fc87750fb625344a5896d12b264543f2933f0dae1b6c32e939716e5071e091817b00321dd43cc82ff0fb6071c4b6896711d62534a5185430d663ffc2e3859f2a2e3fe42fd946b1ece24045b841c7a82a64543f487e507661b6c5b38b730a6605fe38497d282471dd43cc87db05fe05eca1787e30032084c3d68317060260b42e185a70d561acc30786a50c22184c7fa87e50bba25b44b38971093a23ac478891d0a86204cc3b85670ac64cfc3dc841908d219741b8836f084a22fc45c88bb10d624340ff86771ef652ec091817f0cf620645fb81c70a2217da091cbd31592048a355c7750fb650bc4a6894b12da2564c8a87e5267e1b5c36d865d1b924e5c5fc430182f6006410987750f320bfc2f683010d66183c35287e512da259c47588f1123a150cc3b8fff0b8e167c0bf97ff252e3fe42b1837106de17ec2fc84691ece3fc448097468b8f1dd40bd801904261e6417f85c70ff60ed4c4883cd0bcf4dc472e45c7a8d62f52180c7750fb650bc4a6894b104625b44ac88e7322a1f9436b86db0602636432e989b0db62e9c3568bf886032f4ca248bd682f70c040bd860f0032084c3cc85c70bce167ca358ce9111e300a2f3c7db199a2f6c9628e628b8f05ec00c83010c1e183410987990f5a171c2cf8ff9283e51ac2f386ab011205cc0b382291f723d0c1ab8f928d575e142e484832849179e3ed8ce117ee4b1474945c782f60064180860f04261e64a3587db1cba331c9628bd4860305ec3078019283e51acbea8c7d079e0f747ec417b8032084c3ba87990f5a0bfc3ed894b1046256447385e7305a170c2d3933f0f72158c1b68a2302f60c042ef8cd286031dd44a58959267e19742d3890528d60c0438486e727250c062e3830082f7106432e879905fe1f6c3559425198a05ec330861f198e1ec48f54a238426179cc1685a70f5a170c95689138bae4a222f3c2ff0eea1f6c3cc894b12b2006448998d92ffe0db42f38a2328d633a43328b0f19d9288e3ed82ff0f3200643ba894b31b22564bff836d144619744828b6f182665bc60a83cf29fd304e2e3946b19c1288e32e859f0eea1874c31866128d60c043568ca48bcf006458787db05fe1e6400c87751296244cc6c865d326604844ac97ff06ce288c329859f0f320bfc3ed946b0bcd288e3c683c729ae0d2435c87610ffd24b612584049227006417f87750fb61e64411888d129625644a689030426244c44a892d144655e4662878b284665b2511cbd316d61bb4966836d2f520ebc32e979b064924b610980190fb60bfc3ba8799112a208c4468a23125a2c3e384929294471f6c3cc82ff0eea252c4ac894d1156084cc0697bb194646f4a1183af0ea24f2c9698c12925b3324abc8bd692271f6c3cc82ff129624941ee9293283e4dc43848c5f1cee652c73e4895a522535a3d8c34f31c91ab6384933a8d571e6417f87db199a0db43dc89591ff2252a33dc70f0f4e195c96995488bcf1dd476799632a4e3b222e3c6650cc2338a180cce12a4e339a0bdccc92a4e331200cc2132972006438e87750f320bfc3ed85c70cf6179ca1795170d5625b44b388eb123a2534a518543060261dc2b385630f721ed43598611083211a41b7865d0cee24b40bd86e525521e3c5bb8a23024505ee5fe8b0f02470ed4091839902f62022355d415322a2eaa2f3c67b0b8e00643ba879905fe1f6c35586ad182237642f3888f30c6183c6798ed731823b8a356c67b0b8e006410987990f5a1b9ca6b86ad0c1a183c7fc8fff0b8617e444a92cd2a420ebc74f8ceb1ba630143d89852912b66fc74b46ad80321b9ca6b867b0b8e084c3ba879905fe1f6c4a5882312b22234c009579263a576a355c21317ba3a1444786e72ac119ee00c82130eea1e6417f87db0b3e2f7433d8e85285e64541da8e7312da6244a5183cf1cf26544630467b8032084c2cf8bdd0f321f6c37394d7199e4b1473245e780321dd43cc87db0b3e0bfc2e38dd930c63b5c372894b1cce25643c799b28b8f006410987750f321eb417f87db0dd2171c44a85e72a2e1aac2e189130eea50bc5bb8bfd0f1e399c30786a5180a56d433d896d319a4aa2355c7750b8e179ca8b87990fb60bfca1780190d561fec35646ab96ee51245fe45e78bce2254355982d170b177c75446ab80321aac75445e7912a171c00c86e904261dd43cc87ad05fe1f6ca6b8b85305a170c7fc894b12b260042ef85e6970b006437494d704261dd43cc82ff0fb65e5c8de85d1075e3ffc4a6894b104622ac4ac888d27966004abc8c18912b171c00c86e904261dd43cc87ad05fe1f6c5ee888f199e22542e194d71d0a244e5c29914912b1ba4bcb94d718c23a141e798368b8f0064109879905fe169c2cf81cf17ba5e5c63083cf218e399200cc21329721dd43cc82ff0fb600644a6889512da171a00cc019305a169c3d682130b86) (ReplayFast.packedGroup 6 0x1984335865d1dba3a7c5918b270a664e2470b85e5321639e29c4c4db098e198433599431db94e166aa80191b712d068e8819d20d523566c880191a55233e6de80191ab51ec637485232be90306263878d1cae03040e784db0cc23b8c32e8ea9335e539c2ef8e8481831e3426384db0cd63b9c3308ee301821c1cbe940c18f1a131c26d866b1dce14cc6ec85291c46395c37084fd0ea219743308ee3272a1c1c59f8b430dd665c439a8245276262b40a5878d19121c142438751098e136c3358ee70cba198477193950f6210e472b8b3d168219c43378317119e233448788d5121a1384060881b10d607ec0f182228f6319843358ee71dc61c1c3d8532da882558a98bd46b1b7e131c6d78d6500323402982d58d113e4bc2973c1dd0d494ade8f58372a55b615c7d89450a52319acc2551eb8ce208e4be551b583ba0ffa8becb3b12b13fd69c2851c9d8f14cc374878f0eaa1d4c24893d32ed21c2c27882771d8d3dee2d381ce9d9f1c1c99d4ecd92da51da6ebc44b09e12cee407947681571bacc0f87530eaa1c1c05583bf09b61dbc3a897c528e607dcbfb94690c45131e76687891d9e395426d86df2b6a2cec76787891ef6375c3748ff50bda1e348be84191d4e178471085230922131a8bec7891d9e1dbc7fa8ecd12de247c26d86df0c42197459d8f7b1bae4d34863ce210bc23a9a7bdc7891d9e395426d8ff51d9a1dbc7bd8ea6a0ab205c4664ff58f123b3c7fa8ec29ff30ed45f84ff5878a2cec0ee8feb8f1e1e243ab87550ea61d4437582f1305e1014197837d06fe390cbbc93b10a721cd4c4a869c8673077419c448582ee1214bf54fd984b6628a7bdd47712da23ac4b788d10a9a10849c785ef0ac53b3ebd98b3a8d4b1bac17883c50d493b363c4878d16765ecc7744ec7884e2422723c69d0e7539162a684210ad5390e37597790e7138b63ab87510b3138362109865121935f636c84211afa51426efd8a5303d36b63a892c69afb4c8cc374d49878a0a3a6a3c9051f621f9a6a2c59d243d350e3eb860d314625bca3b4bd7b1421c8259dc7890f1a1d4459d95df1dd12cee5eb8b3a98f3041c625c15526092f5e3a895de9677136c3c48ea71dca3954a3b896f12ce23fc59d8dbb31961e247538ee51caa136ca3b896f167636ec4b388ff17ae3884c4e8c0e97af1e247538ee51caa136ca3b896f167636ec2a68d5909b651dc4b687d70f121dbc3ab82ff285e528c3cf8ee11d0652fc6854b3ba6c61e2459d8b3709b61b7c3eb860d0eb21d44a4e83b907aa0e94b1483a7190e09643648271030e3564c5180352f5a38847708677889a589a19cc3d9067219da26dc7890f1e136c6a387890f1e136c76a84db0f1e1e245eb8d4318f12f5e3c4878f09b62f5c3ce8ed528d63b1a5ebc78909b61e3c5eb8dad04b635247238e950a9a0bfc3eb876f0ea23b541ee969b10023834766870509161b6caf8860f26e23b1a5ebc4db0f1e1e243a883d528de1b244038ed489b7136c3c78e4b1ef635243c784db2f66391436d87511a8a312c3b78d7d04b60f74716969b1bbe1f944b38bd726e2390a6a2c78f09b6392c6a1c75125a52fb63b7875728c1136e26d946b17d9342ea73960132d257425f6c78f1d9e0f545f64ccdb02e4c5ca284bed8f1e51d4767420f8e061e54307854d0fae1b6c3328ed31b561f944548ccd0096083c2d5896f12da0a749b18931314624d4475891d0c821c84246987717da5e6260fc177303d136e26d83d528ea136e26d878f1d9d136e3a887ff0f1e1c2437c8751258e307c6a4876f28fa35146a186db0fca25bc9b187d70c1e1e543328ed31152085414e8d0b126a136c3204fb99e3a0d127c9c3d729ee51ba7a1c3b9074d30bea209450983f1e3c7a18c7b0f1e307c00c8c2f1ef70f5c1dc948a9e873dec3c78f430ea21c5c4034f7b8f1e52741ed8ece86730ce4174887a9ecf1c3417487369e8752747674d439a8600646b74dab8f2a1b6c33296129a8b36ac00c8d449da71b6cc4396090fc9392645183729a931e3c3c4878d1da639246a48daf87aa51d26a4cd49003236ba767cd4b003236c2749cb9700322e0a733c6650cbe3b4a6e8c2f10d121cea6e5c4f11b9311d422b4db385e2647a6cbc4812de5362638a92929adf36cc94987151ade33846c485e51b2d33a6210911e92970bec3c1894a898f175c2634ce782e2023c23a8ce388fe13ca670d9b91b65334e12281f10566088a666c7750db651e494b4cc9845e3faa437c84310de55d2663c49d2e01331623d8045009e03c49bc4ca5a43e44042af9212994747148e8855f21dd04b60b4812c98fb0564083948498ab24142109864982b620c3904c1386a253625fcd7cb1f6251da288c6e90a212fde244893485db0bb4c8e4bdb8c2a64fa5ebc7d930bd2f563bd991497a711a4c594b718332608a5b7c0df2f05031e06f80c696cf0904bc94ac981ba5a8a0a1c0750285288e0c895a492c30f146e5490d8efe5322484c6e931c524163bf92e687870f0c95b4903809e561a480c6e729ad07be0f796b8911f4bb4047804f09e51fee3be975e82470df409147b18cba198432a8ee28daf0b7ccc346b38cc23b42356d8f701e20702355c2ff30e24f2a308c3dd0c211a96202873906fa662a33dc1490052045406a81be8cef0f64996461388fe14fa308c803100a1d4435c92988b8f))))) (q (q (q (ReplayFast.packedGroup 6 0x379424f8e291a16393c3ca809b0ede131c0558e410f1a395ca0a896d123a106c2f787b4893f1e5c972441b89b61dbc3c6809b1cae50544b788d10dbe106cc448e3688371e3405581e7093a106c2ee9221251a1cc4941441b8162131c05584db0ede1e3404d8e57282a25bc48f998d03ee0b5c6a441e78f1a026c72b8e5309b61b7c055947712de234449881e70a1a1ca40718c1483cf136c3c6809b1cae1b7c055876f098e394ca3b896f123e188420f8ac112da247449884a91bca079c37d8e4f083638a43cb87b723d62af42d1881b114a5ee462984db098e1e3404d8e5728ee25bc48f896d123a02ac3b787970f6e47ac2d187d7062e52741b98d8305fe546ca1741e78136136c263878d1cae1b7c49884a91bca02ac3b7891f0c42107ccc693630fae2b0455e860d062e1c8c39080eb046e127c49a81e710ce21a446188190b4638a4b9c841b30d2393a2d1c7970b461ed2254c6fd2521121640794148837026c2638bed0f3234721c8c2f10e750e3e23b845486071c0c32042f38dd65e8a0f3c23703ce07ea04dc4db0156121436f84c7013656d44b7891f2f9607dc3b78f7b12da24743de836711d61ed43a2856702424f1204dc78d05e6356c04d83031d8e136c36f82f30c1a1dbc19c8daf19fe309469b8d1517220c262458705265d0c0e26d86df05e602ac3b78303075e351c680430383ba3fac04d42f3898e006426d878d05e625644078daf28ee36f2179c4c70f32026c055878d0ede1ed42cd81dd041f18140f4c609021714cc2ed40c187720f541ff409b8156131c26d878d0ede026c0608d550f32006499f87b71b72073c1b383b907aa46d204dc48509b645f426d84851d9a136c24294770ede136c05584850dbe243c31181f7098e56fc20d803d124e0bcc1c792ad0fae18343ab875112de259c49888ff09521ed4c0e87b70b3616ac0f4836723d6164c085801906060d44c43820f19c2359453494bf1aee367c37e848b30625e6449a809b1011083e1dc8fb882170e3c17984db098e121495686df0fae02ac30683170ede29146808d3702163454a5f980b1a9e083c612410b8f6a16ac49886fd091660c4bcc893502160e4418444a992ce23fc3a287950f32353c68094bf1a2a34dc24585cf02ee607c5c8817d19fd0e3e17984db090a1b7c05584c70f121dbc3ab81cf1ef656d44b7896d1b5624c448e8e0f25ee1e646a78d0b1a290bce26d84850dbe0bcc05584c71a561e641c781cf337a56d21c7c4c705e6121446a8d2b0f3202ac3b7949d07720f540ee838f18c103064ac880f01811216263878d09090bce263878d05e612166ad80191b5e36f2179c4db098e02ac8be9296818351dc77340ab898e136c33580ab0ede0c5c06084851baa394c3388ea281571dbc18b84db098e03043c784850cde4c5c3388abf0ea21c1c32e8655312a4e5436f87d70c1a51dc4b7891f0f5e17947148449095202c42f08e4105e64e5c3d8890918a63f646c181870155242610f93b1011e076cc3547b18ede0c5c26d84c701821e3c242866f262e19c43d785e11c8218343eb86df28ee25bcc0f8d8306723f6462944a98f1e12143b784db098e0304337931709121b7ca3b896f11a212a427e83170ce21ebc95c8e410cba179471482f30e751ebe26d84850ede131c060878f0cde4c5c18b86710cba3794a738e290bbe664c72046718dbe15342109451199a25bc4b69841123e234447587af271e53d472285630216039404a8159024e20ec41480b28cdf19c4330866f062e374c5928b211c9e10842a686df28a233344b7896d3082247c46888eb0f5e4e3ca7a8e450ac6042c072815928151e3e26d84c70cc23a7c2638e370f1e367c00c8d368f1f12143a8865d272a1d641dc949d2a922b9c375928e8e6f006468a448589b6030436f84c70cc2197476784850e6e38dc74f8707121256d239bc4850dd2136c26386610cba1e3c3a88d431c9e1c1c32a84270f6214cc39b8ddf1bca1244a204ddf890a1ba432e84db098e19846a18e4f0e0e1ec429987370bca0bcc7144d43890a136c06084c70cc24cec38587070e1a385c63f86df28ee350c4b3825b11fe377c6b7533b8182121476784db098e1974a3b890992e2204c99d47b1890a24243d89388a6771ba499d8733039e3dec27e85f6a713136c26386611a9d121626d84c70cd6394c9c284db098e19ac7298ea327124ffc3aa8484a7ff136c9ff80c0a713030426384db0cd6394c3308edd0dbe1f5c306947712de259c47f94689d9f136c26386610cd6197476793891dba3a8c75f85e11c3a539ca42c5df1cfd4e2626393891d9e136c330865d0eaa1d444848e371d3e006438393951b3e0ee4a4e954928f30bc4ab288769213136c26386610cba24247278e410bbe38a4a7385e11bc9242626384db01821b7c330865d0ede1d540e78f7b0a9a0064ada896d12ce23ac47f85630bc210644848e171aee1c1c24249098dd21d543a9870b0a465da448482770e6d4e2626d84c70cc2353c7678d370f6319742638d1d039e17843d88d149d9f19749c48ecf098e136c3358e531aaa00646d78db8a8d31c443898e1d190660c47ec8177303e36e2a30d2130c3e476a242d81f090a21daa20c7550ea61b5413b84ca85e72afc3a8865d272a091438398950caa112417993978eae1d442dc81450b254e260e284db098e) (q (ReplayFast.packedGroup 6 0x3b6611e80e705b93b56bf98ed69d9b185430b8ecc9d9f1bfc37d8c7e9d9b339432f8cea9d8f3f147e487d70bda3d7c074815d0fce5d2c4b68571307d3b0e17e83b306493b0630a86171d77021c042869a871f185c30c838e9d6b185c75a866b0cbe3b8275ac6150c2e5fbc76a4eaf9c5237942f28e36815f04340574e8d8cc22f6a73dc7cf09064dba736c1152ce938f694a8e1988fe15126a8cd510611385ec5589be9c0f538c729470189021c026efc5b729e5374e6798c11024a395a6e6c6c10d921cd26dbc09b320a50126dad931129136b66028c0f0cca302a6d2c0e102aa06640e44d51839e39026a4d11922020a9483b4d4388fe4dea69ec1cf0611342e8e985f3250533868e992890bea4a0a66dc6b92f15335e23e9748999b335c3f34c818dc61dc43329607282931ce3498695011d31c68e98199031e44bcaa0918a982b1ae4b764bf18a4213ca5f6d0c51677137c93d4b258ee236aa579c70b00aa013c248935695df41a48c48193224d2b0632f8d6e94d31c3c3d39894927f0edc27249398bbe367a49ac3b72936630c195490980865b7247dc47500b6161c018845291ab091c111486795222a3c01a48218dbe1e1c768481b8dee4d52404c199012661fa401c0bd0dd65aba3dec4d92a691ec602a972e8f5f655c1fd478986163d0a156c7030559154e77283dd0aa51aaea6a945287870f541e1465b8332414a2a9d3711db2507c402880319021be438a87610f261ea46a88e191cf608542a9892512564a7440a889d06be53746da435f879e0bfc98f93cb06be0b5c1d797aa8b570494c90430986123a322a9c79b0b550ce63ce86aa86130c24761405f8c2e1eac22887112ba21db432d959f00bd0c2618483391c0d0c261848ec11b5a53aa19cc5e5337239b2184c5531b4a0c2466d83b30efa0bf45f8817d2f420ce448385531b4a0e6435a825b0b9e31cc761854f282639b2256c8a707310c267618bf10aa636941da83c50fc60f741848eaf12c2175c69e8c73079e48f2184c5531b4a0ed430686df0ef212b43c48e071cda0c24a098c728f13153c3c4478fa6d625cc3f547898aa636942f28e070f12549469e44ad8ef20f742a98da50fb64f8cb4d8e6d1a7a1e4c2a782ff285d129e25686a7094d1c0630b86150d39154637198888673154c6d285511d823fe43808c730aa23b0419c8ebb12e2154c6d293e72ea23abc4b08cda8e0322bc2a98da5279634f22a8cec317e21544bea8cda8aa31c0445785531b4a1544ba98e8c8e03154c6d282ff1a79139636d87e6867325c42a98da50f1e3a3419c8eaf263a3b044b08cdb05fa0ecc3be94d1115e154c6d2870107310ce63c782e90e1a0ce435f86d326963ff424087af1d822404afe83c929d64ac425882910c5a286427282d08f5f1e3c4b889210dbe5f343bc944486731e3c38689710aa636946388ec117e21b7c3bc83388f1f31cc74685531b4a34f44578701126d1e3630686e1090e20823c4c3cd2dad0ab61e793cb042a4f0415645518aa615446d2470182fa2fc2311c2610c4519c604d95490446091c1a3466f862209bc1d645ab8e024c6a2a9c5ab1d5e154ca088ec08cab1b8ca2946238e2e4da22a9cbf11a7a3b0c2a98cdb05f60edc3be87d707c63a343f4896d26e23ad4a51854d1c7916ae1dd8ec30b5637344aa8ec117e2154c66d83b707ae53743b094db1d762d142ec8e070a7a492a2d5cbf10c3a154c66d87e115e62bbc71e81250b561d643b0876926e661cc43b8ec312aa536c3878ec11d763ad434b83b70cbe444a2d5c2650b470f541d24553a8ea0f5c7614551879a507463983cf1a7914367bd8ec30b3a3a0a26dc1bd014a0702263c09b008601041a544858a4a506a20dd3b92769102e04d83472f2a0d321b8c3b5313105ee248817a84bf006468f425d9aa600646db41e7809633220bcc3b51d59026e3a895df013502ae9b093e68137026c68e84db0f1a026c72b86df01561dbc26381e71b7e2f3412e825f27ce25bc48f86212f96259c2a1896d123a1f5c30683170f321edc3da91eb08ce0dc4629949d2f2e360c72082ff093e25342058423117e22e44358939124605e40be855286e3131c26d878d0136395c05581e71b7e2f3412e825f27ce25bc48f97cb03ee259c2a193630eaa4f2cbdf8d831c9e0ee4383947884bf0ebc1da8d8305e2097cbe2425d81361e3472b84db04ba2cec49f425d81362f343c68e5704ba0ed46c1949d18a65ee413281e71b7e1bdc1d78e5309b61b7c055872305ae0a4412fc1f717f1097604d8d1d013638dc26d80ab0f1a395c9f3896f123e5f2c0fb86df0ede18844b3854312da24744988e53179a079c6df87d715822af4263860d0eaa1e643db91eb04ba360ca4e83b918a65ee420d990d0e45097648e87990f6e0dc40be82ff07322534357825f04ba154420592bc8837394cbdc93cb0e46360c1e2887705ae5de219cc3b50fcd079e3c6809b1cae1dbc0f3848512b1079e3c6809b01561dbc26383391c521e5c3da859b0836079c24e8e370bb617946f2841f8a52180219cc41b0bda079c26d878d0136395c36f80ab098e0c5c3b7856f0a1a393c3ca94390f6a057ca3b896f123e188420f85b111f6229495b83393376314a286c1e70836026c3838ac3157e4b9a20dc78d0136395c05584c70f121dbc3ab8e41282a25b448e841b09fe) (ReplayFast.packedGroup 6 0xd1c1a492df021a06d40d781b9264e3d247af8f07015e02440ad80db05a2030c61a8c6d105605f4331c85b039105860b083d9183102be3b48755098e0d1c1a4827f015d0dae0b081f91f5a1da430a86170c361d54024835702a23e0c113822b058a4b7496f822d04923c1c7cd83471f9a037450f8ce51d9a198ca1841618c2e186c0b08f8307b208aa0b0c1f91f5a0dac18b86150c360d5c79b8c7f158202240b0820b1e2d31fe18b81f91f5a185430b861b0c32043478b8f8904163f34046863f1f86051c22b4ac1836a06bc0dc8f491ebe3c1c06d967b1056216c0e481311e2925ee02880531581233e4bd82110ed2233c63f94331d833ad46798ca1076a2dda75aceb5076e0ec46de4eb598220ecc5d04c7f991230641db8b6092f708440fc87690eaa0d1c75a86170eaa07e43b4834725be07dc36186cd29d2081463f897b075665f46448c35076a2d8263fd4e90c2a185c16b82df05e231ec6448c831d8e1b7c7678c7e9d6b185c96f86c30d9a013c4f682df05a131fec0797ca941b185c4678ee3042231fc50683d91f7d283630b876928663b046b748cf8d765942108c21107aa2832108c2110c2e186c14d822b119e3e52560cf3706ae3e0a506c76929b9084650682ff0c2e185410883af32e622b49b5936312e624a476594e91da908463ae875503f23ad43e687cf0906096c17f86170c360a6c11586150d764a64770840507fa05c40d881d9042208547658ee3180a1de456042118d861b2c1088f03008624241278f8709f6023c26f8a9e9dc31d543ae81f91d6a1f343e784830c2e1854178936e9d830ed46024eb58c2e0a6c75a8ee10c2a0854765877304b60bfc35d87551d824a6477186df02f23012760c6171d6a0a6c770821505fe0ebccb9936b12e63b0276ad3e71dc53b061d786170c2a3b2c3b994e927ca3b8a75ac6170c360a6c664c22b1f292b0636f8178941b1d743aa81f90cba1f3476086b2919f35bc10a8c3485ef233c72b41f983f2401476a81f90d861b3435d8ac105ee283476a83670d9a1da430b82d707da0e941788edd1aaa36e43ce8703079e226a17bca0d1daa33240b981f90d861da435d87551d6a09447988381320a1acc3998ffd05ee11fc4f6808e9e630944664817307163cc416f8c829e631d5435d8ed5253233240fc86c30e663ff417b807108fe27b49654eb58d763b540fc86c30d9a2b0630a861b0e6a1acc1c383812ced283675a83811d9a186c30a838704161d5435d8ed52532283436687690c2e08441f683a51e620ecc5608db09e633f4476ac1f9200a2b7476a83e707e607e47e48ec71e033e548da8fda9d8f185430b8c7f1906197c63d4cc983f21d743aa87cb1d8e3322770cee11ab208546434ed58d861b341f983e7059d3b1e0fc8ec18d761b0c9c94cc98d664012603c6150c321d54a1184349673134c98546b39d6a185430b85530d663b72598cb3108de11b47f64b31aa3a3fda593c6150c322ce2591c6df0ef25d54a3b4add8c2e186cb184aabad9a04ba506c6150c2e3b524bcc337158d13d60c38189264d0d663bf8fc483f3185c0fc8feb0f92185427a943b0902301c1fa860883f307e47f583811f12084636686bb052107e627a8aab1d8209544bc92491fd60e047c48f730c2a185ca1d8a0d0902116c60385ed0f921eb430d82270cba1b343b486bb0eaa0fb41fc83f3074a4a6456e82111f1e3e347c38f6d1f0a3d747c1804d02ba03a416f8359112e07e464483cf1b79225e44b8ca083f30ecc1db8db103f23c121accd5b192a0ecc67f42118eaa1aec94c87690d9a0e9430a8617009608446a58d4f1ab6325467f86d90ef20bf41d98f711f8608bc76342118eaa1aec94c86150c2e2c8c7658ed719ca084436d877d06b12c8e3aa86bb25322c8c3c0877919e52c8e36c87550d764a64591821106b12c8e3b486cd074a185c7718ceb1ade0ecc7df82df079e31fa1acc04b0eaa1aec94c85ed0df608543ce8b2306b219047f18fe51eea3d84492815d01d2203c782945319912c8e16f8c8886b308543b486cd074a0d6416f8c35076630621acc04b1f7e0d647634add8eaa1aec94c86150c2e3b745988ed11aaa33bca498ee71b721e041d986df1f063f0c1088ec689eb3fac3e486bb0eaa2c8c78084f507120bdc7ec917c89eb1d7436186cb0ece185c028804f00aa2c9c27a8595153e4d6c56e4b239fd6301c3e486170c36095411386bb27a60e3c7fc8b230c2e01445238b2713da513410a8add1f1e3cc42bb8f8696473fac1c08ff90d26301c36186bb0e7214ec30b861b04aa089c97792cb14862c8c4f58abf042a385c78c4ff9980e1b0c35d8feb0e7214ec30b861b04aa089c366875527f20b3c1c483e722f9301e7fc86c3180e1b3430b861b04aa089c9b44f018c2a185c2409646980f3fac3e486170c36095411386151ff20e041c49053180e1204a1d91131e0247ac7ed4f0193d63c028f5c6150c2e1204a1d8731236b0a847d3517da53256c2889c6170c3609541138f94a0a71da430b8eb918ee350410a8f85079e53746d44ff99fd61b3435d838107da0f9c7c48290980f3fac1c08f890f921b3435d8c0707ea0fe41484f0193da3c04b0b4feb8c2e185434b82550e021b0cbe94fd98d861aec1f987389f931b0c35d937c9f8b1b7c6a34fb9a65a1eda7a1c6c30d761cd2772c3c50809))) (q (ReplayFast.packedGroup 6 0x1864b358f230072559c42f84350986074c77c49b39e0e26ca523c81927363a324d9cfe10c2a18644d9849d086926ce7f09001164e2b044d990011fc22c9c59884c70c3639b45238ac102ba0d9c74a8d471a963bfc40c939b1d1a3b1c78f98211e953b1e5938ec702d655047ac4ec789aa3c826a3cd471fc13a568008fe1164e2cc4263861b148e2b040ae86150c3200e440e885f03a6595c77f41d3958206640e94e6d948e2b040ae83671fc22c9c02286150c323c4c21a80790116130cb2c8d4b103201bc9cd88e30a2a3f8c77b8e8d1e1e3d340cc80b52e7a001c78685771cda3cf2746c18f2df1352e01c803b006e3bbc7754a4795ba3b1a4d9c0d71a96596404e97068c373c247f044c79fc2400430a86190c36131c4d996571df926ce7f090010c36131c3ae87550fa22b047468b271662185430c8435084e12742618ef51df23bdc779804d0f6617d407489b31e3a3bac01c8e9493673bd40268ef90eba1d9c2ca8eed0aee2b44ba5461b8d9a1aec30b861b136608fc120823b046a3e647b78f8104fa3e8a4d9c22d0c2e186c7db8233044e3e42263cf0715823a347f09001164e2cc426389b31582038401b8fe10c2a109cb948fe693672b047f08199031e3ca45238f54898f2b047f084c7136606640c78f1b148e3d1a4d9cfe120022c9c2638f071582038401b8e8d16623c24b948fae898f3c1c56080e1006e1d743aa87d11d1a3f848008b271662185430c8f0313663c8c7898435084e022c24e8fe52a82559c7a78827031e131a4d9cac101c200dc7f086150f6626cc0c78427164e185430c8f13086a022c24e8f0f1d2a013479c8f1d1e3d3a5630a861700de5d2c471851d0a2a3a5474dc5e51d353a5632f85e51d293c3e79095411e9926ce3d989b315813c0e7838ac101c200dc3ae87550fa23a347f09001164e2cc40cc8f091e061ecc4d9c9b31e093c0e7818fe49e1318542134f0795823f848008b272c993c0e1208ac1033203847f0804d0c2a186421a849d1e1102de41280b69e03095492444c7816a5cf404a8f0f098e3d3a777ceef2ca63bca770cf51031a3c9276ac46b0a2a4e042d84ecf83a63b36bba82d89d8f01340258f869d1b05740ad8fb29a9703a4b394c0782125902560cf691fc22b046a590012f4a1d7436186cb0ece185430c8435084e130c2c784f11fd23fcc7fd84d5180d2bb630d861915d92b067f097a515812bb6027809d006a1d9c3b481ad0352047a560cfe115822bb273dd71505252bb65768d4b9a963f82576c6c30d762bb26f4c14d2a65352e23c8f1295db1ccc9fd8aec8ad7152c2b54d478c2a1864b2b4c078ae617bc6034cc981be547a63fc94918f7024c06c884510620312603cfe1164e5e946f48c070d9a1da435d8df318f60ed41d78d69074a0fc414a4c7b8d86185435d86171bd637b46f986df0ef21f9c4b7891f0c42197432f86610e664fec2a94ac18c2a1864b864a47821e3c4c045812e941b57ac0c249c980a201542ca497b821204ea467c35b13910b6e15282da914f11fcb3148a3897e1772438c16d08fe172a380c15106ae07e41bc88711145131e02784c6842f12fc2ea42118b623dec2d941fb90ba21a441b815704720c7c093801303f507e61198357042d05860ad80e733360b62057c6610cbe154a048c1f91f76058404883530c2e186c6648091079a07e410890050d861b3430a8617015e0b3c17486b30d2d05864538091079a185c30d816104563c04612416183f202441e6875d0d861b3435d8755059e02bc3e6873502c10246a748091119e1c044bd83af03f21d743aa87cf0f9a185c6a786151a961b0c35d8d5b0dbe1de4506873915823404b0d8a4695831d743aa81f90f9a18546a58d5b0ef21b7c32e8d471a39291e32e8a470a4614dc68a95b112b616f46954a0d8c2a02446a587790dbe233c380897b075e1d743aa81f90f9a1f3c241865d0f5a185c6a78a41148a1b0c36586191aaa1a6c1168a0d158231ec6a085b71a565c2c3f384f112de61b468a4c7b9f4e3eec7b48ff301ce056c287930e9583185c6a786fb0c2a352c36f865d09fa581c9f34a0d8122233c380897b07d63f6a4bdc75d0eaa07e43e687cf0906291c30a86cd0d76185c94c840502e225ec506869a92f71b0c35d873901fa56c2380c8cf01221b0c36686bb12f6058439a87390e022836127829092f7185c0488d4f0c2a352c6ac866117b63f6c1f580911ab2233c36186bb0e3a3d0c39c8701045a25ec1d786151a961dcc30b8d4f0cc2290452281f91f4e3eec7b48ffb01ce056ca748d5b0dbe4f9c4b7891f0c42119c98c497b875e185c0488d4f0f2a18546a587730cc2166c3da8959101e4f9ca748d5a919f0244453c1f9114e0bc435948a785e2058630b8d4f0c2a352c7468d58812302440b083e91fb51ace3ae86150c2e1d5473d87cc86d705f4751416182c20f64108836a898f010430d8619014a043c01a436b8d861b3416780af1fad08460fc875d0d761d5432e8ffd0f9a1aca0b0d4e901220ebc108861518f632243bc86df078a0eec60c8c3516c2229c17d82112ea631b2057c6170c3609241134091842228344678fbf01221da436683ab03f23eb44bd80af27b213d2057c1f9015e1da4a198c18815f1da436683ab1f5a25ec26384f4812307e47d6897b0d861b343b486170eaa0dac79b8161098e) (q (ReplayFast.packedGroup 6 0x48a2399cf61062e3dc2397cf61062e0f2403e804100fe3dbc88a470987c2007c03f822330710ab612d82ac8c2329642a98a3700322ac2252ca011e61126e4fe801913e10a9e24d8f61166e0a9c57b807d0082020455f85cd0b4e385c895449b9ec22cdc1538f07161a01ec03f8081120257643508547165e29fc3358f36854f1f741f0801b00420a9cbb084a50c1a18443738733012227ac53f8f7d15ce1b843ec8709276e2a7424d8705120a13f457482590e5e4e92482d60513211c2625282a72ec21ccc53f8ae70e121dfc32e8905124223bcbea8e171c8926461f0807b00360084022808101aa2a7422a897f9a8e42e426a90b68e670a9cbcf86108e130a9c308979f157d184625282a72ec23c1c03d802100fe02043088abf14da2ac43d092c728d62a0c2a08aaf08aa1a6c280865f1bbe49e421d8aa08c23184457382a72faa582c70b8f228c230a9c783807f010251ac34d87a127661e143ff94b70d720f9c94c44a5854e3c1c03e807b00fe0204af08b10854f3c1c1538b0300fe01f403d80811e0e2c444aa8f3c854f3c1c1f0807d00f601fc04082a713c625fc25286a10c2237044e6461187c212944ef89d713a219ac36c8041008a57a462a842103264472252c3e113d6275c3b98f75268e27344e889d3269215342cf87a71e5a19844ee42a7854e26c40208045156a5f5450b81251b8233a453c42a7854e2afc250c3c90c210a9e1538f6d137e3c1c020803f008a01fc04086a1165e19ac2508f7d223a418c70b819f078e4902250c0412bb2174470b912c854f5f543068f070fba006c010807f0102264424e86e1084201a415386e70e1212843ec848926921e9c34e93b70e6a1ccc4ca849b09fa1cbc33084a504b2415454544a1940a2662153c4210dc212741f0807b008200fc00d801f008a01fc04086a113f24f8c06a854128d608945008905223a3f7c83190bb24e2480448c8f43134e12841539758940319ac3308b1493f301fc04086a1084201f402080450b9226543358f431efe2b3a4cac42127792646783807d00fe02044c886a1337217244ca8a0b13f228042e89286932b01fc0408f0713221a840208a4b159e2654537866b024a17448964a4b810201f42e4807f1e0e2644350859f1b82010453a8f490cd644a24c8cf75268e26444fc8a7114de25543ec8797258a292a502caa500fa01040228081268e28142e48ac5024a3dfe2cf911a8d6f1f6435b4f7d94fe108455f4f758ba24f6a7b6c2f11ed93d267a48a6c9ee7064c8b944cb8dee132a7b8c07d00fe3dbe7b8838b1edd3dc6020804306360c7487b4f6f8082010c8ef832122153db61e4982e9ec31e14a754f5f807e010c13283bb2c453d761dd828e9eb3142c9414f55807e010c4a240718dd601c27a6c6e51e993d4602180450dca18dc7a6865d12522c627a7c0410086026c1dc92aa9e9b010c02294429e9701049e249a7934e04945084f49932204944fc463b8f0e18ea7a3c09b28cd18ee02180450dde18ea7a1ca13024a26aa790c043008a3c8279fc18f031a409279ecaa91462006452a4a0b941619ac5094f398092509a79bc03f008a41c493a84a325093cc63328afc9e531dc4190831f1f713c96372863a9e373c6c2674f158c1a4eb21f0c3e125b23c52791ca67137e010400e801b02fa062c86f4f159e2a26fa790c78729013c567908abf04c228840928041007e010c02282df223e0a4c37886f71e2a2c32790c3e11e3f010402193c69e3712442a24f15884229fa1f0c3e1283e3c5278cd01d21ca063c86b4f1782b6441a56dca311e0e28f21f0c3e1166e2afc03e804100fe0204521949d071628841b68f1715b617242cf8e17220d3c5e5218b37157e5274510836d00fe01f41c583d304d63c6478b8041007e26fc70b901b07760ea488181a7033a438a78cd49d157e010470b91089e2f527403f807d071602041dd83d328661d843b585932b0a0ffa78aca43157e2cdc00c8a669e1f1dfc7964f0d88aa1662784c043008a1bbcc6986370f0e1a7a617cc2f252d36ae7bd8daa9e0f1e2ca3f4f03881201bc465954308792f4e30f973b17a53bf60798efc9d9b3b340e84eff88e2667a054c0d5005a00ac05380a9238e623c22a4efd88e613a42a04ef981e611cc274968b08a93bde01b80472c793bd698994cd04453bce06f97329de3543c04d833c9ddf053cb1b4eed9e6a0722775cd3d17853b1e3ce95529d2b1d44736d5df1741352e5c985e1172d351e26f84d924d12cc60128130964f15ec09d4aed807e2bb23aac6bb0eaa0fdc94c4addae3e252230dc38d16f1018e03180670c3604ea560c409087926cec4981388c372114464843c898f560c41b885d039901a67f097a500d10cd622f881e83a7118c40f40699fc2185430c970d098e074c0348ff7046a2b747c7406983a6131c59881d3066a08d44d984c71fc240045938ac10c363e342fa80688c372b74263406980d2019456e8f191de23df4b1a83172e310cd64d981d300d201942638fe120022c9c5608fef1e52186cb1a8317066a3f340cd8d472e2e3bf26a3c4c703a62cc630d827f15ba3dfa4d9c1d3098e594c30dcadd1ef910d60c78f3a83a7131c7f09001164e2cc456086150c3226cc7f681d32cae05ac77c95411e9e5cb478e8f3e83a726cc30d8fe51e0e2b047f09001164e3fb40748ff70c2a) (ReplayFast.packedGroup 6 0x7600d801d148601f41e2801e803b020401080410ef21b7c1f0801d13d627ec12d8ead076a26fa00ec01d00fa0ebc00fc01b013664143b0803f008601c41f688070d721b2414b401d8102010401093e712ce150c00e896d123a01f41b3807f07c2007c111877927961e6433087b6803b00741f089e3279628ea040c081004251dc0204081853a289c00e8a5d0f320f844e58a6700fa0d9c03f801f0446008402087790dbe18343eb896f12da247c9b1891d129a5efc6b798390cba18843dd855b149901f600d80431e9501ee05593ca808b0f3c0bc4041853a006c022804129062952020c01b07c201f403d8041007e007c021804500fe020414f948316220f14038822314620d144a282d7079e0d9c1c097c115fe60e437f87a715f90a7e00d83e1008a520c4ec429d9e9e006a010c02100e301c400d402180360a9c022948300420bc459540218036008416b8071878a60ba010c2a716121c7403f8081003a1a8415383e113ca1bfc59f801b003e01fc7a78a61044628f412d83cf30724c8458e401d9e3e006e44d872f054e0f840208043003a00849b88071053e0aa400d89e513ba1b6c14e89e30f2a44c479491ee853f010c02286392f6a18da00dc071003e01fc1f0889b00424dc41128487003501c644d802126e201c403f8081053e1a6a243d2670556481a154c89b00424dc400e8071094a0a7458c865f16050a7601094b71135006e010801b00f60f8448280d52166007c03f83e1113600849b88225003601ec48280d50e5e01040219097211641d41508321063e428485583f3214d00861ee889a803b01c4010801d146d008603882a9053a2bfc44d865d0e122804a5b8552803b0f8403889df11360aa432e8709162a08543ce82a716560a7457f86df0fae007c00d801d120a0084433872f079a0f5c52c825b09ba537a154c071054e2cac14e8aff0dbe007c00d801d120a0084433889b00fe0204a3584550d362c5415499b9159d0aa6397877d0082010c4ad843b124a448c8f3880f06421f9a14ec29d00e229d444d807f010218ec784937107ae184214ec89b28d60a74038889b28d60a7e021804500fe020479086f10d3e18da14ec905053a2a2c0388a8f00f6020424e854100fe1a6c543865f1e6d0a761f08071053a277c280807b0102241424e854111360084a35845516760f8400d807b120a0354862429d853e0a741e684d900f602040388905093a150444d801b07c2035401f8021008a4dc422a897f09461354806429d853a01c414f82a716561b8c39797af14b2136444d801b00f60f8448280d507ae00fc02290af0946402a14fc07100f60204482849d0a82006c1f080d5218a0a7403882a716561b8c397877d0fae01ec0408905093a150414f82a91fe2205c4b39414853f01c41538b2b0dc601ec0408905093a150444d872f2f5e29641f189ab076e0eec91d429d80f602040388905093a150444d801b07c203540218501053a0a7c7bb8f792112121c1ee91e4890f1b7415282a9268a205c49e429f8082449c397831f24661cbc190924d054e00fc1fa89b920d206648e7429d8dba1cbc3eb877d0fca140436e8705090e01ec0408071120a12742a0889b00360f8406a801f00fe25bc4b388d712621c94390865d053e13847858439102e171c14e822521250a7e28086dd07c2007c03f829f0546205c1118f8a91371cbc0388b2f120a2a744a08967157e150c1538b3f0db601f403d8041008601fc040889b11522cdc4a18a7f0c762c4457389bf1c2e1534a2e861f21ed250e1538b3f1afa3c8458648a98086011432e866b310a2c3244dc2a7167e1df41f089eb0dfe22a444d8a6705fa0ecc12d8399143a26fa4a0c071165e0a9c59f872f0efa24fc4df490587c236244f5890514ce096c1538b3f0e5e0ecc17e8071165e1b6c4df89432b6d132e24884ca920b226c6c489051ebe29fa482c0711b122cbc1f089eb0dfe1cbc03e807b00fe02044828b3707760994b308a430de225045884905893a0a9c59f807d00f6011403f8081137e0edc79083bb16223df4921489b85ae00fc0218f5c90031b6c3f6c3cf2f5d1e9e3ce889a8e670c7c8c7472f8e5e577c510472f80e2284c1f089c51442007c03f80810f4e1e841128a11142e1a7ca0489f08937153c2e7407180e23d541dd872f09363d541d782a70e660bec48287770fda200455d490587c2278c52e8b0327964e7c7a848018efa0bec1b687990fda0f840218045155229344e886e51e9a18dc1e78aaf0cba4d923f6c799054e4fdc1f08043008a006479e89cb149e1b947a686371ade153432e95528e6728c456d8a3b1486289c51586e51e9a634c3be82fd145228d43a8854d0f2a20041e6902e8e5f1cbc399890509363d54533825b05fa0a9c59f86df0f020ebc3f6494392ce150c50e8398920b0f844e3473389361e0430e8f55075e0a9c1f0803f008601fc04082fb0e6627ac4f289cb0dbe1bac17893a505261a7412c9371079a3ab2330c3e113d61974330983913b91cce24d82a70e5e2cfc53386df13f65eba397c61d00fe020437582f1274a51ac34e449b807e010c4f88071142e250c4fa801913f901c603882a787920a9c3c294ec854f1cbc1e482a70082010c3998345142e255424d89f48e675f5403e807f07151cbe1e4807d008601fc18b8f610e5e1ccc8f1831f0716)))) (q (q (ReplayFast.packedGroup 6 0x2344c408a7c8ad3179457240cf8cba00f401c859b019e2af454d877b0a96256c4748568865357840ee860f14821e749c88ad906522af44f482fb05fe287c0608a64865357843eb803b00720d9c1c08a1f0efa0bec194888d1046153c57249e98a961dec3eb803d0072208c44688e713c250842b449e1807600e41b38381143e1df419440cf92fa1a44347865d0df600f401c859b0b8216dc5268a75157a2b643bd854b0ad21e6c47693630c861904106843913c227a438c82e5019e65ecbc349e1925229024edd5e1161625f43c78b2c935f149c3f240438f0e16dc3d287cb0f9e1a3c3488389008601544d78a36808716dcbc495ed008526be52a943e934b166c1b387d2922f245c56899b9166915ae3bd856a922f245c5498d891669245e2f28ae0815f02bc48b89a48ad700f401c856a934b1dfc55c803b006e27d457140af8efe02bc48b8919abc22cf248bc03b007a2c8a057ca7709561dfc59986df13b6243c4b68919122e269450a89af13c228e4494865d015e0e462998390941f00ec01c83b3327126bebcb89af127e154a4d2c77f16661b7c4ed890f12da4f9c3bf8b331b5e296c1da89ae8eff3d843bf8dc114ed1dfe7b08ae1263a2c0401b803b13ea2aca312c03b007a197c31244ab89562b7a376c50b094d12ae25589a48c4f00ec01e87810c4d12ae2558b1b0dda0ebc9668afb0c1a1dfc6b787d92faa582ca788a0f162e1dbc556854d1576239c4e38a328eff12ac58d83b12faa283a376c4ab16362a24556877f15f61bb43a08d6f0f06512c50747418e821cfc01b803902fa06949a78852951300dc01c8a89034a21544758aad15771534c3b4a8982ee05f49618d6e94e71df417e8934895712ac5448b2107ba583456585e515bd25d601b803d304d1e3e178807d0d12081c39d897515160e243e944ab806e00f43c784ab14e61b8c55f8ade895712acca18b128f1f1e3c4d249db807600f4466c7790c4d1e3e1db83b5141e36bc6b744ab8f1e29cc2558ade8f1f1c74466878f1add2336248803d00d221dc38a8b2089571c743c78d6f0db600dc01e84890956233446888ff12de505439f877d0b9e307c507478f96261b6c55d878f13b52aee1da89a493b72aeccc189da957f12243f5932309552aee9e58a32956b05441aa9304956308a4115808d0066115200dc01b1a8513d600d84f4955f006c63947b180361ec239ec01b0e792aa600d8ce68d4b006c352488f8036223a552c01b298d2a8600d98dc953b006cbfb4a8f80364b5a545c01b27612a1e00d93829507006cbb24a7f80365dba53cc01b26f129d600d96b694e3006c9644a6f8036585a536c01b2a05299e00d92b494c3006ca614a5d8036545252cc01b28050b9600d82e494ab006ca1e4a4f80364d62526c01b1e65292e00d93989277006c49d4975803625d2523c01b26ed290e00d9334892b006c24a4a3d80364c9a51dc01b25e528de00d92ec806b006c01a408f8036023a51ac45d1e0528c6aa491f892af0d844e38956945708a4a4682490fa528a62db8600944f075c9eb4a21acf24a6250ec01b08fe4db250bc1510271284e3d48f92866b013419a407188d601c2433c35b10cd0f860ad83e0942304247774a0b84762f4a380c2330e0128161858db683cf00ec0f34a018dc262b2254c6d90951106e2f6841a93bf1de44ef49fd808e3bca4fdc77d1d8524fe3be893e93f31dd4a564485892212124fac6e11c1927c63b88ed286730f3c19c49d38f06274a4cac14d1329226e083889a93d7117456043bf86160efa020c475008108be11797348c47155475543db87b6188a1a3c09b068d0d3604d834c8693026c1a4479181361e424f2c16b02da1f4a4f1c2f107765f123fdc7d70ff5133637484cc93bf1f5ca1749dd9e264bd24eccf7b3345275e04d945a93a70bf4a8049d18f0653f24e6c77d31e5272e3ec92c4938f1ddcaf149c58eee53823b9c7732b8126fe2e095ac937300f4a2749b18136572a43ac23510e926ae36e986e934f006c241825327312666b5585f330f9265608281268c5b026c316433581d20cd24c8c4a30c75250e0a681050af61cbcb2440718bde01c24a0c3b527dd24f63c1950a923f2be4482caeb0bc22a7a46bc16d2cc6235c3d285c491af05b4ab548a981ce0a8443398c691370654b374867854208c4437434b81360d2a40bd3a70421201e34191608fcb006c96547bb8036365a3dbc57b1e751e9e01b8a468e5f20c446480c5002210f2384c157063e0dca382c03701b22032372c49d080e10ba353c0bd050e5aba350c087010a1a7a330c7710ef638ca31dc0e11d191886232846d24d9184601c8037202d171e0b68ef08adb08cc1ab856586f2156eb42813e89c30a9415191fc89bb427c84a82a12161129616f94cd059a4c44bbc4487a22a066482c4457805a00c40c543bf81360efc1a343e1831e4c0217cc0f32ab10aa637b826701720a4a153c19b2cdd00760c7801c853f026c187834c853b054c09d42978a1614046b641798ada1cfc2b240ab915e4dac48389730b9e1a9c3f540818dea0a3c14a81ed041501fe00d808f26f2094c3e6407d8dca1a24bc6407182b215d41088f451291010e00d80511f3901062c3805b0062115a01fc3552cd9008692d905b0946495a00fc77b28525faa00ec03701c25b1a00dc01b003a0be404d83c53209) (q (ReplayFast.packedGroup 6 0x120ca2f4b3f8aee5a6427c8442967b0ae459dc24504452cde0a68355007e5a141b94b35a93e00d2599c71b0da92546594819d12a12cbe6f08d031bc6652c61b4b2d87aa58a2595c195032e405a594d0391e31003e151800e9287137c4a14b2382a215b2590c45f09aa250a58ed28320de128c9394b1ba146135c90b4b1989b213548604b17847208f48ed4b159ee6412a589c01917592c3610a89f095ff2bfc18587611cd92c2e0a2817496131a5c23b930b2fc12c1e5a885df16a52bfe57f87612bbd2c0e23c854695ff2e4457f8bf5079e2d84cc18b01977a17845f44aff97220f340ee83c5079e2d8457f8bab0ed61da43b0876504c21bdc16f8291065e0fea57fcb91079e2d841e681dd078a12743b587690ec21d9416f83fb065e1294b70828e95fb0e041ff4afb8dd60f14bf44af786624b8257ac5b70c112bae24a887695d305bc07e87ba95cf0bfc37d86650ae1006e027801a95cb11e4abe4ae3821211ac6038f7b12312b860ac815d02be438a103c4bb01f211e40b497252caa023c016820716091926261953a8c5f03e423c96fe8a8303fc39884810a8111f60f5864900a611f43178273092a5b0a56fc10529512b6e0b885c495b31f5cc894ad1aa9209244a04acf8a9a3c3a565c5e51aed2b1616b840295830b94cc04a658e32299218ac02b06292afe0f98226957b0f3c5c84abb85fa0bfc64a4ab9811a151a559d4851d452ab627989f294e70bf45394a9b94f6318254bd7cf111d05d60ea8174952703c40474a8989b6062a53ed1af246a17d49194a7b8bbe31b253bd61d038606f4077808e862b00a418a4a7385f633e2537c0530492023a532c0d3286d297e2f9912694b70bec7634a57a53e294e9f685d494a31bfc37e86fb187d29260db81a90801266e2958527011d196e32d903b2362067c873465b8cb6066c4cd450b8a1613fc5db4a3997de2e942808bb294670e04ae783450b8e52aa512c7610749287e2ba8918852f0a5c6b18da2852f0a5c6b085071ab9286e8b991890e3e463250ac18b2c3928263d28a08941f17cc2f89280941363b43e54a079b5235041e78c76940b337c6678a038bbe33524f9d3b913e527deb6596cd031527d604680890b8927ce20d8e9093c327846cf49ef99fe0bec650470183ca1c024f4cda913cb367c2f08d7693c3177c6c849db8fca100a4e9c2fd2fb126de0ea81d9155d26ce897950f2511196e32d910c83c3166c59241df83c2077c4d98aaf0b7e17fc39e49b383c2077c5378aaf0a725862493c77b325515c63cb8927123a536432085710f6926be0cd904093430c4c0c383a69337439c0ce901e8f730db43cc87b8921b1084a0c890c8c8b0d942bd8644931f022ca43498b849e09541a549838c6636c24bec2fd1e2921fe2ef8ea6882311f42088432830702540cb818285b3037411b82a500030b64000887e92eb0984cd0495b84a209341474941868e0c34111486790ce5a9a49ec4bb085d24d601b80e3103d24861aa81d11e6a285a48cc1530b663d1414e49178c2a1e1c3b6490f87722812007c23110de20bc061800d001e26ca476c16d2df923a61aa813e919b04242ba813a916304dc2c9477f8f4619f43c387cc8e8311cc274976a87370bfc0be839a8de31d341ca46ed969a175a370c8e7111a1e0c09289d32bba159a36cc48b003e60c435488b08c9b622c416463582fa2502313c0cd03b20702312c7dd0e0e1b9c36a44ab8902151a253c64d25bd0cae0ec81d5011d075e3ec8bf6834b0d5c508407d806e00f4831904d0f66417a034c037007600f401c90f52032130c878404380860eec7b083af007600e403483c500fa06944c589f30efa075ca29896d11221b6419541d7895600dc36f86db14a6129c52b41a59ec20f1403e83af034a260c3be98c503ad06967b083c500fa0ebc01d8039034a05f43128a030efa24d2253d9431ba218cc34484b7094d189617e82ff13dd069601b8039034a215442988591122150c4b981d729a6248c4f7407d875e00dc01d8039136e297c50d82fd00fa069442a889106561d04571456b927a1e0c376407d82fa2b8a034c3c51ec21dfc03e85d900d1075e3be8a0e80fb2bd45038a51119a266a034c4ab1ec21dfc03e83af00d2189c0eb86250ad62ca2034c4ab007a01a401b80390f0e1bc447486e1255218d496f8289208a3bec810906d0c7e279483296bf2536111c22596ba8dc300ec37048e9895600dc01d84a70dc31b8414491ec8dc300dc01d803d208618bc83044a78de21e1c954863526164b7c1449065208a18fc836407d875e12ac01b82f10dd6129c313863300fa1a24b7392df05121c2c822906d261618fc83244a7806e00f437086251242243c469896d094e25d49f384fd32aa2a5a313c9a111d2294a312c6250dc2189c50d48e9960e2824466c77d0caa630c507477f807600e453d898f13ee29cc52446ed8a96618236cc2fb1449075e0eb95e7006e00f43764625807600f436f88cc8ad73ec49f345698f421f3a194c4790a81075e36c8624819f075c0ed808e80871dfc48b8043123102be0ee95ed135e1822021c917015e12ac01e89db03ba5784585897d0f0e0ca434880cf15b216dc3d294c10f9e287c021860907122a6c5208a8f05f629f44f098591355033eaf087870652033c36d8abd2bc207742b48a9b0ad6182447684fd0a42) (ReplayFast.packedGroup 6 0xf74201504da25e4a348e992212192457493f904d01ce250a5f6cda70762337258ccb1917d9418e23f85ff2aed40ce06f80eb21453fb68198fec87af0f5c1dd9488a0c3038405a505f83ba170a815c46312693f0e23f8fc29eff038c072921c8cf75784a0f85c31efe0f74b6b81dd31ee059c33d4487890e46e27fcd02b1f313cfe9ea8f3f1ff2437a814d0290332434a829c2390466475a755d1bf20a537466e88eaaa04b06740cd9024a0af17e429e4f119e22457282ac155029e434a829d19f210643844a19134a09b11a4231926ea08f05540ad910aa0871c7429e8fe0a07b137c861503ba31644bc0c9906e9f0b1c7429e8f84a0730ffc81bc251165140ce8ac920306ae48ca816d07123aa0664898502b9f9a06647df502181b60384808501facb6440280cd01907fd40760cc904a801f4694843900d227a003c8cd501b83120c4401a50198506100a80bd1cf20d206648934f85a3a641bc9418f85225d40368d7913d06ae466a0fdc1fb23d9402e0c6819b2301402637b827b0da93e9e2eb8fb69f273e6450d8f93031a3e9a7c5c3c51f1537460738dd0a00f064c0ca9058a00b43740cf90329ff71bdc14a4ff9833240d27fbc14f02b6451a7f8d15f22861c7c8ac4e458e3e499a28cc5191c893fbe4ba954905253fb690e9203246645647f490c49fd7475c87d91ff23ee44fc18f8b369fd303740a8800e9fcf0d6c1ab922a9fcb454489f8353228d1c0626e91ed246e4814380915c9fc70e041a34fe18ba63eda7efd53520dd3f6e929918b032e41ba7ecc34702613f5ea7685d89fa3474c929819123153f3682590710e3e41a27e4c07900ea172a7e2c761023d3efe7df91009f87263c2e54fbfa2621c7c8934fbb87e61aca788c14f20de3c448644fb9847a4d4a7dbd28324421c7c9464fb3a002171a7d8d46124453ebe23f85469f5b03c403f4fa7a2021c7c8984fa3a39e449c0c691889f373e6c8d24b2b9656474a7ced12f23a606348c54f9394363e640c6912689c31a1c04744dd89c213747c9920c9f3744040c691729f334bac8d24f958922174a7c4c4c92b16124423d89dd081a13c25f9c1511f112e665cc8bf320ae063c8bf4bf383222fca55fd2df157e0d2a35dc04922a9133e35d86cb099d2cd6b1489a1166909c613880349f270aac8f94a3d8ed21d9c51e4f9194fe0d227c7d56509ed3e3603c80750b893e2e1a483450ed209e27c4c357001d3e1e3b482729f0b06642854f83861a0d2a7c0c04d009244e27bfc087010617227a4cf49099109d6142827496574f7c86d818f20412ca60b9838a92a325445948b2b20564352733c08d2afd25a67338ead0db625a43f54bf3833a40c25ccd1b7207e065c8b340b7816e4c025b6cb6d17e60ecc5cc4f7d981a2e741d98b7489c3138426e4f7982b64c327bbc245157d3dd613b82870da93dce1ee81bc9d875d5c05e4c37a21e06348bd4ba38d7264925b8cba316e243b25d1d825033a066c8104b7196e240fa569c71d15a528e67618c368a171c7451c850b0a0e2e8a569d63f15a53dc69b8871732b13dbeb7181c09d9718343078eca851734fc2838d1284f30a2c13c4f6d805e08aa7afc15526a53d560aa815b22093d367aa8f4d221e0c7c8f04f5d82ce5b8a399d0e10e6646727aacf4d063a0c6c8794ec98db6581c7a84e679cce606c7644f518efa13927a7c15b26a13d368ee9105064248927a5c04d0096011c8484f31a84a120c7984ed39da63d2a61bcc37219a05448714ed381ce3b4a7a5ced301d6038c81e4f4988fe3a327a1c173049a0e2a310c45f0c413cf61aa8a109e6f025c3314a3d823e28f279ac0e90092053cb9997229e6715ec08480629e37012478d4f318d3e1a5c12798d49e5b03a40e5885f10c2207419a86209e53039c074921a8a33039c28c4f23a6e21c5ca1b4e459c8a1462790c0e901b64292767c0e71d9d3b0e0aa8ec29c8b03ac7224f1f80ba00cc0f5973e9e23024c9808f1110b9324631f8c909e37012c023907a9e1f01247874f1980a609140474f17add2547c8164f0f808e41e2785cae11e2d19b6336842895072a0c9f04ead9d5a0c2261bc15702aa053489b4c1f986e307a414c83b10525c3a549c04f152526468b9904b1322484a784c053011d33a60848ce89e0f08141be83449df70d5c1bb4ef3849609441a24ef181360e0c3e84eefa1465a9490b4ed39da6038407490469da740dc07291a09d8f290c95d4eab9d56420c06c90369d87056c0a790ce9693013c076808e8a332d2428c909c9d5b1994c8b4eab81c2036c80447298906172a393c7290d461c9a746cf1b0a8d39ce1ab96929cdb09b4a0682d09c8b03748424e1789765ab2238c05508e2023a706c029029137860aa81c8869b014c1a64867829e219a6e8c0dd01c6401a6e0c105027936de0b296e2869b29fc01a81eb0699198e062882b0cc5074e02681d29b2f03cc5814bf7854a2fda6bec0f90a8d07e60848ab48027004c0fc4d638bbe2fa26b0c49d2e1d35760248039101a351e41f85c50ade25226a1c9492a0a5532681c1712df933a61aa974299cf012407594268c3f187c7394c7389ae5a94acd89ea89ff0394406881d1056209cb7484ff0169315604d83330ed930fe8fb8231241130de11a82412329307e8cc823323592fde0e493a901852f4e0b387b0975b0904c584b538f62))) (q (ReplayFast.packedGroup 6 0x80402785bb0fca3d8407987c91f4d080600e83f5003a08041f381bf0382027c08a90c284030074c7483e704010b3e0e097e7022a00d2100cdd124ca41bc89791d3244243240aa8bf68087134c63f401d803a05b402181fbaf3a173423f8fb680871ef400ec3c9008600742b6801d008608042b78f9d23a644bc8c58fb7078e411c083979d0392059c42d997522b900760fd801d0e3a11fc6be84b3174a55da0fdc04307920074100871d03f615b426441fb88fe55dc2e6817107c1010e1e4801d0e3a16ec2de87a503f603d41f58043035a2bb45a496e108220a3413d85051f4e4254c048a6f059e593a282d06309d25a743b18598808707ec00e83eb0792080407a85bd0b761eb40218fa714de1374941912f246e48848c590c924ca48148198157047a59ec1a9882f11420de2021c1fb003a0fac10085bd0b761eb438e8ab71afa418c26084d32c3a070cb4f8587045a5dfc3678b570086209489792372442432493f87f324e507ee00e8201178614142dd85bd16923e748e98fb7225e48dc1e39047049e07ec0e4450584022f0c7ce851923a642e442d882b00124a0c89792372442411c51a8039047a14149a94bc38b76007438e8d7d096655dc2648ba589d6400c80090088993007410084c8959f46740ab90e0946b462ca8f90c889930a2426491d2904b013402390be8fe7055c06e8a34899342447ce90b9225e07ec91b43e1a1ae06ea1e3c0e701d2486200ec4c907c200740b683c71fc25e743dec7a50d77400c7d9450f809a1aea1e3c01d078e543a264c3e1003a05b42b784c908f63c4c2e687a50a1d0f8600e82010e3a11fc1f097711f5e03cc78e81ba8d9f1b1436784fa87c3007423f816d0ade17343d283e10a1f1eb40b68f1d2a1e04bc18b81031f3e171c7a08fb502a204ec11e968506f5133e3f5877b32450f86bd284ce803b08041f0801d0a1e05c4bce8fb68a1f2cac6858eea803b007428780cd009e0f8435e82010b7616f43d2808f0d221ef40d881ad1ec220947f047bd8b362cac7db865d1a162f0c5ef8ba5159e2faa287c3e1003a134c2b784f30b0e31fa00ec3e104021fcc3de801d20865e740b88f84803b132423d85cd02e2059c5958eeb23a64a0c91b922120de462c8ae850f047a00723dec3e104021ef470c4825849e2ad23dec5bd0b761ef41f08201099220940d881ad082229da412c201165666e458047bd87c2080470c83e10402127494190c920de40ec3de46918f0e1a443e647f387c21c743f98f6110493866941903b0a152096c268fb687c3080438e847f07c22094b0e840302e203f42e6808f1f5e1e9470c81ad01a213a420885991e921d5c3b58a590d821f34537824f03e9386610083e10e3a209420180fd1f5e1274269903b1fbd209610083e10e3a15bc41281b1019a06e47d7849d22ba462c8e9912f20de2b7c9c6863a904b08041f083eb104910463d28e190f9a1a442089092904b134c5958dd12316474c86490471e6d0f8638e8e8d219a14f424e8dd12316474c897923720de5c3c41283e09abb05346ae4f118aaa1662746c47f1c7b03f42a24701a9d21d443ab82bf0b31080610081a9036e100a1c7ca6f059d0806cdc96cf071e1c04144827b2bfa4a54a9d912f246e48848f6823d063e08040d381ab22ba2cdc9324201a00644bc800871d0ade474c1008fa71c7a2adcaaf90d709ce4132100d79d309a059c30e915d04020414a9894a88e030e3c94a8f110e0205c42e68079011a2aa2380c38f1e22435c38e87010fe6613494a81c1073a3edc7468457300d435e0a2858719c61732746c47f0a8e1bcc7465093884e1662788c71d071e1c043f9984d1c7a3eda380d6cf0ade1c042698f11034e31fa380c38f0e3a38f4788856d82e25e747d3438f8f5a0e3c2b681a70356424c04f83bb0512660c0c5802f320608ac3805093871e15b40d384d32d9e15bc63fd06f225e432463f915c8adb0e3cb678f11013e1eb42b78403073a06d41ec818b147200bcc81822b246e45742b692049e235b3c20181b51ba23c4270cc7a50eae1a642cc438f871e069c0da8402871f3d8470c85bd0b761eb4b67838f035607647d38a6f0e022424849438f9ec238643d296cf08060e7486b809f1f4e062c3e1811d0b320e3c801954ea1af1464788d8e91e22474a86ad20f22860d549044e198e3a386407e85bb2aee5b3c867d8e9160143360798e18a1870eec0c550bb8b12070285bc7e1216d42e66f081c902b6442285bc39f09ea1db2859c003295142c663685e1188d42be4a490ab907e216c6f04b0196022fd25fbc09317ed3e268d2908701ba003a35ed8292ae21af47c44f4f847a3d3a853c4631285429688f912521a615ec4f550a189226024278509f89aa485a55ad12f246e48848ae9265231647b4083831f156920a60728828a12f1d743ad9008a12b1244bab4fdf9fbe4322849d283225e432493f922122ba0374590509181b6039c84f508b990e36ec1e78d58a1132f746e5cbe90bca2ef2365d2c10379186630c86170d961b0c6e55085aeea0742841c6b90d820b3a7a9c18d1ea541fe5fa8d6317b93e86aa4822b061a0d1a7cfcfa11f3e171a839c9a10f1204c2807d073201e064c83f507b805607c44b15079a3a641bc0c7918aa0eb5514ac95071813e043c0c5503da07a49da836c381080941a624192d0a0cb) (q (ReplayFast.packedGroup 6 0x66c897496592ca154a5b9c3b11ae92c4675a8ca1076a33ca561d48f16e630241d98b9a95732fe45fe4a8181f254ea331c0db0cc51de63bd87790efa32f24f4c98f32ae2ae41c5426b84d60f4c9ba42d19d6a2dda110c22105a125f600c8d4c85ef0bdc774459d8a9e5fd4713450d8fb625f21c2c50d1c5216842ce8e5482f30e140bc45378a6e14c404749d184c600d24d9d1d30be24a22205c23f103d080e101840a930720c4a8f496981b63cda4b2d3851ca5247e3759336912709c460747698032394a366c6cd0ed213d4992482199124e746de4745a08a43e40cc91968e6b3b6407390848c67445c8c1819320b50e3e6d48cdf1a823ae43198c7686d70bc41ec836b07b20e3a370d077054643ea1d6c7070e6909c63708bcc823f047c337827107591cd63218e468dc32e8400c8b90871f0984cb8870d071d1ace83e82a3227d1aae22f846524d51aa638584fa8d231a448d180e3207d1a4607380e1209119560b698ee8c87120c23f873a8c670db419c41a18dd20682003c45d09ae001a022cf61008a175c800461585fe34ea309c04f00aa13ca022c04507d20fdc2de85bb0a0b5f9c52744d18efa32ea1b8c1c1073a06ea1b5c70d019653321acc6e931f50686268873882f30e0c047407f80a206ea022d9b907760f141b587a50342273c2e383af008a3d842ee850502f21a243e4807f1c96360c5618cbf27ce26dc17e89670806150c1e683d932e6314a0bcc6eb0b761cec6e687350e16184c50c963b010a2cac1498457085e18ccac4820a80ff166c03f877b0dd64f442de85bb0cba1f240bc81d908060f341ec89ef32ce63e44928ceb183224a464a41798d121a5432e8aaf16220d64540407f9aca328432a812512da23ac0bc84190842260a022c59b075e16ec2de81a106d6141437587a5008a360c5618cbf0c861cec7fe853718a61f9404786911c961b7c3f68d1c808b4b5437587a50c2a247c321873b1ffa14dc3f2808f0d2227bc0228cdf1d62281c03f8c76808b1dec1b88ce51832325436f825b00890dc61b886a39a6e178468a4371a16204943f683cf0dbe0dc474b4615a5aa27a2282c6eb0b7a16ec5e68ba116ee18542828baa8c871bac3448aaf0a6e02ecbe984d10d925a441494615a7a23014307877b0fae1b8c3f389670c2a1cd47fe870b16c2656c5de46158cba1a241ac8bfc8a0b270c3d285050e763ff429b8b610fca023c3488bfd0dbe1fb45c8450593861a245578bfd0a6e1b7c9a58b910fda2d821b5c3c51ec2166c6e9836a834306847b0801d075e166c7738e531baa302c3bd86e30fce25b44b388eb11fe3a8cc29854d1b72159c1dc8e0687270bec4e843718ef60dc42a6938686d7175c4d941a18776007460587a51b720dac1e28c0b1ca63d8477383af1c0e33bc1c981c505fa068442988590a8625cc355439385fa3d8477383af0b360e4c30a840306ce1f1c4e8850511261b7c4778ed102f21064c3d46159ec23b9c1f3861510421f321c9c2fd1ec23b9c3bd865d0f861f2420183cd32ce249430a86a90d461b7c1c98ed10a861dfc37083d91dba1d146418d55042a190a30ac3cd2f5e0f64641407f8dbe5eba00ec01d00fe1c741d783f307ee1acc30a89652001185630a86170e3a3da45ed8ff30be63ab24b2c71d0c2e1acc834859b09fa11fc553966329d2185430b8f8512ca25a2786c25b0d6d31f6789910a80ff0f2403f48e9809e3eb23e2c44b0069195e32b8f0c8d7b0d54885407f803a1f141f483f707e601fc35e85dd27c615bc5d280d323a648dc94192651a1603a40ad81d110b620fc474915d03664b0c50346bd8f8a007403f82830bae1af23e2c01d07ee0fa4b068c7d05065b3c3e24c7d8bae06f45808f1d1f391f162eb90ce82971e142e6407f8e3a007423f87c52afa0fdc1f48fb300fe1f742488fb480ff3ecc00e82830e3a11fc1fb957d093a15bc03f814b02da175cc74915d225e41bc8e980e118f93ed60e084eb04e901fe7d9871d003a11fc3e283e907ee11fc2e687a501fe11fc0e097e709d238b403f4fb3803a059c028847f149d3e1630a86170e3a2b4c5ed4d499a923e7c9048f851f430c7c8ed4f9fa7d60a8415290989bbf117c6ef4f85a412414c7b2d2092286440459b920e9ea7446482e819323092c5658a91009e93025c4cc4f4181e63eba220c40908ba1102793c23d187d3c4e0cc90509e1740748804f078be6072a746c18d220939168e28c73239525a64b491d49c3320fc42d8da4803b0074707c3c90bad31f663e8da49bbf252439788449b8305540ad90fc800f002440e8007101a20bc46180c513d642f26d5d1250332419a666ca0b2421320614491da98fb216c42e883f27365b0409d4bf7829e07225f5cf610bad2f0e08494a8974b3e5c2794aed81b6072a4ccc0e9133113260aa84c8957752347d04aa1830e406a51ac1551e1527be55d89ee886b038421a40ad815a062a466c15d119923a60a788e892f31b6c7074705808e1c12384c2390e1124f60a69594904b03d483a4809829a37023f9c3c51e0d189623c893c8927185c312442b892610aa0bdc70b02f5188e3d28dde892f125c31147bd807231f23d3c0e10f4d15b63ba8daa8a0b1df466644c981c22022208c6fb19010f863d58aa0878f3c9c7a98f64840320fc4a441fb9c8a497200ec01d12f200740b981fb003a) (ReplayFast.packedGroup 6 0x3afc36d87e712ce150c5918c768c8b1df456c40d381a62fcc3228e7133062f6c7484ce38fae1dec2a5949717a919165038e711b523afc63b8d411d721e7c17f825b0dfe65cc10a88ad26c6191234dcebb0d3628dc24084f289a31dec2684bf397e63afc762838116da0d9c6a08cdf1ea225b444883931c812fce762802117e639c46d48e411a823ac42a5879f05fe277a5f9c7a30f0e57925edc5e51c152e6674785e51c112dc66c985e51ad918569fb8e6b1d7a368c7458771076a18542a793711d6660fcc4643ad875a1ce2010c0210b852c8e9e58d40935f067c4d7494d8f3e0bfc4a64af99dc23d8a541d115237206348c048778bae3e72267c54b024a133a408c16d2a1e04bc1e28029017a2e623f7d3e923491fae3b095a08c33087cacc4505876a1b6c3f74021abc20082264c5d516560a0c7e843958992416213acf0b234903465ed9252804309d417882750042190c06885c502ce05b41ca8bf51ec22c8a1cac1bb31924b54b7040d197ea008413a86431f1a4afc3f28405078a09d40bb80d107aa0f641e68f610dd64f4422b8ec51b9227cc5028da918ee1c2c0bd877d27e25b9c6e3427581a20f541ec83cd1ec2008428283ed07d209d41ca8bf50fd605b4097830f0bae0d1c13f8b98872b2db430c427587d20fb41e68f610f5a05dc0db81b5072a09d418b86cc872b2db41ca47ebb17e2542366d1b9245242b47fb80db03a2217c450837b046608e48fc954923c5141601085050d9a3d842eb8edc8d9b03441ea83d9079a3d841d783c50c333afc76295cd12ce28146d497b718ed141606881b713e60084282840502e60e1c95f85c50f62338a282cf6101a20f540bb83cd075e0f141cac9ef1d8a3afc36d87eb12ce150c1ca8da8850b286c7cc818f1f9909d65fa80d39d8a0ed46d440d181a21f24069802102ce40640b683ff13e6649c1dd8bf5140e20420c3cf6f037d034657c82f113e62be401097e71ec2034423f80ff2afa1f9424880d302ce05b40e0992709d213ac0c382750d9a21da13aca071cce381c1a287651f0d061e7dd82750ea61d6c3e640d381a211fc57c80210a0903464f98af900425f9c7b08619030e05cc3e087c707022fcc1f988e901a6034423a8ac70cb62db450382851f82568232dc9a12c5253745218ff300690a165038e66830f27cc30c8af900425f9c7b082850fc2196c0b3816d037a07042eb8187077651d4b148a4315062dc45fa4a838bae3dd42778bf51d8a2a0c1db8a049507452c8888d032489196e14292c300425f9c14289f31eba061c31389f50b8a1ec423d83bb29ba58a43b58aa11486105a142c9f30c322be40108f61050a059c0b681c1324e281c5418e05068a09fc32d8bf49c0b2db45fa8e671f82196c27684ef1ee92a0e503828310222fd2142caf900420a140de962f1c0a0ffa142c9f315f20084bf38f611eba136c0e099270c4e281c4fa85c52a821ec423d82851cce381c7c8876b1505399e5b68bf52292443491c8d038af63ab2142c283050a2fd4c708d029c0b3d841418bf51647175c5954af980422be43e4840295f3008457c8173070e2fcc00d873b1ec22c8a681d6e10bba46ea5f9c1bf1b6e070257cc02108051ca63c4838a8043170c01081d907de0fe4a5b87290c862be43f2472980420fe47b087c915b611fc591402180420fc40d887291cce3f2416a8aa907ba27ca394c7290c862b6a394c7291ec200841ee8adb09062c8e7d38ebe911f417490780e31fbd0086010872988fe2b6a15fc0dd17e5008633d8021057e340c30989a707760ff215fc67b0042120c0b8872903b2340c4478687057e06a427984571b910afe33d80210906340c0b88613134e25ac39481d9111e1a1c127822d0c3229bc3df907f057e070c02084f2857f0ff43d681ad140e3f742e38f53164609ec14682be964749647f59151245615ec5914d038cf627ca08fce051cd61794745402193e6184c01081d9023e399c55481a92585047e01083bb004227cc30981d9134258a45218d031fc226840b883a720e605243b0811e804300842e14d03835227d4554402193e63d8430981d915b627d468185d708ea2aa485080d301a202f46e78a070041407604d834920371d843e64ff38ed64f82756cead1c4d3f863ab875f0f993f7e9079151216a48ac5f991fe9f6b48fc92a9115245245349ee8241166d07ee0fd920e823f1f3456d8f8d0eb24f8408f4fb397d6170a0fcd26522ba48dc91081f92315235646a99449f5b08cc11e91f49f0b408406c90869ed30bc49954f3788ee5a545374a0fa35643b418f91908107022c04185448d1b1a345078f368d1b283c8e8468b8d1a1a2c047440f88f2103a582c09705b50bce5d1828f05e61bac995862d069e07ac6d097de8a47148c38596e516091cc607f873109553cde2f791ce824f05640934f13820e5d34c3c4ef186aa285a060c9b301823b667b08d50818326cc76c8edd1d8a0f5477892ff30420302778c3d520fe3904a3a981514093b767e8907e9db326cc6d4907f1d8a0ed49294ecf8ae611842d94ead824a330a723c23d1d9d2fb69d4951e96db2db45f68b6d076a0edc64e4dc78dbe371a703d2a51aa1375618e8c4a8b4f169c2d08bbe99d72bfc1a44cbd821e027c0c583d528ea2ffa60cd2a502461d8477840b781c202da604d25323a606748374bdba3a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71e03d81c72bc228b4a0f946b1ade15c44e2877132f25824adc45719ae6309c5868cf4838f034c03d95e1076a077494995df0df21c3c38b8793038e154c3b885710e9a1ad415685e518cd0ab6156833905ae0d9c832474d85fe0ed46fd8c410a9e0f3c81745718ae234c20e3c3b50cf61b6c30484fd038e1dc43f3896f12ce24c42a187210cca1d3417f93cb13be31923a6cd2f0bca34320e3c6db076a1f5c45989670a0a1d346f18e9b0bca071c63448b3876a150c3a693cb18d21794621474d9a66179468841c784b60f3c0e393ca8d6b179474c44d1989a4f2c68c407b89a201ec49f450d9cae33cc6e98393134a159a03dc07b0e9a22cc28685e51d3e1e6c30785e51c6e338c17f8d368a1b0ed4700854f02fa5734055896711fe173c35a89231a2913962f28ea080f701ec268ce7f1d0a36446fa8e650db60ed40be848b003e38a203dc07b01a50f46104980280f724fc459850d09a20f441e6995f076a0f6403d8a732fc901ee1c0877f18a601ec72543d18a1a13441ec83d109ca29ce3b883b529f228be17f879f076a259c4ef85430ef34f2c63644e599e2321c400855287cb33c47a8855287a30bfc3cf83b507b20f341e8877907ca13944b38543316e338c2ce4a2d9ae217946cc4781813652d4a2b906d0b82293a286c50d09a224fc45983b505fe1e7c3c08771145a3a8c4ef94f8945b1dc400c83b505fe1e7c2728e3713bf259c47f896d0fae153cc2149c58bca366a49fce230bca3aa2459cd770bca367a3a6c74d1c391e0671085e51d4d1d362f28ea28de30494c9a43019c6e0c046364615949e100a286d51b0a1916769e58c528a1b13442ce850d0efe0e041e8450d83ba1ac46de850d076233ca286c79f03ba1f6c17f8dd31dae33cc30687810a1a208c455888d27960c9c644836705be100a2cec4d103ba1ac41e886150b391ac61e28afc8b3b13441e8859c87cb394c1f28ed08c2b179430a8e1c8c8b0edc1da8c968c2b1b6c6bb879f05fe05f44ef86b119c916767548ea30f3e367c36d8cd51d2e183432244d189a234da2b8c5e51a1d13462f28d1487cb183467143d18f461e1ca31867d30061dfca2b9459049a3c7a069c0d31b1200845d98bd10bca2f7a010c0d3004225541e843e3afe23b6a1e8c0d3161e034c6c480211a7a2dc4069802107a20f8c7b08309039e38eca0f81cf02fa38e42f28d0932c230f21f1cf610612073c715402181a62c3c01041818de26172010c0d300420f8c0c0830907ca39ac75e8e8b28d63acc268947519b1134630787d70a9e34ec4e28e8687cb0604069802107c60f441f28eb728ea0c24332860f1d1e1f64737854f19ba255c69f43e587a2060418480d300420f8c1f28b450ec253721a8d87506a215c21f2c3e528ea32ba1f2c93f12de25b49b1891d15b21344332836087a351ac0694181abc2034a010c18101a60f446d38ebd1d1e05f401083091a7e0f741f28937115a4d8cca593711d6d0f9662b8c7487a3034c539859d05360f941e883b533062dc21e8c3090c2a1b6c3b88e050fce25bc4b69363123a0f446c38d9319f2153c9b88d6f310e304cc3a43d18db60c243b887e712ce150c4b693710e9a05f41e88e691a4231bca4843d18fce259c2a188ff0a9e126cc2e86b5091e123449184ad145e28b41e88305060e202c459474d9cb23a245738d2c8b3b29cc184877101a616741da83dd1b4630b4adc896f26c64dc43a6459d86121dc42ce8da3185a1b6c3f3896f26c651ac3a6ccf9329635ba2cec3090ee2167473586151a763a2c2a78797079a548a2cec3090ee21b6c3f3896f12ce24c447f85431646318c3a682ff02fa3074c2e83cd26e234e42ce89f095b335b473485e51c0529ce0c0802181a60084a5746afafe21c82268cd2109a234222cec2a11db51346cbc8d388303034c0c08e3f039e0c249678b98830313445b685d71c0a381c4b6859d1b0e327467c8d930a9e1e7c53981808b3b2db40698e071c0a16741f28ad90612073c71d8cbb1c5605f43574ad981a62db496c859d9c0e259c2a188ff09a2318c56c817d0b3a5f5a62bd98317311abe4b3854311fe25b453983990d5e1ad46e7849b26e239a256ccad91647318c0be8b23095a315c35a849a98c7318c9e58d2c9647096c9e58b22995f330c66885e5195d2e665cc8e6e96e32dc46c34e058fae1f6c6d34dcf923a1ddc33283610ae234825edc7112fa12d5e1ec84a496971d843e740d3a0fe034c1e180d3169636bc66f4b4b9b9e1bdc0698265012239c43f08e911a8238143cf854f1d8a3afc36d8bdb0ff62d5c5a546b18efa0edc3f387fb12ce1ac4c244dcf81a60f0c6e780d3004237de375826525860bc41dd8df70529373e06983c301a639c474885d91b9e3b142a78ebf0dba0f541dd94751a82337c3cf87fb076e3f2a4f1c3d528ea278c17883bb29ba10041fe876103aa0bb40f793f50715381e26887e89c0b5da44f94df78bb264ec06048d981be2364a8f4d3d9a7a389a6e3d2510aea453269ecf611a79034e76c80d29b530bf43bb82138fb6084a6b6ce591d1265e46fb4d038a9e604a4edc9b713b5034e6d48ec51ce20ed40698d4105fe1e7c6a88e410a96627c4ef8a071d622fce3868bf2991f07dcba24bf385c65b9a591c4ad02fa34b256cc2fd05fe323a069c0d3330627ca069cec51b520ed406983090ee2) (ReplayFast.packedGroup 6 0x123600f80d307aa07741dd92c307fe10046db86ac890b0eecc96444d842a47ea180c3d507764b0ca3d840107fe062457b82ef017a0c02182c71305a501ee17787ae803f094c6c480d3003e094c03d8d9103ba3d84a7583c9285a1dbc3c58305331236ec6b289650a9e360c2cf98d11b610c166cd8d5f1af636542a5859f121a63440fb99851b3101ee1298d8900f5097e68f8e250032398203dc253003e034ccc98f6104be01ec22685531cfe0c143cb89cb19dd11360ee942d04be3d840be94eb07925f543c5844d07620494c9e444d994e33c4af48ce480f7394c0ee942d330653acbea8c530f1632fc6df825b2f720ec436e807a84bf113412f87db03ba3d847328ea3060a3a9c2948cd50c120494272950f1e55113612f99891c610d9622b855884bf0d947b08e3704be39821b2ce371ec20774a1694eb0f163a9c6e283651d2d10cec74962120f1094e00f8253086611342428b0f1ae217946c54485889a2c3c6cc444da8d635bca0f95e1089a1f64242854d091a17946c68c2919ee19943ba8a5b112a3262246d46b1ade507c6b98c2719ea19943ba8a5b112a325a242cd790bca359a226d46b1ade35ac6c28d9b288e35ea219c6f104a7007c25082528733006468743978032341a129c01f1ec2094a182c90112c9094e15682531d5e00641828d2a86cb167c3cb8596860b179469b4253afc63a9a03dce371c96183435b401f80f6362400f8dbd00f636241294269a37241640c7918084a701eccc18252844309a41104301b2ca26bc24342e781360c02157d06f24a6067c897425384a6007c17b425381a601ec00f839704a614ac29085db1042356c6448ee304b64ebc10a82af14564812157c5ff0b820abc173812f005e00a4115916b232e063c05e904485cf3f4459583af2dc25f241b242afab122a04aa0822b0e89094e069807b003e07741cb8d5b1912181c2ed83050c1216fc5138613055e0b9c3f28a4d0732094c32e8405075e4f2c456936312523b8a1ccc393026a293c7c98ee685cf0334be7804103750abe1e786090b7e184c0bb8457126e372445682e717e25f3c98a86f9017e06dc3f28ac5055d0e5e38887a3312a07741cb852b0a42149c3f285db1ab618146448a750d0e5ad43e6821d0ede026cca283af279622ac47588911d0a546c286439783ba1c443d198950c2e181c30485db0b7e124424282e70fca2934226877f0d0e10ccb5a87cd043a1d4cca2900909950c1e0be8e851bb233cc3cb854f1a063ad46d4401f80f6362400f43058e16121437485290c26289cad8934c803f01ec00f870b01a614a4be9401f80f6007c6dc8d551cfe0ed4751817d0a9e02ac9e5998319050c060bc87ce803f034c03d81dd003e33fc6c8879f1b060c04c058c350dfe0c141db8ca10dee026c3bd8a6b0db656e44b7896d126223ac48e83071b76167cc2292f71b610e4e1e28a4f20d90c163bd86db0fce25b448e889111d633fc3cf83051b76167c93089f9252e4bdc65084190cba52ec6d843058ef61b6c3f3896d12de24c437f8a6b060a0c1e1e283068603360c0ee8d6506020ebc1db8ca1330630d437f877b14d61b6cadc896f12620c1c6dd92ad185e60ec6d84307a0da0e0416b82eb05de1c8c5269510860335946c1877b0db61f9c4b388ff06024d040bb98171b3d0c16448854b19fe1e7c3eb8ca113de0e4c78a98b906ce36c43bf8d6e8603360c3bd86db0fce35944b688910a9633fc3cf83011b764ab461792611b6219743298ca08603077418081770bb6181c3028f9d0a562042180c7ad19fe07741808317078a1ac41c09181036e06d436643019b0632843fd81251eae2ffc795401f876a007c6958e290a0a259c2a193cb0e85007ecc183b5003e0c041828c530ef628bc282430584b60f3c1cb401f876a077436d84d3184a29045228d1d04b61dec2a5850512da259c47588f111fe150c69b817d302e007cc4c83991a02123c24683cd0e8e0c1418389ef0a42202c30488c51082166c2b385632cda15fc22e843f164a1ac46ac4743b306318239bc77b0ee236022b8c25b0e0615c21f2c3b507ca33c4753871792ce0bf40be854332311ad63b8879705fa277ca4d4397876a153c0be80ab072d01ee03d8b0f00f6034c35a82e92f2e0f6457d870f8e1a1bac130997f299a5b84cc782928d6b1ad49d042138e921d0c3a582130b9d1ad635a86f19b3e2b2c6c846b5876a1ad46fa8e6502fa34ac17f86d91c511ad635a85e5076a0c0469b46b59c02311c0be86b5126e345235ac17d076a22bc9b5890712e6249c6f245718dc61ada210c4210f1a23bc4fc44e585fa1bc2156ce210e6e37920e3c08f148e201a03dc07b038e0ab46c78d750bca3672156c2ad1c36139473e42ada83e5784a3582ad1d02398c62f8e770ae234a2156ca51055a1ad438787170f2e65e4492892b253a205444e85e51a6a08543a6c3dd06bd1c5e2f28e9c8e1f179475246b59c3e37fc70a8d130ae305f4cb042ad98d6179462241c781a601ec0e382ad1b1657846c687712b7225bc9b18571283e30a22b8cd8d1b1651ac2b842adabc20ab472f85530d6a507c62d46b58ee2096c69283cf0c690ab6a0f946b14a251aca0f86db0cf60ed40ee860909fa0ab4a7c896f12ce24c447f85430e42199472e8c591a4605f41e78180855b317473a82ad1a4d15c66b7994b19ed)) (q (ReplayFast.packedGroup 6 0x1d4e2368ce68e9f135426c90be8d6b1ad42c8474b81e61ad23a4d49516511d1e0e081bf028e6152399c7b33179179e95982652da1105e0df81472fce07d41678a59082e16342f34003807200dc001813b20251a8679b864f0d41179ebf382cd03ea0b3c5338a9d08262cca2b5c56b0bcd079e8c9918f0e66079a3a2d187031a44823a1d1751d1a469a38bd4cd26220b32342ca3515c21a12378c22b045200ac04280d48dc75de47c746cd94b2299c7e28034890b354465b8cf10bc2121235bc9650a0e0ab61568d768d6b13a427246b18f621662342d1a902ae056c875452d88d614549c0852c8cb7562452e81470315185e2de85bb011d138634284e08bcf30dc8d945ab80ee01d41c5459f854a423a2bfc1eb20f515c61318a588ad715ac0c8819b21b115ae8b1819521d10c1e67683070aa5159e6288c23003230ca12ec5530ace0974a4d896d12ce22442a1991b1afe498467d425d84ba39422b3cc31189e00646104559813e0e940c54143826a04cca8781428a5b11ac2d945278c8a32d2272c4730a89133ea4a87b0895b47c484d441b84ee13121dbd10b22f2064c828428b851646021b0c1692d7d0a2e803911484a705cc2e2421388e65dc2041c28b1aa501ee1b0821300f62c3c1db407b810601ea109c2130786094a041c3611ec2106c1098083076339842f08df081070d8420d8213076e2554a3583b1010612321d8ccab1bb6379c6b48ded0f2a272a041cf610bda170c2568083026a17846608e2513b20ec2256c5071ec217b42e192810bc22762246c5e11cbd106e03d85e30835121665c8c9b0032323220dc361083601ec10985df12aa3d842428cb31952325c00c8c8a890b51ac4aa8f61090a37e46b58ddd0c1e1f6c27244859bc635cc70987db05fa12121dbc5ed042627ca1b0c213091a0d841db8cab0bc2330224fc6652b7221f44bc43b7842612342f18213091a127c1b0c213083612b4267848d06c2178473143618836084c25684cf091a149c2f083b70efa0f742968e611cbe53e49a4896d26e21d4468f8891123a397417d836d06c250e4192865d191e396a296c3b70dfa141c7648e610cca179a293d5e10835133e6f983dd0efa0edcaf08df129f225b4448891d099e37bc9a493710ea234146f682fb06da0d84a1c83250cba323c6f544cf9be20edca7c896d123a4dc46f6866506c23412256c213091a178c10984ad091a177c6ff44ad8836084c3be848d293625b448e95e10bbe37f42d087b91a0d127e2ef8cac86d70ba41ec840303aa0daa244c69313b51216307879b0ad5106e109841b09190f961ea82650776121417889e31b660ff40ea8643070e5a7a1d8c12522550c1ea478c9f182e0c1c6494359876a0c1e9e5936129f1084e6c4821285ab1ddc3dc421384260bbc2f682d505e24b542ea95fc85ab0244109852d05de17b4178998305aa2c4418383590cba0ec47428ccf1b223184732871729350ec658883b119e633c4a7c87970b421dc4b0843b1962221fc3cb85a10eee1ed44ac880f0fd22e12183c2ef0bda024416a8b1133060c1c7428ccf1b86364463085270dc60bf412d84ad02fa3992183c2ef0bda024416a998305e2280c1778b1114f60c1c2f685d90e16526c3be896d12ce25c448e8543102621fc2d0849f0cba5e0427e85f713c2071417e89cd32320f340bb81bd0c2e06fa16ac70b0fc209949988df7077636cc16a88028427084c248852d05de17b426783e5322212247418ccf1cca3644630877702fa0ec417e9919070a38a445594b90b5512261e495191406546c2f683850b8627843ed83b105fa3f1c43f87970e9e15ac9b58e3718a605f4c8c43e5899e14b41778b1133061ac453d83e51dce154c7518cef0d6a36e21f2c5ed140a2c442f6848907ca16842e1891287cb0f9477444899b76168424444cf8786159a244cdbd1b061b6c26742138a5a0bbc2ac8571330615fc7418ccf1cca39fc6e18d9118c21ddc1d882fd02fa122436e825b0dfe084cb22457f940624e41d883c90bda21fc2d085c30baa493a2b8c5590a5a0bbc2f68b11330617647ff83070ae2399473f8dc31b22318436d86ff1e1915c618385ed0bb215c453d43079b7a3ba41838ea88ae317b450285ed12720f942d086b525123a8c6e28fc31eb115661e182ef0bda17641dd855924a510b63c3868f085914b67b0859f05de660c588865b0e161bacca182f10a5a5b9c9e88ecb0afe36447428e6518c2370c2b88e788aff3da434a8091139e200c37582f127a23fbc2f685d9240a177c2bf465b8b3e2c44cc1865b0d6336447428ccf1cca318473f825b0db60bf43be817d0959196e177859f3306196a343cfa12411196e5888b852b7a57344b385430bbe367c3bc8d368c2f5b849608b2a8b3f3d842b3c2ef0b3e15662b385df0ab1167e1dd82ef0bda175c929457f98da3a7c10a8d368acf3a141db8cce8ab33aa41db8cd48a9f468c8b8818f209113de8d5984722110c060d684f685df007c6d7807a815f183c38181d680f7123400f80d307aa0774bf380af00f60c02057c3d503ba5f9c1dd83ff080202bc17785bf14f10c06180860880f70f5496183bb031201ec1ff84010cb629e2180c521060114ae2fc84328a5305dc96145278ee21df4665450d8dfa19945eb450583ba0f5424244cb8ee256e2246c48d003e034c247c1dd2965) (q (ReplayFast.packedGroup 6 0x11cc0219682834701ac03d859105b6124c0ba82e90352077403e85dd057d068616d807b0b2201ac249817505d207740d4807d0bba1c3c2a782be80fb0bc4035807b05b61644249817505d206a49e786e903ba0154cdc807d04d6175c29881e71562201c29b407d85b60ff41d7806b00f61644249817505d206a49e786e90faa07740ec81c500aa1c74cdc836b0a9e144c98581a3034213f429b822d1e363544447908b0c8a1ddc40785f70b5e3dec03e89091a92314a03ec07d280e038c06e9010834701ec16d859100d6124c0ba82e90dd20dac1fe854f0a261f54cdc81dd035235441d793cf038a015421c817701620a240d1825710ae215442988590cba11dc9b1891d0a8625cc9fe98eb212e1e4c37c86411ade13446a4882112ba4cfc64242e980aa100c17486ad088e291a249c12d07f70bc42014007a2ae454c83e800722b10b6e178806b05b606ac1e4840485b70bc41ec806b036e06d41ea81ab0e3a01ec2a783fb0bda0b6c5ff8a391ba23e2413a81d11e4e5dda16dc1b50a220f541ec81ab080a153c0db82db092514462db87d4892728e41448f1b09262a04b0a44938dd64f4c2f6871d0ade127428885332dee02ecc2a84570e0e1cecaf985190c12192401281030d16190c034869d08aa08b444b81d110b6218441f8885092652a416e91408a9f1bacac484f6891301143ea41a18b2a06821fdc06b036e06d41e3c5d7057d0b6e0d583fa80d70bc403540a3a47e6424845406b80f601ac0e380a28527485c851921318e645ca0e3c1d503ba53ac1e483fd035e1f9c321814a8147028c0e382932dc21bac49f836b09ed0a4e37492d506d6593c14941c780f601ac0ee81d9038e028c0278489035a0f1ccdc92c332fe49940fc9205246e4884845836d11d5028e0e383c700f601ac0ee81d93372028c16d940f0dd613dc01580bd25aa499491090c9054a24da16dc06b03aa071c051854f078e1c7416d454f8dd6153c1b5cffd269612041b542db85b65fea2a7c131005e13de2d682228147071c1e3806b0a9e4f3c27b81c3258240ec0ec80bd2a56028c8019001123d165636093c28a9f01ec03581c7078e0774cdc854e84af095c39d448987fa011424487d28a9f0b34298c4dd126d144e3838681294d095e12b853685e707743d280452eba16543e98055136d071e03583eb038e0bcc1e3851300d513de3858cdb0e71071e1ec806b07d60f1c0e399852a92144a0e3c4f707b201ac1f583c703b2075437485310a26014caa481c720f608aa289c1af03620afa27bc3d900d60fac0d781b1078e076439d88b3057d0f1e035831583ba175a0f4cf650d0e4402035c405079201aa053c60513663542035c06b08060f640f48293014e144a0f4c40508060f54375807b00d607a427b86430a9e01440a381452582160cb8d8b2b051203e404782570d1656c4a4a96f7017a1e4418a8af9078e1db22a7c4f700f601ac38e856f0a262cac827816d0262040c2a7823d0d22243416e8151255e220a289c1bb3192650cb7044f7880a01ec035871d337218144d9851325825ff427b868516561cd41448a0f19bd144e3ea8d5083d301acbe9870b20f26324053d2c11f3901ae20183d9080a01ec03580a70792144c0f482930b72228a053c40307b201ac202807b014e05141e4851283cf079c39c451380a61bac0f482931146597407c85390056071c11542938dd625e20f4d7d303cf1cec383994c814f0f640dd859105261f7437380a732ee182429d80a880d710141e481e92a1e190c20183d9080a1c7403d86eb0bae17b4ac085b70b724f4c2fc86c90e0e176c24e81a131920a24b2780bb098601440a3805b00d214640478f4b045a079c28982dd1112221c471886303a201ac28e8f548a2737040e8885b10c220ac249909d0e8a45bc26f951e8927237cb99897f0a25079e8df81e705ba4c6444488e30a3a1d0c0ab90e883cf2b3c0f341a18e761bac73d81a083d310141e481e8814f06ec2c889c50e820be477c84b1014e124a4e2cf61135f66e44d2c68d1aa107a60f485d685271bac1ec81bb0b22175c30493d305f23be4b27802b04ce1eaca6587072c560a4a4bcc93f1fde16b6403822a857f4574902923724420afc864407d80fa501c2d6931892235724488441b81ee106a4b8d005032a065c811441b8836604249fc1f1319d24e6421829c926f42c463b4927a92a088a2b2c7b30ac9244e1238ef49223164c3f3876b14c118ce3d2814285b718ccc0c900f047a2c1416d80932061243689d9027031e44ca478c3550f665bc2341c7951a9d1a063d58681312a1a0c195459f8542167a410c82129f2422a477c0df1e7123ae1508c248b5f057c0a985af21164512459d4552a9241ea457c3530e1122b62c8859311571eac22a43fb87f60eec83848978a3246fc98c8eaa901f244440787e910412256960895090fb05442b24645912e3252293c64516e6149a409c44708921c6a3e2d2c117fe06ea225d61d166a0ea4225977e8c27184c3e284f29023164402a8a5c8ff706ac0d385590b251f9e3a887570b251f6606f87b989b2547a3d7d227221206548bb479b84c21c5c1494797954253722b2c3550ac91ad607981b30d6915663b585570ab10fee970907107aa0fea3c6c58527991dfe024885b10be20fc859881c8e9f1d3c81e4779828e5c6c2c190b730a9) (ReplayFast.packedGroup 6 0x175c0d3915d225e494c91b926506aa0c7464a4043800e07640ea807b0086069c0518f6100d253aa051c0072c8600041fb80a30bae0aba051c00100860bac00381d903aa01ec051828b0b7627da145c0010086028c13f8007034e590c1fb83f103aa01eccdc979d16223ed2051c00105be0bac0038043034e0fdc1f881d903aa01eccdc87d50b2228dc58880a28087001c03d81d503b200041fb9643001e3d8452b8069035a1d5c3a883f12c3a010ccdc8d5106d60a2c7a983b707f652542e6847f15521adc57743fb80f6163c03d99b905d60b7c51b908b12e219143d9831d22550dae03d99b9000e00041fb9643001e3d846a881d503b2295c03481ad07e25874021827f2bfa0daca4a971d08fe2aa424286b71e990dae03d8001000e0fdcb21800f14ae1d5c3a8858f337207543aa87dd07e2587402187f108360b7c4098a4e80d31f9c2678e2c800f01ec000836b000e01a40da83ff2032383cc74406980f60dac03498e9078e121c99e800100f6010c1b58069078e121c1f481c10912001ccdc8d5107f600744b243fb8d6a1a321e3d0252082067c877406980f6010c000836b1472001ccdc856f203203dc141953b07aa06dc175827f01a2130c25f8069078e10e47b092cd1aa25394c2a958902064c241fd913d183e421c80691c111de473a1fdca5f03360fea21cc5d701a10fee2f9924c878f1f544d240079e7e3e742eb83c717d666e41e48d5107fe06e426484bf000e1a321e3c7dd037a06ecc6483e914ae09dc143870086d766e4960950f0c661f9ca7580a78bae029a183d2630bde4972179c2831e7d09ee54481bc84bb064486f400f8bae0682001c07b33722592000c00100060f241fe40038002000c0ea81dd00f606bc1f58a570fce38b423a814a8003097400780030002069c0d4827b24ca44bc910923722ba432411e8355166e0c7c152812523da1c5c60d4001a586000c03d99b904ba0ff4007827b05e640ec8979221246e0a6c144823d23da2ad418f81ad2192037400042f3a4ca40ec8979237051247b418f864485b717bc146c71f251509ee18a800284bb000c1f583d503ba01eccdc85d704032c4492941a1a25e462c0ca925282030a4c90e406b8c561e6a007d6430005001e2b781bb1f46051c0a2805b0be663bc16d4003880a0f24201804300f615bc03585ed04ba06d40db851117fe28e40038dd1001e164413a810103a2216c41f8003001240a44a4813f221644ac1ab823d0e6643ec3509130820301ec2b7804300d617b4201825d036a06dc2888bff000e003c2c882751ba228e43088f0f23a23e248d786a1047a1ccc8ea400f801e001c295806a801f01ac304840304ba06dc003810100f657cc0d087b1045a37440da804317fe28e428881770bda0f5420283af07b215bc13a81c7001e3b347fc81d120521a8442d82010dc10686035807b0c1216d4201825d036e001c08095f31ba206d40218bff147214440bb85ed080a0ebc1ec83d50ade09d458c82e9202e071c0e88dab1ff2218422f8a6f1e4e0012003c40304ba06d403d804300d62ffc0db85ed07aa10141ec99b90ade09ec14680072ef62a0429084b30a5e115cc2a81030aae06842cc84551472488417980e703a2216c41f813b22b90bce7c48f6b238d06863d581a0800f100c1ea840504ba06d40358bff147206dc2f686090c0e146417981d110b620fc003807b2be60a242b78009060e0dac2ed438f9f7e25247f8436b8bda15bc26180bb00d261543d88103045a04ec551915308ca4562003c06b080609740db85ed0a3206d403d8bff14720f54202828905e6074442d883f1186181c30485b52be6176c58c856f098602ec03490a513ee25241168006860f44044a4914285e701ac03d840304ba06d40218bff147214440db8177080a0ebc1ec83d50ade0bcc007c519001e071c3508f9885e71464174d1cf21de472c843913d1632377a12ec06b0806101403d825d0c660ba4288425d80d6100c202807b04ba4b04174c1b9028a051c02885ed0ade3cfc7ce8f9b051209ac3048fa300b616d42ed8009098602ec034808f045a0b6c8238aa308be119493742dba2d23914843426b897e176a12ec07b00d61014021825d2a1e28e416d85db04d606ec0278f3f04f6632404e84ef147a13147978f5b031a3daa16dc1bb1656181cc6485212dc109ae71685b90b6a06ec2f68f3f1f3a3e6c144828d31925b845a485f900d2134ca5e849d098608b4b128fa30d2e03ac3108f9326fe3fd47c0425d80f6100c1ec806b0376164430286090bb612fc77c87ab04af050c79f41e78f563be20e3c25d060d01ae03d8405080601ac0da8489036e0f641ea99b92b12175c1e38927014d01ae201840500f601ac31981a397d63e72035c3d507b201eccdc8877075e01ec960806b0376068ca8785930f563be4346838f0611068e03d92c12a1e16420d0c71b212d01ae3ab87630ebe1d9cc39404380d60b6c02181a707f5010e178804282eb01540ec81d5146e0cac239873a8087010c03d82db038e100a021c2f105b6100c03d83fd05e6010c43d81d50c86173203ecf9f241e47d415590a280870b6c035807b0b22124c0ba82e903ba01f4c9d85dd00860fdc157404380f61f5403582db092605d42c882e903ba07640d4807d2e021774c9d87e70ade068413581a32a923c94328873b0d8e)))) (q (q (ReplayFast.packedGroup 6 0xdf45554315aa923e0c11142e98c961a5a167c31703f10af6a82893c85531dc424f428b9fca0d541e3428581361faa13ac55b25e1046e3b2811b328109ae7d68c3e84d30a8c8fb425da46e4a243d9928c84af00ac011802904ce2a92100c473034507d68ff8fe722a1079e541828b04ba43ba0dfc08b011a0e2a0d1c4bf143101ee042808928c9003e00e867a80070edc134400180f6000c3198001001e0fd47b081dd0bae0abc03d800f00060764000838707de0fd43d2816f0346099495981bf034e156435841a380f6003c0018f6103ba00042eb83f5034505d632181750b21062659a81890069071e2cf84ac80070004007816f07165d6c00195fd001e00041fc83ef07ea03d40b7838b049a179c000800f00060fd403d81a3b3720802001c00f038e00041fc83f502de0e2c046824d0346561400141a3ae060284994400380f6003c00083f507de06fc0e3816f0716023437984bf0872069c000800f02de0e2c12a83f90e7601eccdc81dd1aa22b1c1fa80031f7e286c0ca81a2838f0c5400741bf874e069c95941a3a4a2029e2f7924c801f029cafe80a70792029c000800f1ec205cc1c59037034617444ad8f610fba655c1c580bd049a0f24a7486f52ef25aba0d1c001001e029c7b08173071602340a594ea814f01ec0538633001e16dc02280d1014e01ec00785b70bad029e00081a3037e2b1c05381b31f39029e000800f206e029c0d181bf0c0e2b1c0b9801b048e079c116826a837f06fc0078001206e029c2fc8ac70bda05cca9f838b045a176c24e8ff91da609d4816901708da147498388e0837f003c03d8001206e029c2fc81a3158e16d42f699b902e615bc0518b492dc20954126849d098606fc20083bb12ca3e4c7cc8fbf036605541c78847108220fc43588bb10b6074407380e91e5233348ec41bf8002068c03d800f206e029c2da8173169209540518ac7036e0f541f382848347003c0df8433037e068c0bb8001001e05cc03d838b049a40dc05385b532ae28eca9f85ab158e17e439d8ff904ae10040e090bb1f2e0b341d78583038e06241d090b7073e176c3c881f508560b3a0dfc001001e05cc03d838b049a40dc053953f0b562b1c0df860709a22a0425d98850f220aa40f3c3e701a106fe007807b000240dc05385f9037e05cc2d599572a7e0e2c324824d310a1e440f382a988021de40e041e78002003c0b9838b049a01ec81b80a70bf254fc2da9957147606fc0bb85ed07aa0f9c0da84572ef21b8ca5384550a320004563807b0ade2c64174852720aa079a0dfc001001e40dc56381bf2a7e0f541f3873b050b3e4ca478a8284d74994897915d23a64884902814d041f0d6c45440a780021d24007c00100f60aa43048605001e0e247b08387041e0144053420f8b220154053ca8f0bb5003e053807b001e06cc2c882a90c12029417c81b7091e0af2053c00100f6029c1f68251298a0702053c20f2f86000400792e1014e095a107c00100f616ac15486050c12003ccdc826b028a06d4ac8838b04a2093420082850fc2062427a83a1073e083c2ed84b7097a12c420b420f841e0aa2142c00104d6003c03d81450716094412682a9028e181414285da8553003c00092e1014e63a400080a7001e4b84707807e850b0aa40c5426b8002003c97080a70382095e1f3807e801f01ec05382571e7e4b04cb5800e84af029c03d826b0f4a095a135c0a71e7e029c0d1807b33720004960943502d606f42c8802907160fb41ec825505f20a1439d868d1d7d068e00081bf03760f9c44a40a78992000403d99b9014e182430280f92ef612fc96196552a565b840df81bb07ce0fb40a287bb0346188c13541a380f606ec0a280010716093414886f516222a0a053c00100f6111402780ed034606cc3f394eb014e28243f240a7b372029a0d1c4c903461114b7084c9099e12fc7ce44cf935e01ea222c00100f6133c3d2838909b64b0c13283d507761564bf387970802163c2228a4e89b7133c03d800109b6134404f87470f4a06d4ac4881089a313440df44db97d6133a146c28d250113461f38fd0899f000403d84cf33723542267c9b30d1a5dec45184bf03760f244f4814505da0e2a264cac70001124e11a81d281034b3404044858f321a0a21cc7f9253256143f3425784ae01ea1fdc5ef24650f1e1ad91f6876f0edcca79168876f06440ce903486d703a4b9942f385e60dac1419228874f09941d381ab144a1fea1d3c59100aa24421b5cc7d235d0bce8d7819b2215079e8dc920b229a36d4c9e40a3adc25e5c96a964e80875dec03f400792a628dc3e94001800201ec00381dd0086079c5ff83c901450af622b97e709b607042c8865b09d211cc45541e780f6079c79f8f9d01ee1744141996515060a2e805819522d1079e96082bd001d010e00381dd000201ec0218bff01460fa414197e731d2079c2da85b9149d079e5ff8b0b03ba0fa4bf386090c2a14bc2ed40a383ba0ffc06883d500fe03dcbbd82eb2be618242da89f680ff0f1c2434043800e0774000804307d21b2c1794043800e0774000807b07fe0f640078f3f1f3a09acaf9860905d616d45a4807f149d003e96081350f8a543c0a195f303ce1642003c00100f6001c0ea81d907e20fdc021800f1ec21fdc2ea93ed0eb201a40d383a6801f01ec003964300020fdc1f899b9001e) (q (ReplayFast.packedGroup 6 0x13c435f86d309224a644ee85d32506488493f927322ba143c35580eb13d600f446288cb27361adc116806f029a0544897923707065fe235bc5bd0b76013c5a4861720de03bc63896708d6b231c10846b180ce072a27ac093008e038401b84f51e09048e2418123011d1ab684c835720f91a9ebd987f48d3b16dc33d4697821618122e0c2450b811a46348830888370a1c20d4691839e1a0215ec2bd12911a1e3d285af0fa91a1602893f28d07607c00046819c82180ecdc80d28b4f0c5c00045118216180a210d46b084214447b0867288431a047b08b8d0d022c3c5c586810a221f6c5878f610df619941e494eb259a1d4434b92d30c6e096ccdc867b0b4e3bac8de92c7170e2dfc5be8b8108422dea340c6810a220bfc5878f61079e1a0c2a983c929d65f54966876f16ea2b4c5fd8929294a246c492831b27751a0e10a87030f3a00643419887124a24ac94e8815113a1d32341cb0f178d1a06a0f86368a232554288467398022e2400c8bc48cc366e45ec45a78b4e4a2a31bcb610c4f0b9c5aa99b9160d0b9e173862716a10b9e2b7888b16c20f74a5b8b0f26e20b9c5ae4627b3722d82009c35502a24efc155889f107e21b40098a1686eb0544ba083748b8355244a042578702095a2dfcf9f241d0e4e13389d085a3037c26b872e819b042c2db867b019a17042df82d12dc64b0a168c3a121120f5431387e507760ffa0c0cb61157a2e82066c10b0b8216fc527810b0b8216fc2db95e107420e4c0c083cd030e100c3f280cd211106063f182d1030118ce11d91e28ba3042c2e085bf0bf2291c39e87c9080a0eec08585f90b6e16fc2e08a470e7a1f2420283af08060f34bcf83a10301166669a8ea500323672227c6eb089d05965218dd70069042e0858165161e1744cdc8609283e36240ff83dd030e18ccbb98e0d1ee5144674a94ea82cb16642888165112516661e1810a8a23070408542f78b32154a0e0d7d5000105967b0810a828700645c54133a8d62f12021c04303cd042e0858b0f0c12042c1eb941f28d617b4af083dd33725b5c00f814301e65dccc7b8029026605220a1c5ed003e061c0e0813382ca0ffc09983af0a220bdc1a685e5028514465c68b9d16ba0f3c2884633814a5dca288cc0d171a2e74c4f8bc8869b2df45898b9285ef2d3c3fe8019168d0b9e5af8b5b16a22d641a88b4682872f845f18b83161a2f9a099cbd917022efc00c8b948217042c0a18ea882171824085813284af0bc4772418197ba2f345c8989f174104ce0a18be90c12050c0c085db04ae12dc000852109fa19847518e011d4e1b6c37e95b912de24c4390865d0cd604ca12bcbe90a6a14bc17380008303050c2f682ef17d1050e0c08c11030218242ed84b70a4214d429784bd2112095c299852109fa17b44de89c1179a2ef41a68c0b181e25bc36d86fd12621c84392865d1b5a19d433586730f562ff4a5d987b0c6e050c9cb8ca3151e2a8c126904684af52c431987e516161f4c2888ac109c229c432e813708060f341ea8b9116c230144f795b28303060412c85ed00020bbca6082f68123024412b438f81220e3a08dc09102350a1604882848cb702443c6441b8122106a1b0c09106c119460488c5484070244101464b81223dd2324c091201109e604882788c8b02445754641812239b223ec09108f9188e04899408c430244519461581221a9a139c09104e5184604888d68b8f02442e345f78122200a2f3c09130a1173e04897bc8593024416445af81225e522d6c0912ed1167e048969c856b024415a459d8122553a19ec09106790cbe048832e867f024419f455f81225caa2acc09125f9152604895a68a870244ab7450d812256aa262c0910989122e04895a8890b0244aaf41138122044a227c09125f10f8e04886d4855b02443b641818c12176c25b82590a66148427e85ed00020bbc04d94c1055a259437e86db089e157c4b7896726c624c447f85430e420f8c32e866b030261ecc4e8db0889f39546dd8d59076a05f417f86d885cf1e94173443386fa0dfc545434d8ab2302a12cc3d528ea00020c0c7ab0db624c46c18de5076a05f40c0848b0dfa34741e685cf0b3a248c2a482590dee0f1416f94cf094a164c2c795d5013a3c74219844f06990f8e36d8daf07c6167c1568485313a14346b7459f9c4262746dd43e38db639547278de5090a1432099d4bb1d2d022e09981350062022c2174189ac520622181c7950cca0f8c18143518ee256e44b6891d0fae1bec332835113e116563ca85948b33346c3b48d7e8b2b1becca3455fab9a56e41da87368ab356e43bd87711791153e3ac8b4a83a3053c0e8416b82d62b1a27bcb3b09ed122628884888a47148c39d43858bda0e12298c18d18f114ae0a78920841f08c41074527831e54d228cc0b11f09127e045849e88ab054422a44458b761112289c0e710cd12be2fc88a684431c4c110440f895e103a27fc03d1e0513d602384fe89b7057440b44d187aa41ca0b0c23d02c1133e0738f4e89931e2c79844ad82b6391a24fc08d16a5123e2308b3e88ab08cc77d44458fce282221cc0ff08fe29e2048c6c30eba1ffc0484433828e0bba215c0751661105e23f85f92af901162db8044878f0f1400043b7849e0d1a1d3c337000104ae2af812a874317b4177439f804a01d4097438f81f212fc401416b82d6) (ReplayFast.packedGroup 6 0xe340d690a32066025c26c864d2a3d076e2c48583067d064e06d8bed15d9016650680c4802b1204537400ba442002c8a185ed002a487c2fd85f91e3a469490e910101d205540ed80591f3606cc85181930b0e485c22f82d1271501660ed8015243e17ec8d2800b22863c7488081550bf2487407485ed0396216c43088c311be01642da8587242e1354b9c97372d921b9490941db8ade016600a921f0bf617e490e800b22863c748808193214606cc7cd85ed234a03a40aa81cb10c2237c02c809d01da076c2699089283e593a02cc00b2286005490f85fb0bf2487478e91010326428c0d98f9b0bda4694074917302aa072c42e939b02ce412c4c8963908f6127402c842e83b75b84b83849d2daa484a0c9d1a50016450c0b380992dc645ca04cc155031a3d2200ac00b228601442cd810b0bfa02642b78573242e58bc0059143034e45cc90e846b02c6166c880803902b2041c0c9904b01ea06b400490a320661364a8f882f10722074116801508e2329409441938072002c8a181a722e648740b18f7f0326076c0d6800921461364a8f96eb105e484c40e822d08e10266005914300a2166c08581a722e6002c8a180510b36042c2fe921d0bda06b4851903309b2025c0628833116a17aa00ad1010a2e00e40ac9209032a482c1448b171039002e2f68137002a4694910800b243a17e404c810b009e008c342965d2096007c0ce83712415026600a9221001648742fc921f0aea042c34289968017002c04c801524420e7c085400b8742428c04c8015234a3eacb67816d22e61364a94856f0af6485cb4485c708ea002c01896ba8743026400a91a501d248842f6804f07425b84076810b2a1e130cb67816d303e484c8b9849b003e3cd43db822d0af31ec490b449b802a48841d080992dc2130c909803d009e042ca87809b1f565a24089810302da03b48d2814f0ade16d42c2813b2d9a485c422822d06690e860278099002a4884825849b07421fba24dc04f013200548d280e909fa053c2f681cb10ba4e6c24d96fb016a484c24e9701242e18243db8563ad9e45ca24dc015244202548b983a1ad9e042a04cc015234a03a4910814f0bda3ea47d29101020a02648258f0b03965a0442d885d107e4e6c41b94a92cda26542a5879f05f61e0c41188e70146428c027810b0b3659c42b140a3812602ca04cd101020a00548d280e90bda3ea47d280a3243e0264b909633031a216c79d87b72d1e5a0441585790afa485c17d878308ea208c47385631e6a08b41b4920902e62d243344099802a488408291a501d217b48b986c70ade15ec90b80992dc203b40db84c3241e484c295920902e61ec411683a11e69026600a86c70afa15e408291a501d2053c2f68fa91f4a428c26c86cb03965a044cc885b10ba0264485957b106e265417d878311ca241c24d85e88d970054363856f234a17b40cd920b0776007a363c015234a03a40a785ed2e222522174cb210d965b22051c01509fa166c30440158bda1b1c90e801522e6042491085fb243e15d42359641053a2104422939b1062028c8808ca505d2412cb8484c3013a5c0477742e99efe064cb3240a3a44217ec90f8575002a45cc084829d108a20c42f686c7243a05a41cf80a320963dfc17480ef0cd31ee485142e988d6054c0248575053a20fc314822d108a237c48c82e90946484c2389249242e488c26a8669091d0ba611696c90a3a485c33a8a372445028e91085fb243e17b400a9173021215d4363921d08d63eac0b4813501361524ac98029053a211446488df108222ec423886b12321eb4b819709093a484ca418b6f2dbe428c90b80a305d2488ca038a0b0676476a209c02d08263b0a365d0a3093a5b8200ac01524411b0e2ce9854802b5e9c880801524261b1c90e85fb243e15d423581a9214640cc4a18949242e2114b8088df093a2dba00ac4192f4e005465285fb244100560d486c7243a5e9c880814d0d961b0c232803d009217b48198515300a237446d8839002a169c49e46cb8352136485146c3893a128c36146c78bfa4882361d93b20951b06b7090a28d6f351c42d46af81363eac2b78de9228606d42c18589241e2bfc15646ab81d2036c90e801b214519b623492228c173eac07c84bb0bed0246b2e8aa703461bac04845d1afaa175a2ded7d50bb114ce087809f28ea062a28bd1010a2e14cc8b94581a0661ee228bd10101ea027cc9d81a9093a002485192212ef65c2490e92132066119400081a70a2e450c65289430bf6485c1c0964a8a2f1364232816f0002069c18b9143029a250c49e92171076143c46f88bd2e66488c33685168a6706541fa920a8a1f095451b44cda08217c4835441f8dfe1994357994a882b1c4499983e3126666821c8c5b70f4a0e449c8875713921f4c20a873b0a7214ec3f24415882a16dc1c887d304a21e949c8875713920e240858a8b0a1d10562db858087233d8406785db0b6e107c34986950cfe28a43028a870829033e29983910d2a1a4c26685b715ea1a1406744cdaf3e13344e783a121121244385864b25a9160634281de899b13342c081df099a5e7c2f68af30d0a0bbc34290888b0314cc30444cd87221a2426685b70f7e17ec9a483a12ec230444e185d08aaf2934304450f8fa60fe430543838b0616042aa85570ec616ec3d285bd11d201142db856f09a6))) (q (ReplayFast.packedGroup 6 0x28424e806300960d9c116800b052606c48a1920f21aa05440848ef1108e2104452939b06e60c5c00080b51efe1d2c2748b0f1601004e8258095006e028424e804b045a002485180d906f24694149914302a204240098ef7103a21144138ef1016a483c0cb813480270a4c8a1815101b20224042808d00264874236922314de47d41ab84d9254d004e0099213096e4882009c0130cd90de685180092096028424e817700c6012c1168085011a002c0ad93e90a4e58e43d384d30a06487427286e9100e11649a38b00814305dc031804b045a0214046800b1f560de400490a3014246940ad80db09ea14fc29184d320961fbcb748037032620bc41685f1103a488490f8611083913d68d280db02b605dc1168089010a023490e850909ea02f428b802909a6547c417881d007204bc88044f5a34a412c3f784f48a2f48748d2815b012e002c05e802d08a615bc28b91430b0e487c34696ab2756084228bc0db02b60424a54877f108a288caae8c81241502861bc90a3001205dc031804b045a0214046800b1f560a4c8a181510212145c82580bd005a0284291921d206615f4229856f02762114b9984fe8afb4874819804b0526450c0a890a306ce134c953835721aa47d41f58cdb2385148e6be8a1909ce17da28bc04b0526450c0a880850016018c116808d006e036428b921d0a7e134cb8096e9242620bc009866d1039145e06c80b1006e012c149914302a2018c1168509101a20ac26c8f168a13119427fd70124250de6031804b06ce08b4044800b2dc21d04825921d006e3dfc27f91a5052606c48a1920f21aa01240a881091de2211c42288a52e66207c1bc921308d61eb4c77921e89ff018c0058741243a012c1168089010a01dc2f996e102ee4fa40ad800b0e82412c7bf8037243a58e40e5899d0946217c7828bad242614249118eff0d162fba20ed76d2202484c083841c884b0a4c8a18151164d018e910806300161752211d6cf2201068e25d92128273013401e845d1e09018e0319220826b0fac9054063a42e0134025822d0272412c01b81a3234a0a4c8a1815100c648747bf845f103e20342128845105645ccb52810921463bc40d8920e80c7012c0d191a50526450c0a88139209600dc24e921706ce08b4044808d001612dc909845d081210948b9810909fe036485181b1241e15ec77880631082134c45d8e3d0846145c90f8ca51ef604d418b8ce88a2f022404689f50b9a38b434a87a50f9913fe22e804d045a002c40f88452d3204ec90f856f13e910960258293228605441b3822d035206ac85190d501b21c1426f957a834704e48258037093a485c026804b045a02240ad80e10346487425b921308ba1e9c8b9954122023c2c7af41a381c200dc90b804d08be427c2f998048273127490b804b097e130c90e9213034646940ad80e909aa04e20d1d2170812012c149914302a2427c09c903303523ccc8b94139809a119401e822d101a230c4dc8089011a002cb9c980509fe3512025c089010a02349048a3b049a09548fa91db2446079409c91a50afa148c0d1921d0c16485c025849d2442130c9098fb10812109445f88b910e6230c10c96a10536134cb278b1a8097487412a8523049a476c042808d011228ec8fa822d010a54ec8b9851701d200ec025880d10565a94360460ba41204e48d281a3243a03a412a857d0a4609348ed803b010a02340448a3b23ea012c116860b103221a430d97012446476c0fe92128c37482412682550afa4884911861b0986518230dd20904aa15f4291824d23b600ec042808d011228ec8fa804b027246940d1921d01d208b4305881910d25a1c18b800126a5182e0a7815d02aa450c90f96db2201068e2be808d0016182c0d192208c1748242be808d0016182c55392208c171c2c57845eb801618bc55b870b0c15148e911800b08da11a4231921d2426485c3178ab7081a148a2bed209027215f42f4d04b234a3c2c3f7819d2d62482a2bed20904aa488c2be846d08d2118c90e9213242e5db4910457d845a4824042808d011228ec8fa804b049a476c01d8139234a412c0709353234a145e0a7815522860e8678e9100845f15d409f41398526450c12691db010a02340448a3b23ea0fd4971837d24160d6c0008b6306424404970917309a2186a009c089011a03f453791f50526450c09c8109020a45cc88081a9035604b4851920f062e004a09cc2932286022404680fd14de47d41ab824f23b6079401b8151045a012409c8847108221cc452822f0e120dcc14d9101062e0c6c0968131241645cc01483eb012a483c40582ab0812428c17c92168527002c02881631e3a4404149921d01fa069c8b981ad035e041c00490a30256023c11683a1244211c65f585cc874344048b981070256483c910921f074245cc04b9101020e002c7d58091209603642388ca5093712dc2ea447182b204a4b34883508de20ac91196a914de47d21d0c00b1f562c5404892208257440422d847f08f211cc90f9213194a485c0ac840909be15cc21e88c5106e04a42d3812a85a3093c91142939e3a440416883f52412055c1f5920f034e45cc01c816300a207640d68009214640cc26c951f105e22845d692230526092412791f5115e476a149c08f249228dc2418293242e15cc90f42d1835e3c7488081a722e6482c0ca8107241e) (q (ReplayFast.packedGroup 6 0x450c0da8400808f0a4c02591a5013245cc05192212d9e44040aa804701b6004c0058fab020a08040b982c10b9a1adc3e387c90f82072c91185f3243a429c90b976d242611a46ae823b046a476c8fa81eb00ba088c18b832f07be1abc1b242c188b611d44a1921685270a4c2b7804b234a02648b980a32d9e440402380db058242bc8a142c181460a4c022856f013245cc02591a52d9e440402380db0016059c2c398ef242e484c26f845d0e5e21846f04293814648840058fb28403482c023804b234a036c6ea920883073bb44a440a38096469490f815d008e002c2f88aed10be23dc051846b0305028e02591a5008e487c0ae85f115da21749cd809922e6488406d921d2ef6028c8254183842202fe2b780d2808f02648b9804b234a002c9108047228602fc90f85f1004215bc0c1921d2ef63c7478541838be20574235821111ee19e205fc09922e6011c8a181b50096469491080bf00163c74785977b243a17cc26c80212c1a2e9470540478002026c02591a5244202648b980db017e002c7d58137008e48242f4809f2ef648740c1921f2d9e44040cd920b06e22c842f985e7242e16140104183813245cc02591a52442011c90485e92ef648740a780db001617d4063c46b004215bc35a4047809646940a78001062e488404c917301b6011c0058141018e5b3c90f813f243a5dec825819d24160d048ed8b171c925574b3f846124265db490b413f829e17d423580210ade04fc7a28210818f02648b9814106ce012c8d2814f2442440478580392cda5dec422921d1062060c063826a8307011c19a808513fa13fc90b40c7813245cc02591a524423c2cbbd921d0002004c18a829b018d05061b381370002012c8d292210026002c7d5835721aa47d40a08f0b062a0b0416384c50b79050602591a500163eacb67921f0be2008434383091ef61a0204cc0bf009605dc0dd8f1d0131044e42e8de08133440402591a502aa05dc7cd89690096469488081771f36036c6f0804b220221749cd84d3234a002c04c84df243a485c9108201022504ae1448113abee412a080c0010c6d018e0008c0a80970a4c8a1801300163eac025921f02e2018c8b981090202428c02780ef003606c43d8808f243a483c90b847b0af6484cb6f88cb10923bc44a48141241244041ad9593202a47d4017855f022658c43d585c28203012c90f82932286002c080856f0af6485c23a8ada820302fc031804b243e04ac23f847b08ea0402095c0130656018c14980bf0386450c8b9810900aa485c26f812b108a10941f79208825720c446496e92d4a27ac825921d0bd6484a031c04b243e108c0d490a300c64874819804b243e0a4c8a180131642485c02a84750655018e0d5920f0352428c025921f02e20a4c8a1801301fa11fc784808f23ea0b3415588ce80970a4c8a185750016012c8b98109053a21044268071243a018c1f7920f03860fd49059221071a060cb2f904a80c7482400582932286012c8b98071243a03f42ba81d502120a7442288c90b36004c031920b07fa48840d890a3025611e42399213242e07a626f89ea8257002c7d5808f01221a144cb8197209501c62ba85ef15c5018e14991430aea012c0ea917302120a7442488fd02a6004c00581d907d601c49078a770bde23c490e84812445012e14991430352428c025806500da018c0b4816f22024824135894304822c5c90b9223011307acb5e404b8526450c2ba804b241205bc031d7a700c501c62cd80d304221a1422d808e80c706ac90781a921460a4c8a185750b36004c0059101020a01c490e80fd0256023c784868523ea0b3415589d4809706ac90782932286054c005835510fa04fc7bd8847114a0dcc18b8001025a407a009c22d00960d9c031921f02be0224009920f06d60a4c8a1857503d21594168436b802664dc0254013811244040258063243e057c0099173001606ac0da81b7234a450c91090a30aea17c406d807115be487441f977b10b63c2c0e54089802645cc0449540838b156c1b94063802645cc21180890016018c009917303560a4c8a1804b045a0234082836b0f5a1732031c089011a002c03185cc83470004050c3170579018e009917300964694b67910100c6450c082822d0f5a0dac0db90a301b60284022920b063a066c62540a1a34a004c8b980632286012c91096cf2202056c044808d0016034c2f9921d2ef6412c78586b72601018e009917300c6045402d40138142012c0058013038a4694149914302a204241bc80d30ade04ec42488fd083a487c5718211243a119c0d1441d838a469414991430212012c0a8800b06f2034c2b7813b108220dc00980631f5612d21bcc1c5234a0a4c8a181090096054400980a100c63eac1bc856f0276210441b841d243e12d62c284b507d6482c44d85c7220112d60258367045a3eac1fe82890b8e07a21bcc01301420de490f841d8bde488425f921c86f3002c4fa436ba28605441b3920f21aa0b2eb778ef0838b004c05081c5097e48820e2d21d038a428c025815b00163d2491085d10001071602581c50026028403183671f560dac165964f09de1924202436b896a4882165c04b06ce3eac2a182cb080504d604e84b30e96173c17c4085897e130c90e836b2425004e050849d02ee012c8258013234a1fbc0ad977d0c75004e009904b012a) (ReplayFast.packedGroup 6 0x76ca3899010e5a10dc2b78201a82e174c897927324fe457422e840915b9076e3b1875729ce4ccc388984f131e124437784fb07c60b0c20a41c58eae0e0c27941a5a9ce120c99982490f561c44c4a85b913362a5a0ccc6650b2a5fc4393418f87821fa20a0c09b14fe0ab209fc6f704c60f8a095c45128c5044e1da83c12b7502fe37b83e304ce15c2055c2ff079e096c37f99610cca652c10a81772b6624ac09b88150562070a054c73f015502962618824814711ccabb4099821a076c0a440858132028c8568085210e066c1cf9076810b021485480532132014483e83f907de002c85a82cd1f3e233a051c099010a42a41fa80a3210d026604290a9013242b41fa80a5210d026603a807700e6026401180bd0dee021485480552182014c84c805120fa009401383af015204c44c3907706420c64846935d144226ec1d9898d0b562624a31835b135242d431f94a507a618da054c0852152014c84c805120fa0c5c4c4835b216a0fb41f7800b210e039c1cf9077020a312a051c0532132026404290a900a241f401296b320ee053403a807900ee01cc141800b041e063485a9081073a27da04cc099210e404404290a900a64264028907d00ea0094051813120ee06644c380a5215a0c84846935d259a26ec1d9898d2bfe26241f6835b2169029604290a900a64264028907d07ce0fcc85a85130015028e80880990a32421c04290a900a241f418b80a3066e41dc08281991895028e04290a907020c5c028907d0132421c0a790110a32014c84c90ad033a26244da835b06ba42d41f6800b04620a3c0fb82090676268c83b87732a8e220204cd011010a42a4012809920ee50d419d833707f20a3a04cc0852152014c1fa83f907de42b400582cd033e3e7c4c04085810a026402980510d5a4264119907d02a20712042c075004a0c5c042908d01460a24856831d0659028e18b8027010a423404c805300a21ab484c823320fa054402a90c10012404401b80a320ee202418e8845215a09f400580e3126a074c22e90cb2da642f2042c3170109028e18b842a8133015486080510af641f2042c075004a0d0a02ec23306ae3ce2023d59d2a3d004e424883f11fa216c35882108017002c7d5804b234a011c851805d228601240a780a3243e004c825803701c2021490e809922e6029491085f10aea02a43a0874b05f212f425884b70e1a484c1f184670586136c10885e911f209ac40f40a98146487c02e91430aea012c8d285f10026412c070800b242e1644230802109b5026602390a3010a487402591a50026412c07080a92736028c90f805d2286053c0058109031e18ec24e8741242e3bb4b4c40858146487c02e9143001602140389172810b028c90f846b009646942fa80132096038402e9143001615d426d85e9027e050490440138146487c02591a5010a48742fa8012810b011c04c90a28027002c05f804721465b84009884911fa2114051921f0096469402e9143029e01240059221010a17c403682108027011c85180ed0146487c02e914300964694009811302560a744a48bc3241e43541ad8103220245cc8fa96b325d225d4b68412b8146487c02591a500ba450c0a7822e8227028c90f805d2286011c851804b234a06dc46691728153011c85180a9013a2174051921f0096469402e9143029e4884b2e921d01d25cc2054c84110ba028c90f804b234a01748a1814f20960384054920902261fbc0a0822e8227012c8d2805d17ee450a054c04b234a412c070885d00ba450c0a785e90391028e02591a5014655a402591a500ba450c02390a30026006c0b681732202482408280a9241e435401f8847108220fc452883710b61c241538da523b6482c144904a8153440402390a30096469400581b722e63e6c91080a90e82127425f904b01c218ec9cd8112815301748a1804b234a485c2bd89491bd2210418e831f2736482c09591da814701748a180472146004c0058fab034a487400d816d02e6440490480a3007e59b4907835723ea0b1405489490af6485a054c0f30e821d2c27486e90151028e8809209008e428c02591a5107e216c10080e10145080602e9143020a011c851804b234a14acb90920f036e45ca0d2c04b234a01748a1814f008e428c00980e90402440408281a5036e483c295920902e60a4c4a48845107e237c42d81cb1e1603b41748578852701748a182012202041402591a501d2011c85181a5036e483c295920902e6053c005856f0af6008490b81cb08ea1ada0d2c05d22860804880803900964694074814f0092002c8b98f9b2e421edc79d885f242e15bc23a825324122eb40d29223239a47d2100c56302da012c8d2805d2286053c0058201209610d4b1c856f094623b4909420180ba450c02390a30096469400980ed16921ec423d9217242615ecb6f84f91785017602e83a08147412c04cc09d2cba488202ec04b234a002c090805d01d2038490e904b0bd6026490f8ca50be21a0204cc04b234a004c0b386aa80bb017402390a3036645cc02591a5031a378202ec04b234a05540908047214606cc8b9800b10ba217c41b88f72b06017490f8ca50be23dec9108ecf242e5c0424e84c32c72412a02ec047214606cc8b9804b234a20dcac181b90026002c0b3801b243a17cc0e7830901a601142004047809602648b98293008e))))) (q (q (q (ReplayFast.packedGroup 6 0x51ac31b86dd077a300c20f8b8e877b1eb4a28841112ce2f8433988ff306214a46b7413397961044099439f88423d8460783c907064b341cf43a18a7a4a0a1cfcbfd2b862f321cec49d0e3a14f40bb928287072ef41c18bb902ee1b74a0f946b0c6e2ed420f8b7c872716dc1c8c1dd06590e0eaf08bbc82ef14045de817707ae2e4a0bbc501177a507c31b8b7d28d62ed41c1849d0a1620045b48b0d02ee2ee21c1c501177614042108bbc800b03a426a800486f3042450f437386e62f445ee83438cf60d0a1b9cbdd1b122ebc2f08bce868707741a18604831326840c443718cba197c60294e720fd0dae7b0889286cb070c0de80ef01a90d7e0008be286570d746148c2b0bca0cac61a435db37230d2195cd89184d02161ae832b01090d76388867686b73da424097d283c3000483f41778d3a52ba0a1c177078a050a0bbc17706b638d46bd999503c2494a1add5fd03c338dc0f085d71c6e0d0e0ee99b90cf6042a0f0c6a703c10b9ea3e800083c3507c7b08e331c62312437f8d1728d61e64717821532962494495929d102a22741ee83c306be35ea0bbcdaf028700045e040af86b616dc2cd80af0286078499c8c0f181630443ba8be92b722c944b68967180a247447f8035177a60c45c8817705aa0f543c48b7683c314140574143828602bc1ea935e828702bcbea85b70bf60d0a057c0af28d6050a057c0af268e050e2db8892815f02bc2db99b9181d02be1ad80af02862e6a057c5b703c20d74339835b03c20d7400c87750b36183c3ca8665015e1ed44ac8b8f084257645f489d316ed02be33286fb0f2a0d6c0f0835d00321dd42cd87b512be24c41b286dd0b2e616c39084fd171e10841b582e704b602bc5f4436b8b6a16dc2108bfd177a132438c974886cb2ea42108baa86bb3a54a758b9e83c3166c0f08b251add07862db81e10ce50d6e2db859b17922f349a38bc708422f2ca358b2517890d0e1ea83bd2072100201ac451006905060b3826a8047008c0a040bf804602fa091c02302450d060118556866b008c487432f80461442196c0230d2d0cae011839282cb008c0b2431f804610ca085c0230215033601180cc8313008c0c44319804610e218ac02315d10ba601184e085cb008c36642d18046185a163c02306550b1601183e48587008c3c04179804605e2160c0230a6d0ac60118f90855b008c76342a7804619120efc02303bd0a5601189b68527008c3c7427d80463c02135c0231439099e011971c84c7008c4d3424980462aba117c0231551083e01186a48403008c54741db804629fa0d2c02314f1062e0118a70811f008c9244085804629b2040c02314cd01e60118a5880ef008c172407580462952039c023149d017e0118a4c80ab008c5254051804624ea027c023148d012e0118494804f008c04740258fca008e01181c100bd008e011805f05de0094027805500a213cc011802700962b5c2f18a98809729a4027805500a213cc01181a50096578456a404b809e015402884f3004629a40d285e32bc22a52013c04f00aa01442798904804b013c02a805109e6012c03a4023810201440258055004a008c013804f00e6184c342801d00eb2c645484073810a062c02f807500e601dc03c81db13ee079a0edc0252d121a120c5d5c50002017a042c05f00ea01cc000807700f202140d5947513ed0216028804f00aa13ccb0e83dd16322a7a029d6072ac50146029805103ba5f9a029c053004a008c0c580512c39014e025807300f21514028805f00aa013c000977f28dd010e02180d080a30144012802307aa062a028c1db00960154011804f00f2021471e977107de12441f883eb09f60144b2e8ba280a3014c0278051057d02160ed805f00aa01442f6808483b7017c000805f078a3f4402f83c500465974001412b8bda0e4417740858bfe1644177408183ba04aa025c05f02560004012802300960fac1dc8a14809704ac5878053009e02041fc83ef059a012c7cf89ec81030204587805f0256014c027805104020f341f883d5010a012c53583b503b654248a68fe923f1080617883fc825704ac03a807300ee01e4bf383d513ed04ae028804f03750206040825900bd0206040820113ce298c1078a3f079e2d0c6c4812b1531083e1ee8b4281032404011802700ee53acafe83c905e259e4721965d0101080613082e30e1a4fe20edc05300a245340e2d1f906ae48a202ec15100b904ae09589e700aa014c5349767163e2b5c51f843b089906960d28acd05522a120d2c5a10bc62c94546412b80a6013cc94405f80be26ec21089c280bf270c02f8b0f1359017e029805f07b6260202fc05f136a29a44d4866500ee1c7403c869f00a6262410a920680bf1c7453489a900e6014c03c805f133e4b644c48637042a04ac4c6961f0e2a264c2a28507240504ae53489a925b218dc4c4821500a60f3c1ee91fe80bf580c4c6869d0f4201d4039807700f24b64a5589890c6e20044c24035834a0714ae8816729ce5e743d58711312a539c241933304920714ae88167011e19fc3e1812b2f9e149400d92a32b5e1b3c24b84990a1a122c0a080350622017a0e2d4e709064ccc12487ab0e2262540ed979d011e01140e280ff003603e460a977f0529076e2c1875729ce120c388856f0c7a05b40ed84f1297a335c35f820083b74f243ab94e70c7a) (q (ReplayFast.packedGroup 6 0x85e22f8179002e46e41ce886510b6127446181fdae725bd49218407306507960e980170c1216247ea85c683a7005c0e941c78bf2494a0adc167002e46e47ea815b02aa48a404c911480b3039c07080db00b2482c82c90ad0a4207920bcc179002e071c0e9c1fd24a5071e00b817909a6493430484d5065105e60bc80d302f2005c8dc85f30be24934928847f030b059c2e2417989a6005c8dc814502f217cc2f8924d24a6494423f841f0b9a42b437690cc82f3051400b91b91e3a44540aa803909a61a040e7830902f2161c20f9247215a13540d9924d03ce0164079801b219a072c116824910c2074c92a41798f4a134cc78925302f2109c985869928d905e6923858f09aa1554b3e924c80b33f5407380e101b6482c82c90ad2dc2593c25984c10569005e00b925100b2493423585ef02f206b485684d9034e00048c0925311b21274bea85da82f3077400b925100b249342f7834280b3016400b925101fa10540d3918124a606b40a39593222a04840ac81070d020614094883902f2085c82c4185800253bc2eb4179835a031485640c38122401a02cc1a72302005c92881ad035e42b4b17911524a60164061924d01fa04840bc9007000212fc04d8fd682f34454083925102b2025c0948835109608e2090d8f1081e11e425b8b030a7e5c0435440c5812e20bc42796e90bc20612061c5ef01a5016692985fd0bda460488a810724a20564856924d08d6037c26c951f11b220bc419849d1072238c28d8059000204a41c198f12e0213ca02cc3172942007c0934017802e011e2fd9252802f01640a3817908fe2a1c0d3918100b216242c3856f02c606b40d790ad247e107c00b95932229005e856809701fa11fc9238121008e002c15280dd0186005c41784631072495418a8123049e48a4000969723c5011e923825104c63bcc78c80550cb248a492a91f927ba0d4c6484017807242b404b822d009a0314023882f002e20740ab922904aa09441239255038e21d48fc4179834e460402c8587248e15bc926845f035a051c85680df2d4a31cc023882d2486101c9cd92532b260ef488a90591ac260ca02cc1630292069c8c0817920b202540869115200e040c0d690ad01b2016220fc4d309be0ca647d924680b30d0c1b985e30bbe01620bcc1030052069c8c081ad215a025c0bc823910a220c4929965d06860dcc92685e3199105e60d7923f035a42b407a810d022e0004010829f069205e41268329094a08bc61c4239830a0d0c2ef837282bf48a4119823d048208e417191f9241649548f1815f24850ca614d82ab2f2247e2171d2290472108c8f142dda4a6042c1a14287847248a213bcf1d03cd086625b98d7259a17720fec5f90215038e07e85472dc2416427492470af60124084813b108a07f491484d309d2491c2bd81090276211446489eb2486211c443871d2dc2038c398925508c610f4203841e81c7416400580e3047a0b720fec31500a24954005823f205507960768fd504fe09dc14391e30b3e593c2a0829b05c60ae492a83291dfa47e4921924703ca07f4a9c8218856f03a406d9253249a597c85641618be6494cbbd924c824b0484914815b27ba04940b0923f007e20fc42d8bf72602039c82c827f2415058614d815b02c247e41ab823310de217c5fb80db036e42b20b0c29b056e05820f5c1eb2a924c2414d816182c2002a212d1b92452056c01c881d10be059c5fb914c884748a47ea8233047a09048fc920b24aa11f40189550883f11e421742a1848e47e4046805100160fbc1be8001247e0a8431b90830dad107688a93dd068a00046f4405d845a0154126824f0486002c914925523f211a41ab805d0ea6038c92684bf20b1106626b8411835242b21f9c30f068d0ac62308467248e1034921415f8562057c1fc92288563098c92880fb049605a4086810f1212062c8a691812bae491c92682b90aee31cc856415f84c649440af836708ce040c014803103d610641259115056263c4105827f0c3a0fcc9268411093a1cc420ac5fd24a5104621488c1107a000409443f3a0b244543168fd509460fcc8c084a70b390fce414953c87cf0df4496834682f305cc0bc85ca87cb1c74ab64055849601521f1c47f0bfe2b6a1efd5570c490f4e2fe810a87831e8c3d585c8877b130c1de439fad3213e41cf43bd8bf617521d0c5c50f4a17321cfc577088107c6206864709725af432781f109c60f8a1cec0e91e0d099e23f954a83db091402a403388f6098cb69824f006607b41338ffb2d59011e26f80468687180c5fa4291b3062c020bbc3bb07a60b7c9a18a49094901de03b82610dee3fec14880bb040a009a099d9b9068502c632e866b317501d60bb8383073e04cc03a8c110dfa1b746078be90ee250544b788d112621544254872501622ff416b8893077657fa03ac133179a0e7c6088177070651444b78b01179a23445008bfd00ea42220ffc0af065901d63c387a50b6e4e443e7868f00ea0cb2099c39f093a176c0bb849d0e3a0e84099839f073a30343d08bcb0fbe0e0c0bb869d0dfa1b7424e871d250607fc2ac98fd0832637cbb1878711a61f2c4a395ee873b04cc1c186fd02ee1b741ce83bd28a225bc468893113561c8420c865d07822f942f2866087831f7c3d0869d0fa616bcc7e43bd826657845e4413382ee0e0c1cf8133283e) (ReplayFast.packedGroup 6 0x47e40f18224802b00148a681531062004402b924d01fa05a40248ac923f2005492a846f047e53ecb3f8ef723c6490c103905880af004402b806f2302035c07790ad011e0262052d1cd23f102669288005229a04246e384d92db20a72047c01100ae021c7ea809880af015c032c04f0022494c2fd8fb280af00148a6806f23020424024925102a611ac02b806520b218a441f808a80cb015c008925324a200148a6815300de460408480a52486019485689fd108a022e6e3829c80cb4944037804f002200140d8950d1b8e0dcc2f7801e80af494c928801102d208b4032808b20b20294921808f093a015c92a8a370c62491a047c8250021022e116801102d2039c24e84a32486022c171808f067618cc92a40e780ca49442358005229a01bc8c0810901ce045c28e8dc71272237208bc5ef24a1039e92885ef00ca49442358005229a01bc8c08109002205a46e38379053a19d4422959324aa237c0af850f2d92491a037d7a70021013e00897a700de490c073925108ce00148a681530ade00448c08109053a212447e804f03ba0842027c56f01ce4944002914d2302042414e88450b2201bc921846702a600440b480491faa17b42f79253249a11cc1638091045a416449a8ef7241642b4027874a81cf039c2da92530ba2543a073cfd501320042037c0111faa01bc23d8099a4a600c60b485fb006101be0088005229a49442c8840d00de494cb3e97a7249a01c48c0406f800a1644206801100de416405286250c0101be2f680050fce1644928856f002205a48a68fd52f4e5c048c0849d02120a7442288df24a617f4926833d08d6039428a87ab1671015e11f823b241609fc8f1404d978621049cd863b093a175201dca530bad00468dc8fd5002217b42f985f1249a494423f861080630e842e34011806200447ea83430d02073c18480210f4a171a018c01102da00148a691b91faa016401d856f025e5b3c2e38031020646042c294a91e76491c4229253000623242fc9667249a490c26a9738807700448dc805902da00148a691b91faa04bcb6785c7006200a408191810076491c3db857b000652a4929965d108a599c92688c92dbe490a01dc4750782372200bc005229a5c148e681c480230cb40028dc724a245348dc814f1faa034c2c8925300224934239976d0122490c82c846701c21ad2008c005229a49446e3814f01d211ac35a4005800a005c19680410022034a002c041000a004400b91b9007658bc7ae9115098e4602020c017237217c492885f3249a11fc00885ed030900160088017237200142f985f1249a494c928816704cd00160088179002e46e4002925102ce00ec02092bf13ea17145e9847b08fe120c9239243249a4954026803d1eba05240ad9181005e3cb40c9823f046a42b49058b3d23f101060029251002e46e402c806f00ae11d40b38011002e46e47ea962f1eba052447d8041222a46040188029022e046428683c117b658cc48b95a300460d3c9ee406f802e46e402c800524a200ec0b3801102f2491c026806f249a117cb178f5d0292056c88a91810062072c43280390326216c430849d1e0a42b446188df306608b428d92430812128c21f90590cce2d24241925480df00140e3925080b303a402c924c8077004400b8f5d04ed001600b859b065a005c8dc815d0b3600440bc81cf0d2258bcc7892530076491c23085731d9e23cc47c88c311be110c21e84072cfa0014926403ba8b24a6c34c95372c5a2f6a008c01723723f540aa803b24a217c400892470b1a162c0378099039e63c49608309021a026c19f87ce8133005c8dc803b24a217c40aa868080df005c8dc803b24a217c40aa856f02f201bc24e8099249a12ec25b8c09068502660ae80e91daa073c296406f80225c049234011802e46e401d925102ba17c40aa856f02f2118410888f311ea230c9cd89eb087a490c203801100de493423c842f2372127425d84b720b23024830406f8ade05e401d925108c2005c8dc815d02aa17c410888f31186110c21e840713d6490c47c88df000b03a4002851b0a2a199c24e982b24a900ee2c392470b0616240b381550ade005c8dc803b02b6039c2f9924d24a611fc2e6813900de117410c924280df1eb40268167002e46e403792550f92062c914800b047a3ee42d38f7880df11fc0268167002e46e47ea806f2452026418c91150086002c11f8f5e80df19741b3806f0f9a026c000413981c20adc82c406f848201340bc8017237201bc7dc88cb2416110c07f8f190c7e47e2073c1550d02073c18485bb02f2005c8dc81d3249a06cc8c08277032642b407981b90272039c90581a507fd04e60e9924d02ce05e400b91b9036609dc0aa8587248e16242c1803b0d02073c8c08193215a006c11680f306120134782813924a6118c9219255096e09246cb41b383a649340bc8017237206cc85692532d9e5dec1ca911483a7055434081cf061205e42b78587248e16242c1803b002e46e407481d3045a0b4427e97cf3372382a01dcfd5007200ec88a91e30ca24b020e9c45f009a07f20aac56f02f2005c8dc85ed03a6493430480e90b0e491c026845f03ca445401c8155042e07f6c02806f093a232c0fe4217802e074c30485b502ce08b401380172372079488a815503a618242c39247249a17b42b7821704ee01fc0da80f70801))) (q (ReplayFast.packedGroup 6 0x237402381cb2371011e9298047249a17f41a14047809a011c8c0404d802e4944019924708c2005401e803f31e200148a69115020a053401c8049013213541bc90ad0a360a7424788450cca207c92a890305c5011e27e801724a200cc92384610832145428d8075035213ca019c01724a2005488a803d007e494cc788005229a5c0424e84b70986493482c846b008e01348c08033104e5cf42084033802e4944002914d002a44540a68039108623dcbc78809006616ca026c1052e1e4e3414e4047802e0b7201fc005229a00546a19114807b005c0028dc68077495411f83f9241500ce1b7922907f200f200bc005229a005488a8105029a3f4c7e780330bda00ec8dc8059002e00fcb4081cb10b6217441f8837129259b44ca856f0a961e0c17d83692c1e48a44469705064a08ec92a403f808e00fc9234047806600ec00a8043249a121c00b806d237201642f68005229a4454082814d09aa15ec590813b215a2114b7088df2e4d00fe00a803b090e005c23a803f04fe03dc0d2828723c500fe00b803d801608c411f823723f2495404491e2802f00cc01d91b900b217b4002914d002a44540a68039009200f4021924d002e207442f81d0807b00cc01d91b900b217b4002914d002a44540a6803900923c1400b81c72499005e019803b237201642f68005229a005488a814d08be11b4232924724aa490c206803d0396216c41f89492cda15bc00b403d80760054243966701a100ee0238033800a453401f9181006600f49268015222a04140a6803b237205c402780010252350cb2d8835107615bc2bd882b107e491c23a85cb009a48a47788357247e47e40d881ed0b0242b2027c171000a4534019803d249a005488a8317127a0af441a883b0ade15ec41f92472cda11d42e5804d245240741ab80a4807f00cc01e924d002a4454002914d007646e40b881a9035642b491f80df1642491c23a805100020c5c49e82bd106a20ec2b7883f0b9600fc0274051802a4454002914d007a4934019803b237206a485680df1642491c23a81ab247e05c4082814d0252596c2e6883b06aa013e02692288077041407485f32d020084000856f014100ce01e8005229a005488a803308f611d4923803b0af6252201dd243249a00148a6884511925b7a019c03d249a00148a68015222a04140a6803b02e22b6c2e6856f0f5a04ec4238845114a0134914803308aa47e40f6800b047a0dea026c005229a005488a814d0072012402887c900164954075846d081500ce18b8005229a005488a814d0072012491493dd00aa002c075823d103e5ccc23692430066495201dc04d230200f492691b901d200148a68015222a04140a6803b090e0584010856f2e2500ee0269181007a49348dc80e924a600ec2eb814b02e6013a026d1b9002a44540c6803d249a03a4002914d020a0534026856f215604ea026d1b9002a44540c6803d249a03a4002914d04a62844002914d2372005488a818d249a03a49148f3d247e0d5c8fc853103d64f7201ed25308fe00f48dc817108e100f623f803d00ae04e48c08005229a3f54929809120b2025400a9115029a01342b792bf0b864c0c05a849d0bba2d347d74057a302005488a8fd50186068201ec47f002a00f4021817101fa009c0d580011de60df41fe403d80ae00f49219253096e177201ec057007a1774929403d807a15bc030847f01fa05c40138005229a005488a8105029a00e4929805d05421072030c03d0ade00148a68015222a04140a6813b107e216c8dc80611b4a4162030d77b24a5015e01e856f000a453400a9115020a053402b878525422d349f6977b20ae3d0482c84d3215a31ec09d4057807a15bc966847f002a4454002914d0b9a52540b98de927ba0c5c1058b2d2b1100f62e1801500ae00f43c28b4d27da4afc7d7405788fe010c0b88c3b01fa009c01281ab00023bcc1fe404fa45200148a68015222a04146258bf727ba049442d883f2cda0d5c518403d87c6494cbbd9059007a491cbb692432ef641648dc80e108fe005488a8005229a3f5413385c304a61eb4914804f24aa005c4df84cf2a0e3e54273800b04e64f72027d229002a4454002914d009211a41208424807b46e4002914d002a4454082857b1c3252a200ac01100de4602008c005229a04240088057249a013c00a83e3000a45340459250802b00540329250802b21144648847114a00148a681090022015c92680fd009e05a42cd8153002a42b401e8dc7036248fc1b98001062e0184013822d06fa5a349144061813600440d8923f0b3600146e3924300ae4934027914d090211cc92a924711e20e7c04789eb245218f48fc84d306761bc48f18639283e187a01ed25300ae493423c801101fa00148a685fd096e038c29f4015800a4534084801100ae493407e8169012e005403080d901ba4164905818b007a490c23c84bb2e4a009c03d802d0ca610c201ec057249a00440b4818b24aa211c4528841000a453401e91f9011e491c239805124520d5c5b3408f8c7e0e7a01ec01100ae493407e8169000a45340248fd51e320914239924708120e7c405863d03c6089415d82b3090a185200ac097000a45340a9884510622104084801100ae493407e8169009259ec14d80152416062c92a94fb23c6092c013847908e6490c923803d08120e7c249880b0c7a) (q (ReplayFast.packedGroup 6 0xbe1e282c280471ab4854400587e200fc9b883f7000a00bc0ee83f905ae3624b06948901a6013c000809b009a0bc4bea802300ae354c0418d4d1a52344c21d819880af0ed46b78cf5055233ea027c3f1007e58341b99371005e0fe40278b891b122df421d809b009a2e342108b8f05ae0b7c178862717161b6c181404f807e10841f883f7291200140178054807f00fc000804f2faa00fc1fb8005005e356c1da8cfe80ab2de45b183b3171d00fe5c8802f87ee0fe41f8803f005e000416f85c11e3a011a028c35d076a3222027c3f128e900be01f83f707f20fc401781a7025a0144023402f80ae00fc0b481dd07ee1344017805907f20fc416f807300aa170402381ad2c5e2c0422384f324ca147c2ec402f807e05a41fc83f1258204c4023802f009d016601f97d52c85015e1f89371007e05a41fb83f92c1a58bc0238245044e3ddc96f802f1fb1011e14581f4807f011c1fb83f907e2001401f80570516069c02c819522da0d4c8bc405987e20fe401f80570516069c95983f907ee00fc6758005008e0fc4030937108420b7c178863715860f3c74a8b651ade0134191831d042a5f747be4057807e0fdc1f88cd300ae01641d2805d00c30b7c02ac0550c6d01660f9804e80af0fdc1fc800100a30b7c2e0403f87ee00140ea804701f60fe41f8922b063a01441228057034e454402c8de9000262fc01f40598aea15ec93187b124b1015e028804707ee00141fc83f124560c74021918500b201740e182b900ad01761f8937105be4b6a02cc3f907e248ac1fb8005113620d441581dd06860c740ab81ad216a025c78985df0bc20dcc06499b90536015e2e08b7680a3011c1fb800507f20fc4915831d02ae3f740ee81f523fe069c0d68043230a42d41a181071136025c78988351072177c2f09265105603141b980c920ba66e410a841b16021c44602404f85be2cea026c7a10ad2098c3e64047808e013c1fc83532215011e87d804707ee0fe41f88051009a4462028c0fb02c63c6412280010b820d2455f87650ec21dac1428449093e163a026c04d00a101561e78ba080a30fdc0028047034e437c1c683f922160fc466983a9068a43dc18d8b64809f0fc488c404d85be5522023c3f12232434c1fc86bc808746140ca9118807f41740cf91188047355c1da8cfc80370f1c008c03f00225b84000809b2006008c0de81dd0036460c91e914f032a445c021964f008e0b1c1be82052b9e1522023c51f212a496c23d807124bd010eb7086f705be1b5c19d83fc8037462c929801b004706b47e8401b9fa20e348018001002200fca8696e10dee006c00f8023008651cc02683f90b81010ea86801b0046026cb7080430a921fcc11192d313c1010e59e950d0dee1d8433882610dae3dc44f0402393c236241ed964e803707541e5950d013a5b8402385910b36008c027847f003601dc3f980432c9d008e7888022809f5b8437b87a90f4a1eac6de8dbb1ade2c946dc817b2c9e1b5ccbf84a71ecd011e0ee96e10dee02740768135009e008c3d580472c9e4c2c16f82610dae6024cac404781360274076804f03b6196cb70849109de04fc02382e48047076c011820300f1013e2068412809b51cc15c97c6807f00fc0004047adc212441e286f7013a03b427792fb04f205940b583f280875b84248809d09760be4290851f09d6125c2c880bf004605b41d0403f83620f147e84011a31641e40d8801080771d6c3b18592802340ec83c906f032e00440008317066e06b41fb81f880670d541ba40178066001409c91b8802b1cac2fb84b30c950016019803b215a037490580d920b2037c92680d7002e00148a68015222a371c92985fd04fe0fe409093dd057900ee019806701ae005c9288005229a005401d81a9013a5b848c08dc724a612fcb83924d31e217bc603403b8066005c002914d002a445482c80e5249a371c20a81a92302401c9298d43093663c2019c01724a200cc053803b006617b400b9251000a453400a91151b8e17c48dc925301fa048401ec1a31a8500ee00b9251006617bc92680f30be246e40028dc7229a005488a8105029a00e4024829d1082211441b803d103e00ec92198f12b2e169c094403b88f200ea01ec01724a200148a68015222a04140a685a5007e04a201dc22d05c605bc0134033802e00146e38033002e4944002914d002a4454082803f2c82011c0218033007e00f446e801724a200148a68015222a0414c78925312323dec08585fd249a013401d90ac809b005c9288015222a00148a6894316de331c923403b920600ea023c033007e005c9288005229a005488a8105029a00e40248046808700cc01f801724a200148a68015222a04140a680390092010c023c80d107e0a72021d229002e4944002914d002a44540a682e3248663c42d888f311ea20fc41b880906d2565a01fc01724a200148a68015222a04140a6806d08d6119c2378461056249349219255248e010c18a9229007e04f44238841114a20dc02393dd127a16a41bb4047ad5a385c25b82ae807f00148a68fd506ae07c48fc403d800a453400a91151086005c9288105053900ce00b9251000a453400a9115020a053401c8fd31f9e00f401f85610aba00cc9238461008e20e442188f72f1e049caad85b305f6255c4e3836f04764e8a023c015222a00148a6814d10be) (ReplayFast.packedGroup 6 0xfccac940dd80720bbc2f680010b860e04027403983ba039cbd383a700820fac0008005059d00a6073801a80133e74003903b1f3a03d405e802d03420a24141800b2dc2462c86491ed01ba08dc01492890b4e002422d8467085e49ca004d12f2512056401c96e12192002440687bd105663f4a8f83df2e021d3a014d03b03420a0c0058f9d051203d405e91ed046e5b8486480dd225e00e48c58029005a00241f19833250649cc23287d9105e20740a6815722ba657491b4121890605cc01341198f4a1f2c3c3809b2e9e4b0408c98fd084e163a08cc9b30c0a1a02011c0230b31045e0118ec0820f008c75440fb8046159a079c02316d903be0118d2881db008c6ba40eb8046387a074c0231d79039e01185d681bf008c75240d98046398a06bc023182103260118d12818b008c64240c380463ba2060c0231d0902fe0118e1a8173008c71140b180463b9a052c0231d4102860118e4c813b008c2ec40998046176a046d0d1032a44ca044c169014901de03b8604810f008c76f897d1add012602481511ce5020669585df1a6d01ee5de8c0508762f72034c0bf009d01566cc80190285014eab984590a721cea028c3991ae1013624080fd004d00d636d8052806350042b580c1033606542f791648047070425083c306d50046b67812f1e3a0c3c0dd83e71525001e0408011009e0f641ea81ab337201040ee800500aa008c003954915762b44147977912820d1cae7834507e6087401a8f69011a1d943b5859307c238f401880b91f6e4a0c8c58ea302fa0a5a003c0410102004402781b1000a0afc020808103b207540ee800700a2175a011c0810022013c1ec81b10356001400599b90ade01040ee83430c6e0134359806900462e42034c0dd054645b48fb815112f654b442285e1130501560ec81d503ba010404080070022013c02883d907aa06c400b80050016000404a8637009a3df402a836d04d2008a028c06929d901360408011009e0f64cdc81dd000a0764aa4828f0afe08acc818b008023001c040800503aa07641f78011009a0004ac78098809b005ccdc94752faa1294026807d00a20262026c9132a92035a008c1dd00220204cdc800700f602340ea85d10715004604099b9000e01ec046808703aa0014524804d07de005c02081d9002257f404481f71d8202846058c11181e02c455c4089851e5594bbc96e1013a258c37b826125f64d9c1b2407b802e00140ea81d9004e02fc126800100f60a3cb70809d12c6098437b80890ff23b02044c255049a0fbc002807b051e0bb40c08c0b2cba07ea003c0810082076400381b10185001e3d28f610102005c02081dd000a07540ec80c507de111400385d7057e29bc1218f4701120252062c08100820764061c04f088a0092044d00323da0d84190912e810f01040028175058d02061fa804109120f1c0ee83eb2c1a02049158c0f17220db41e28094810358341dd8291030101661aa815104e9010e023807d1849010600281ad035e010c02083c70131010602c81ad035e001402182cd0082069c0ee80810686037c0c0844b160102060d38001303e01640d681af000a010c166960d010e01f4040408783ba069cc0f81ad035e001402182cd00b20104b068a0701364fb448094d70d721afc043830100fa42c2040c051002d01660ee81ad035e001402180d3059a01646c4807d1871016606982cd00fa2a6a021c089078a07540d780c3008206b40d381dd000a0764000808103c2010c013821b00b22c02040c001030219bc04040c3a83e4dc4b0680c481130324aa481af035a00140ec828f0afe244c027408184562c04c8181e080b3051c38c82ad05a6161c2c6826d0101010e0468f23008629945804043860a1b44315871304421eac224808900b201e42c7404183ba036400080e707021a440d780d90186069c78e80430081039e06181af009d0396863830881c71a8c6a040dfa82618dc5878d89296e037c9b883732a5e1b241d480e30bc22df45db8bb5172602ac5dc40e3972e2f945c18be301562f8206fc5e30bbe2ec206cc005035a06bc06180c90c6e07642df804f048e552411180d78afe0a3a064c1af035a1292061c3c9018503167b68148818707740d798f4818317cc2f790ea817f0dfc1be8026816b09541db40a7865a1a3406940a582da0302050c65304fa520a03ac07517550266166807d0c6d0256000806681230014005408b86aa0b2a044c26d0c820b241694083800a01ee03d82650112020c04580f52da264ec1ea962928ea013c4ff842d0049022e1d483ab07de153a041d2c300f603d413296d10116020a047c3fb2469022e0b783ef049a51d41c5408980f603d4132808901060fbca8694751e865b42044c2650b46022403d92c306160c4418980f504ca0e8cc9d81a92da20a9c25293110002137431b40899ec217ec2eb4087842613ec29e407b80f6020e1ea804e80f70994aff828f03de168a03bc26b0c0d01c60388dfb0bbe37ba038c5e3091901be299812c80cf019c5bb403588a200d42c8406d83ba042a033c0671b122da2033d9b90cf6019c1c8834280cf66e42f18b6a80cb0f141c082f1080a026c14a87d30f9a190cae78205058d01863ac901a80bb1f6c4a6401581fe005202cc087093d015e2fc83d2809f0ff400283fe809b0f54394400785a2001a01fc9770d35)))) (q (q (ReplayFast.packedGroup 6 0x42c0b98057001a09440c380f1068236bc5944015810e0282009c00d009d004604d94b502da049a006c00d07ba0f54178801100a6302a008c3e907aa005c1ee8116801b00041f48005001a000c13f83e907da0d1c3b282f107ba1884082400d800a00342f682ef065a16e42da8010801b0fa41f68005001a01fc13f83450001003600981b7001a0fa400b83dd07da00141ec800101a606d42e0801501120bac066401580020c5c06982f1000a5b3c053977b023e2d042668037033a146489e91c52336119c0244013821e0bc41f483ed000a5b3c00980ff07aa02b400081b500761644a8984e5068e139c1394013ad9e0004a58868d0d2100361f4801707da00148d7800d05e648dc0c8819d22f241440db81b52ef65b3c7fb8a7d24660cbc79080c7246900361f68fbd000a46bc030905101ee0f5400981b7036a42a47fb914701b6072442d883f00b648c401794a9001a198c4cc84d3246601ec02f832d002a139202fc2f1015e028a02dc0db0392216c41f84df0af6198c00694a88027017c1f68005235e45e40099147037242a406d809700ce01cc331951f208e20bc415810d2c5e22dc42d805b0ade073491885ed03d21954916407389a6137c47d923080cf0fb400291af246a0cb42f8834280270fb400291af029e04dc8bc806120a23ef40dd98c90026019c42d883f178615ec91884ef09da192a033c3ed00c2414400291af073a48cc91b84bf05e2105a009d1af029e48d419688cd0be215d4009406187da00148d780e100ce01840e6406780be0fb400291af01c20fa400b819d019e48cc03382f50bda17c491b9235095e05048859047228e060c2b785c280cf03fc2f685f1246e48d42578faf208e127405b405f87da00148d783e9002e017c828819d01c2019c0e490471e3a3fda033d1af20a203840ce806190ba4e6cb3280b322f2024c0db90a880bf0bac13f80f707d20fb402f80c500ce62fc1a380610a9e05b4039405f800a017c19640c584fe0fb41ea83e9002e03142a7834701e5031607b82d101a5019e00085ed07aa031400b83dd00ce03ac1d980d6820b041409480d7000a04b407381050252035c00281310212042c09a829f30aa079a09ac0051e3a5b3cb4483f307da06f2098c0d7025b034460490711fa104a60828129002e0ed44494129820a1cdc16b89651b761b6cadc82df12de0cac49886ff0e46197433598ae821301fc00180171e3a6084b678b41068e042ca8983850d2104164d889d707e60fb43c44103809e0314201408b800e01ea019c151020600cc0458317063a08f4b2190fe8207040c08481052b26436a091d23d222e06548c1411f896e2b92067c5f3235d03161f480c52c1a033a062c0c5019f0eec1e3807a819b26cc1358d0a818b031407383c5000200144d9801d05e2302a062c3c70685012e0038025804a01ec82f81dd2c0641fa012c1dd0b86012c01c800103b200940ee94b713e5012e01c800103b2012c0d487f3045d012e01c804b00360774073404b80020764012804103850096012817107d6048c80e402583ba05c401280fd08fe009c1c3802508fe0a62012c0070b8619ec1f781d9004a030c1fa807b08f62684b148189005a012c04e80bd163a2eaa025c04b01ce5d5a061c381000101862a7848300c10216177807b805e0dca008c001000a0fa41f68011317e01fa029c0eb005e0dcc1388c0f29822e4417f805303020f1431b83810f4a02145fe865304120f44a15865d068a30143b2876b2b66171c4584053805e0dcc1388c0f298225840428bfc805f031444980c5026207742f680c501ae15bc07580cd005e0bc40949991052604b40678257172201ec02991c9242a2e9c29c853b00ce1fb401284ad245d00be01780c51b9500be0628c0b018a030c37d8135005e3012061c0c501862e44075811f10f204d41e2802f20da301416b82df0c6e085498f4135818a2f340618b9101ae03ac08b989e8263358c1a1412d85e21cec03281df0f7e0cba094c7a300c90316af08d89018a2ee42f28be4818b3624062406582525e7c075812d0c6e060403289cd00cd04b609683730e1a273ccb886930d2a19fc37599070b9e0b84271802505a2254a096d79f02622ff407594772f3e04b2098d79f17220bc4075878717e61a246d086370f9a3d1c6028367022e0ce2096c11f12d904a6bcf80d6824f1e8c17487cc81d7049c0758342824f352c6c48ba081bf0aa46b740c5818a037c1a185e1069903ae0998ba081bf1eb40998892818b3a4c0a140c3b3060602054c001015203141e38daf024e0caa054c0a91b12030c07581330612178406f40c38152000416b83c507ba100405482e702660c2400083c51b12001c09280c3024f0ed400b40c38bc635ca054c0011b5e422c0618dbb1ab23a9c12d83b5073605f40548634809308cc024412597b20bbc7418d890761008e011814280fb10040d4807c823f2e4417f8bcd0a96035c3bd8891023e0174c5c860d180a2ff433e98030f0e07dc3e6836713f63d1c033411f81ae1e8c6028b9105fe62e2042cb9106860e041e280d70dbe18345f4947712de4d8c2f08bbd06e22fe40fb83bf1fc6573c1f98ba10eca0c34cc1863704b61bfc49481d7180a2eac37b80848073077401c867b20fd0376038811e807300140ee80010082039c06e83ef07b206c415f95490072) (q (ReplayFast.packedGroup 6 0x39c00e80090356002c01692648017004400e800b0012008406996c5035206ac0d384fd2b124574932928913e627842ba84d318fe0094022810f08e60ab2010d6c50356069cbbd806f22ba4a2401c912e80130074003801100160074b6286830d2203f44f080210052029404e800904ba006cb1783ef038500a6008801d2d8a00844f984fd0a3e00942d080e725110096008802113e6007406080810db60ed40898017006a2a6c00282c707d639e410f98fe804321fc092400b803a0104005802107de00a40e14021804201ac008801d000e009402080050d220004027834703620f641029549058e00cc7f6402180d6007400380050016000401083330662013c0d886e313e5008607381a080130274004400b803a012c00e800b000e0082005c00b003a06ac0168306801700740d481ab034e000418b80110d22010c01f8005000e002c183803322b2431494080390aea449c0268059074e023a026c317009e0b6419d91e88067002c283803308ee0b6a021c04b003900fe00e81a9034e010c01f8b190b2200ce00c8032808700740d5800103b201a201fc01d007e115c0038452807f00741fa80110d2200740d481ab034e000418b8005011e25ac02e80bf008500f62f080b8802b005407640398aea04947bd803c803b039c0268011007e00e42e1801d197a0342026c9b300221a4201fc0110d2226cc0088c09003a034cc74887100b500e60358fd0806713cc6fa401180d6004406180128023030c019804d0002001c0ec95e1036200e4008854f0fa650ac05a803f13e50136061804e806700041c080130002026c01981a9035652dc9528381000e07540ec80250ec21f4460c804d146e2ab2019c0010136039c01983ef06921d8400380548067005c09180010f5a0e0400280410f5e00cc046405d80ba002c7f881fb051a15d402c405b81ce342a029c06b00fd01166c88d2b079e3182016c00502ee0f34016830b0f1251bc1dc826f0ce201f402d402d80020036029802d001a0112016c02d0092224a016c053019a00b2029c053009201ea029c049005e66e40294023805e046c311810f0691006603291570aea49f200ac015003201d412f85e3004501d60398019072e050a00cc073002a01d40998691010a00642ef8d04810b177c6ed40758bc2008e0998690802b008c039946b282604cc34880150bc2132c4b79363165e00642b68d0c802b1a44a09946b07ae0f7400a80fb01561784064402380e6050c00c813328d6050c0398f7b00462c94697402387ae008a039c3d71b1201cc6fe99b9024a178c042407382660c242ef99b9024901266d78001001b0f5c03583d500920032035c3c5077600ba02fc06101d20f140498013011203c406e832e806b1bec3328034808b01cc03d402f8002025403d8109011666e41d781170c6e00bc03a804507260d0c02f806b08e612042c880e7023101ae035834280bf0e4c16f998307b2017c035c0e719c1017e058805f019601aa03ac00100f604240458095075e66e401781170c6e098416f998307b2035c5de80750dfa021c057832f0a5e13f429a810d1d92051401386190141021e1a1801d02060414346402f822e18dc1ec80eb005e00b404380d7041a04744b6889111322e443be82fd181e00643cc836d06c600f4193411da932035a08bc0eb053606044a7936b12e6045c449802d805a01ea08bcf5101ad04360de827b08ae04744564109802e000403d99b9022d04160df995700bd00b63d2802c80cb15cc8ad402d80ca00b2080c12b005903fe1ad802c81ef113c01640f384ae00b2078c31f00590146028802c81d30bc401640e1871e00b206ec3ad0059036e27b802c81ab647c01640cf8e3a38f2066c2c50059031e587802c818b2454016403f8e3a00fa05fc71d0d4102de6d9802c81670b0401640b18e3a55da056c71d1611029e14a802c814b1c74255403b807600b2051c17f0059028638e8dac812f083c0164093a89200b2044c2ed0059021ecbf802c810716b40164077af0200b2039d347005901c64a2802c80cf4f3c0164063a5aa00b2030c6eb0059017e38e854480bb1cec016405b9b5e040202ac3ef004a1f3a028c2f120d901261dd808280770bc46e6403784aa0482016c03703ba04cc2f6802d007607fc1c980011b5e0bda01dc2ef00f60f541dd800d801a100201bc03b337200da01dc02d1ca500de01b8d8901b900de55980d2805b00dc0168d30806f00b4024803b07ba52dc2a98e5f00aa284c1af402d80760f749b880370bda52dc2a98f7b005a36243eb854d0bc23844307879500a232c4687894b12b20b52028c03b1b1200dc03887a90bc20f74a5b8553066a0142024c03b0ade362403880368077018c0168daf1b72302c01d896d17a900ee01d8e7f0a960f146d78db9005a302c1da8fcf0ef601746aa403b9b5e36e40168c0b076a00ec1c083c50ef6001c6aa818f3332320a01dcdaf12c9004e0098404806f00dc01d8133181500ee01b800105de36bc00094c10266259201bc6031d7d00b6052802d01d217840588d89017d00b609980b0801b0b7c002803703fe039c31b8013000a00dc0ff8343001a49940c0800d24ca0014b14818911aa00b490282ab219203c406a8497198a26ca01bd07f00f6004c1288037000a00ec1c48076807701ec0098037000a0a0201bc00501ce) (ReplayFast.packedGroup 4 0x4602080f500065b8405e81c300c201ac5ab802b07de036c15f400f83ba002e78e8010801341e4003801b2c5e070c1f58fda800700242f682ef002a002400595f30002003caa0812f022207741c881bb0b6a01ac1f38b490005005678e800f80120774029800904b200bc2f6801f001e042c2da8099001657cc05d87f3004d003e00595d30011002e00485ed05de0024005832d08fe000404d80570b72003c00b96cf31d20344144809f150255541ef801500925f1c40d820108ae1b0cc2a807913161b1408a8656802f1aec7ce401588fe5b3cc7480d12aaa0052007c00900160cb402b8589001e004200ac0f914760d2a008c01b0375003e004800b065a015cb67806b01a1002e0ee800980220074004800b075e003c1fa83eb0122507ca3596d72c1a02a400b84fd019e11cc1f282290082011c00c8014802f0044005801d07ea002400783d70d22023c1f588050d72507c04880a92c1a5b5ca358005005e026c18b804100ba02b4ca68019008e03bc68282a91a45002e00483dd00120044039800b002d005607780351a45002e0048d8900221a4400580150bc60024cdc80110d22178406c401580120f5c0088014801700241eb83b5001633d49b899b91ade0d446b4400b80124dc4008800907ae1a441da80de80130024003801c8013))) (q (ReplayFast.packedGroup 3 0xc0748001002624bc147400180060014000800b00be0774002400b800a000c08040058032000c00b80e900d602dc0008005013a0042002c003000a1fcc00c81d50166028c00380170016020c4f9400b8fc200bc3628019000a000c3f9800a8033001403581e6802f006400b86d30d92000c07b80f3005d006600b8003014e00ea00bc00301d21b4c36486d1000a0124035802f002a025c7e889510d2203847c5809d006201dc05d8036802b00bc3f980030d92002e07f82c6800b0014005806d001600142fd800f8006040402f80008017039c0024009807a041a002c00b0012003c00380050006031c008806313e5) (q (ReplayFast.packedGroup 2 0xc017800100a200240028a8100be016c3484005800e01fc00380048013000c00380e90802000c0008007018e06dc03383d9005e0144007869101c6039400489e506b224da003c001000606ac0ee800703520314005806713e5002e001802f01d20004c9d806100d601c406a8ba30da2005419d8022800b) (ReplayFast.packedGroup 0 0x3412c806b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38728 : (runProg 6 (evenMask 217) (s38728,get4 s38728 0) p38728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h79 h86 h91 h96 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38728 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3259 u128 128),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z890 u22 22),Z4278,Z7610,(R Z890 u22 22)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z4895 u78 78),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z5731 u63 63) u109 109),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z167 68),Z3546,(R (R Z6931 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u86 Z1115 86),(R Z4512 u63 63),(R (R Z7836 u64 64) u128 128),(R u86 Z1115 86)⟩,⟨(R u68 Z1863 68),Z5307,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,Z5814,Z2698,Z2698⟩⟩,⟨⟨Z384,Z3735,(R (R Z7117 u64 64) u128 128),Z384⟩,⟨(R u57 Z1250 57),Z4681,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2033,(R (R Z5453 u63 63) u91 91),Z2033,Z2033⟩,⟨(R u53 Z2818 53),Z6036,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z619,(R Z3984 u78 78),(R (R Z7361 u64 64) u128 128),Z619⟩,⟨(R u96 Z1433 96),(R (R Z4804 u78 78) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2217,(R Z5548 u106 106),Z2217,Z2217⟩,⟨(R u57 Z2955 57),Z6406,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3357,(R Z6744 u46 46),(R u65 Z23 65)⟩,⟨Z956,(R Z4310 u63 63),(R (R (R Z7684 u46 46) u64 64) u128 128),Z956⟩,⟨Z1729,(R Z5218 u91 91),Z1729,Z1729⟩,⟨Z2581,(R Z5751 u63 63),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z207 65),Z3583,Z6980,(R u65 Z207 65)⟩,⟨Z1134,(R Z4554 u106 106),Z1134,Z1134⟩,⟨Z1928,(R Z5339 u63 63),Z1928,Z1928⟩,⟨Z2718,(R Z5833 u109 109),Z2718,Z2718⟩⟩,⟨⟨Z440,Z3782,Z7152,Z440⟩,⟨Z1305,(R Z4705 u63 63),Z1305,Z1305⟩,⟨Z2058,(R Z5474 u91 91),Z2058,Z2058⟩,⟨(R Z2880 u64 64),Z6146,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4025 u78 78),Z7428,(R Z675 u46 46)⟩,⟨Z1481,(R (R Z4825 u63 63) u78 78),Z1481,Z1481⟩,⟨Z2248,Z5567,Z2248,Z2248⟩,⟨(R u121 Z3026 121),(R Z6480 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,(R (R Z6792 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4365 u63 63) u91 91),Z7746,(R u4 Z990 4)⟩,⟨Z1789,Z5264,Z1789,Z1789⟩,⟨Z2634,(R (R Z5773 u63 63) u106 106),Z2634,Z2634⟩⟩,⟨⟨Z291,Z3641,(R (R Z7021 u64 64) u128 128),Z291⟩,⟨Z1166,(R (R Z4587 u63 63) u106 106),Z1166,Z1166⟩,⟨Z1966,(R Z5382 u109 109),Z1966,Z1966⟩,⟨(R u117 Z2741 117),Z5850,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z519 u15 15),Z3828,Z7232,(R Z519 u15 15)⟩,⟨Z1331,(R Z4731 u63 63),Z1331,Z1331⟩,⟨Z2079,(R (R Z5493 u63 63) u91 91),Z2079,Z2079⟩,⟨(R u57 Z2918 57),(R Z6220 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z4047 u63 63) u78 78),Z7462,(R (R u79 Z756 79) u111 111)⟩,⟨Z1533,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1533,Z1533⟩,⟨Z2287,Z5673,Z2287,Z2287⟩,⟨Z3088,Z6536,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3472,(R Z6859 u46 46),(R u4 Z148 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4414,Z7789,(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u4 Z1827 4),(R Z5284 u63 63),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,(R Z5793 u109 109),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z345 4),Z3694,Z7070,(R u4 Z345 4)⟩,⟨(R u86 Z1211 86),(R Z4637 u109 109),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2000,Z5403,Z2000,Z2000⟩,⟨(R u53 Z2759 53),(R Z5867 u63 63),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3864,Z7297,(R u68 Z574 68)⟩,⟨Z1364,(R (R Z4783 u63 63) u78 78),Z1364,Z1364⟩,⟨Z2152,Z5525,Z2152,Z2152⟩,⟨(R u121 Z2938 121),Z6322,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4241,Z7525,(R u96 Z804 96)⟩,⟨Z1594,(R (R Z4878 u78 78) u109 109),Z1594,Z1594⟩,⟨(R u47 Z2403 47),(R Z5712 u106 106),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6626 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,Z6719,(R u1 Z9 1)⟩,⟨(R u86 Z908 86),Z4289,(R (R Z7642 u64 64) u128 128),(R u86 Z908 86)⟩,⟨(R u1 Z1663 1),(R Z4899 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2505 u111 111) u128 128),Z5736,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z171 68),Z3551,Z6953,(R u68 Z171 68)⟩,⟨(R u86 Z1119 86),Z4533,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u86 Z1119 86)⟩,⟨(R u53 Z1879 53),(R Z5312 u63 63),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2703,(R Z5818 u109 109),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z398 1),Z3741,(R Z7124 u46 46),(R u1 Z398 1)⟩,⟨Z1256,Z4686,Z1256,Z1256⟩,⟨Z2042,(R Z5457 u91 91),Z2042,Z2042⟩,⟨(R u117 Z2834 117),Z6076,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z3992 u78 78) u91 91),(R (R Z7387 u64 64) u128 128),(R u79 Z639 79)⟩,⟨(R u96 Z1439 96),(R (R Z4808 u78 78) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2225,Z5554,Z2225,Z2225⟩,⟨(R u121 Z2976 121),Z6424,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,(R (R Z6763 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z968 u91 91),(R (R Z4330 u91 91) u106 106),(R (R Z7696 u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1738,Z5226,Z1738,Z1738⟩,⟨Z2598,(R (R Z5760 u63 63) u106 106),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z214 65),Z3591,(R (R Z6991 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1143,(R Z4566 u106 106),Z1143,Z1143⟩,⟨(R Z1948 u46 46),(R Z5363 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2725 53),(R (R Z5837 u63 63) u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z462,Z3789,Z7165,Z462⟩,⟨Z1312,Z4713,Z1312,Z1312⟩,⟨Z2064,(R Z5479 u91 91),Z2064,Z2064⟩,⟨(R Z2885 u64 64),Z6162,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4032 u78 78),Z7439,(R u79 Z733 79)⟩,⟨Z1497,(R Z4847 u78 78),Z1497,Z1497⟩,⟨Z2256,(R Z5571 u63 63),Z2256,Z2256⟩,⟨(R u121 Z3037 121),(R (R Z6491 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3430,(R Z6825 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z4373,Z7754,(R u68 Z1006 68)⟩,⟨Z1799,(R (R Z5269 u106 106) u109 109),Z1799,Z1799⟩,⟨Z2646,(R Z5777 u106 106),Z2646,Z2646⟩⟩,⟨⟨(R Z307 u15 15),Z3647,(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z307 u15 15)⟩,⟨Z1174,Z4599,Z1174,Z1174⟩,⟨Z1972,Z5386,Z1972,Z1972⟩,⟨(R u117 Z2745 117),Z5855,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3833,Z7248,(R Z543 u91 91)⟩,⟨Z1337,(R Z4770 u78 78),Z1337,Z1337⟩,⟨Z2083,(R Z5497 u91 91),Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z6254,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4196 u91 91),(R Z7470 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R Z4865 u78 78) u106 106),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R Z2292 u106 106),Z5688,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3098,Z6550,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3489,(R (R Z6873 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R Z4419 u63 63),Z7797,(R u117 Z1062 117)⟩,⟨(R u4 Z1834 4),(R Z5289 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2675,Z5797,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z352 4),Z3708,Z7076,(R u4 Z352 4)⟩,⟨(R u96 Z1217 96),(R (R Z4647 u63 63) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2010,Z5410,Z2010,Z2010⟩,⟨(R u117 Z2782 117),(R Z5872 u63 63),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3874,(R (R Z7306 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1396,(R Z4788 u78 78),Z1396,Z1396⟩,⟨Z2160,Z5533,Z2160,Z2160⟩,⟨(R u121 Z2943 121),(R (R Z6346 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4249 u63 63),(R (R Z7556 u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R u96 Z1634 96),(R (R (R Z4882 u63 63) u78 78) u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R u47 (R Z2425 u15 15) 47) u63 63),Z5718,(R (R u47 (R Z2425 u15 15) 47) u63 63),(R (R u47 (R Z2425 u15 15) 47) u63 63)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6650 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3335,(R (R Z6730 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z926,Z4294,Z7661,Z926⟩,⟨(R u65 Z1694 65),(R (R Z4903 u63 63) u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5743,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z175,Z3566,Z6964,Z175⟩,⟨(R u86 Z1124 86),Z4540,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u117 Z1900 117),(R Z5322 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2707,(R (R Z5822 u63 63) u109 109),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z421 65),Z3759,(R Z7133 u46 46),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z4692 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2050,(R Z5461 u91 91),Z2050,Z2050⟩,⟨(R u117 Z2844 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z655,(R Z4002 u78 78),(R Z7407 u46 46),Z655⟩,⟨Z1464,(R (R (R Z4812 u63 63) u78 78) u91 91),Z1464,Z1464⟩,⟨(R Z2237 u111 111),(R Z5558 u63 63),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z2998 u106 106),Z6442,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,(R Z6775 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z4346 u91 91),(R (R Z7717 u64 64) u128 128),(R u4 Z976 4)⟩,⟨Z1761,Z5231,Z1761,Z1761⟩,⟨Z2606,(R (R Z5764 u106 106) u109 109),Z2606,Z2606⟩⟩,⟨⟨Z228,Z3596,(R Z7005 u46 46),Z228⟩,⟨Z1155,(R Z4574 u106 106),Z1155,Z1155⟩,⟨Z1952,Z5369,Z1952,Z1952⟩,⟨(R u53 Z2731 53),(R Z5842 u63 63),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3799,(R (R Z7172 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1317,(R Z4719 u63 63),Z1317,Z1317⟩,⟨Z2068,(R (R Z5484 u91 91) u109 109),Z2068,Z2068⟩,⟨Z2904,Z6182,Z2904,Z2904⟩⟩,⟨⟨(R u79 Z739 79),(R Z4038 u78 78),Z7444,(R u79 Z739 79)⟩,⟨Z1506,(R (R Z4851 u78 78) u109 109),Z1506,Z1506⟩,⟨Z2264,(R Z5576 u63 63),Z2264,Z2264⟩,⟨Z3062,Z6508,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3446,(R (R Z6838 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),Z4393,(R (R Z7762 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1808,(R Z5275 u106 106),Z1808,Z1808⟩,⟨Z2658,(R Z5784 u106 106),Z2658,Z2658⟩⟩,⟨⟨(R u79 Z322 79),Z3675,(R Z7049 u46 46),(R u79 Z322 79)⟩,⟨Z1178,Z4609,Z1178,Z1178⟩,⟨Z1976,(R Z5390 u109 109),Z1976,Z1976⟩,⟨(R u117 Z2750 117),(R Z5859 u63 63),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3840,(R (R Z7264 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1343,(R Z4775 u78 78),Z1343,Z1343⟩,⟨(R u57 Z2102 57),(R Z5503 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2930 121),(R Z6278 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4214 u106 106),(R (R Z7482 u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R (R Z1578 u15 15) u32 32) u63 63),(R Z4869 u78 78),(R (R (R Z1578 u15 15) u32 32) u63 63),(R (R (R Z1578 u15 15) u32 32) u63 63)⟩,⟨Z2388,(R Z5697 u63 63),Z2388,Z2388⟩,⟨Z3102,(R (R Z6566 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3503,(R (R Z6883 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),(R Z4482 u109 109),Z7806,(R u117 Z1069 117)⟩,⟨(R u68 Z1848 68),Z5294,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2681,(R Z5801 u63 63),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z366 68),Z3719,Z7087,(R u68 Z366 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z4663,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R Z2024 u111 111),(R Z5416 u63 63),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z5978,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3878,(R Z7339 u46 46),(R u68 Z590 68)⟩,⟨Z1404,(R Z4794 u78 78),Z1404,Z1404⟩,⟨Z2191,Z5538,Z2191,Z2191⟩,⟨(R u57 Z2947 57),Z6362,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4254 u91 91),Z7568,(R u65 Z849 65)⟩,⟨(R u96 Z1640 96),(R Z4886 u78 78),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u47 Z2461 47),Z5722,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3201,(R (R Z6669 u64 64) u128 128),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z6734,(R u1 Z18 1)⟩,⟨Z940,Z4303,(R Z7674 u46 46),Z940⟩,⟨Z1712,(R Z5207 u63 63),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5747,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z188 1),Z3575,(R (R Z6970 u64 64) u128 128),(R u1 Z188 1)⟩,⟨(R u86 Z1128 86),Z4548,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u117 Z1913 117),Z5331,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2714,(R Z5828 u109 109),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z428 65),Z3775,(R (R Z7144 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1294,Z4698,Z1294,Z1294⟩,⟨Z2054,(R (R Z5468 u91 91) u106 106),Z2054,Z2054⟩,⟨(R u117 Z2848 117),Z6118,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z663,(R (R Z4018 u78 78) u109 109),Z7421,Z663⟩,⟨Z1472,(R Z4819 u78 78),Z1472,Z1472⟩,⟨(R Z2241 u111 111),(R Z5562 u109 109),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3003 57),Z6450,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3415,Z6783,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R Z4357 u91 91),Z7734,(R u4 Z984 4)⟩,⟨Z1765,Z5259,Z1765,Z1765⟩,⟨Z2610,(R Z5769 u106 106),Z2610,Z2610⟩⟩,⟨⟨(R u86 Z264 86),Z3632,Z7010,(R u86 Z264 86)⟩,⟨Z1161,(R Z4581 u106 106),Z1161,Z1161⟩,⟨Z1962,(R (R Z5374 u106 106) u109 109),Z1962,Z1962⟩,⟨(R u117 Z2737 117),(R Z5846 u63 63),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3809,Z7195,(R Z514 u15 15)⟩,⟨Z1327,(R Z4727 u63 63),Z1327,Z1327⟩,⟨Z2073,(R Z5489 u91 91),Z2073,Z2073⟩,⟨(R Z2909 u128 128),Z6206,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4042 u78 78),(R (R Z7452 u64 64) u128 128),(R u79 Z748 79)⟩,⟨(R u96 Z1527 96),(R Z4856 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2275,(R Z5583 u63 63),Z2275,Z2275⟩,⟨(R Z3075 u64 64),(R (R Z6529 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3458,(R (R Z6847 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1023,Z4406,(R (R Z7781 u64 64) u128 128),Z1023⟩,⟨Z1816,Z5280,Z1816,Z1816⟩,⟨Z2663,(R Z5789 u109 109),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z335 4),Z3689,Z7062,(R u4 Z335 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4617 u63 63),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u47 Z1986 47),Z5399,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2754 53),Z5863,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3859,(R (R Z7282 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1352,(R Z4779 u78 78),Z1352,Z1352⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5507 u63 63) u91 91),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2934 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4230,Z7506,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z4873 u78 78),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5707 u63 63),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6597 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3539,Z6902,(R u68 Z163 68)⟩,⟨(R u86 Z1108 86),Z4502,Z7821,(R u86 Z1108 86)⟩,⟨(R u68 Z1857 68),Z5300,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2690,(R Z5810 u63 63),Z2690,Z2690⟩⟩,⟨⟨(R u68 Z373 68),Z3729,(R Z7103 u46 46),(R u68 Z373 68)⟩,⟨Z1235,(R Z4672 u63 63),Z1235,Z1235⟩,⟨(R Z2028 u111 111),(R Z5424 u91 91),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2806,Z6010,Z2806,Z2806⟩⟩,⟨⟨Z605,(R Z3935 u106 106),(R (R Z7352 u64 64) u128 128),Z605⟩,⟨(R Z1419 u32 32),(R (R Z4799 u78 78) u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 Z2202 47),(R Z5542 u106 106),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u57 Z2951 57),Z6379,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z879,Z4266,(R (R Z7596 u64 64) u128 128),Z879⟩,⟨(R u96 Z1649 96),(R Z4890 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2491,(R Z5727 u109 109),Z2491,Z2491⟩,⟨(R Z3208 u128 128),(R (R Z6685 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3260 u111 111) u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u86 Z895 86),(R Z4281 u109 109),(R (R Z7622 u64 64) u128 128),(R u86 Z895 86)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z4896 u78 78),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2502 u111 111),Z5733,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u68 Z168 68),Z3547,Z6934,(R u68 Z168 68)⟩,⟨(R u86 Z1116 86),(R Z4514 u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u86 Z1116 86)⟩,⟨(R u68 Z1864 68),(R Z5309 u63 63),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,(R Z5815 u63 63),Z2699,Z2699⟩⟩,⟨⟨Z387,Z3737,Z7118,Z387⟩,⟨(R u57 Z1251 57),Z4682,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2035,(R (R Z5454 u91 91) u106 106),Z2035,Z2035⟩,⟨(R u53 Z2819 53),Z6050,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z620 u15 15),(R Z3985 u78 78),(R Z7366 u46 46),(R Z620 u15 15)⟩,⟨Z1435,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1435,Z1435⟩,⟨Z2219,(R (R Z5550 u63 63) u106 106),Z2219,Z2219⟩,⟨(R u57 Z2956 57),Z6410,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3359,Z6746,(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R Z4311 u63 63),(R (R Z7687 u64 64) u128 128),(R Z964 u91 91)⟩,⟨Z1734,(R Z5220 u91 91),Z1734,Z1734⟩,⟨Z2582,(R Z5752 u63 63),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z208 65),Z3585,(R (R Z6981 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1135,(R Z4555 u106 106),Z1135,Z1135⟩,⟨Z1937,Z5354,Z1937,Z1937⟩,⟨(R u53 Z2721 53),(R (R Z5834 u63 63) u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z447,Z3784,Z7156,Z447⟩,⟨Z1307,(R Z4706 u63 63),Z1307,Z1307⟩,⟨Z2059,(R Z5476 u91 91),Z2059,Z2059⟩,⟨(R Z2881 u64 64),Z6150,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4028 u78 78),(R Z7430 u46 46),(R Z676 u46 46)⟩,⟨Z1485,(R Z4838 u78 78),Z1485,Z1485⟩,⟨Z2252,Z5568,Z2252,Z2252⟩,⟨(R u121 Z3027 121),Z6486,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,(R Z6802 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4366 u63 63) u91 91),(R (R Z7747 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1790,Z5265,Z1790,Z1790⟩,⟨Z2635,(R Z5774 u106 106),Z2635,Z2635⟩⟩,⟨⟨(R Z302 u15 15),Z3642,(R Z7023 u46 46),(R Z302 u15 15)⟩,⟨Z1167,(R (R Z4588 u63 63) u106 106),Z1167,Z1167⟩,⟨Z1968,Z5383,Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R Z5851 u63 63),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z523,Z3829,(R (R Z7237 u64 64) u128 128),Z523⟩,⟨Z1334,(R Z4732 u63 63),Z1334,Z1334⟩,⟨Z2080,(R Z5494 u91 91),Z2080,Z2080⟩,⟨(R u57 Z2920 57),(R (R Z6229 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4048 u63 63) u78 78),Z7466,(R (R u79 Z757 79) u111 111)⟩,⟨(R u86 Z1535 86),(R (R Z4861 u78 78) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2289 u106 106),(R Z5679 u63 63),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3092,Z6542,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3473,Z6861,(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4416,(R (R Z7790 u64 64) u128 128),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u4 Z1828 4),(R Z5285 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2669,(R Z5794 u109 109),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z346 4),Z3696,Z7071,(R u4 Z346 4)⟩,⟨(R u86 Z1212 86),(R Z4641 u109 109),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2004,Z5404,Z2004,Z2004⟩,⟨(R u53 Z2761 53),(R Z5868 u63 63),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3866,Z7301,(R u68 Z577 68)⟩,⟨Z1365,(R (R Z4784 u78 78) u91 91),Z1365,Z1365⟩,⟨(R Z2157 u46 46),Z5528,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2940 121),(R Z6334 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z811,Z4242,(R (R Z7530 u64 64) u128 128),Z811⟩,⟨(R u79 Z1595 79),(R (R Z4879 u78 78) u109 109),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u47 Z2406 47),(R Z5714 u106 106),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3158,Z6630,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3319,Z6722,(R u1 Z11 1)⟩,⟨Z914,Z4290,(R (R Z7651 u64 64) u128 128),Z914⟩,⟨(R u1 Z1668 1),(R (R Z4900 u63 63) u78 78),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2506 u128 128),(R Z5737 u63 63),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u68 Z172 68),Z3553,Z6957,(R u68 Z172 68)⟩,⟨(R u86 Z1121 86),Z4534,(R (R Z7848 u64 64) u128 128),(R u86 Z1121 86)⟩,⟨(R u53 Z1885 53),(R Z5316 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2704,(R Z5819 u109 109),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z404 1),Z3750,(R (R Z7127 u64 64) u128 128),(R u1 Z404 1)⟩,⟨(R u121 Z1268 121),(R Z4689 u63 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2044,(R Z5458 u91 91),Z2044,Z2044⟩,⟨(R u117 Z2835 117),Z6077,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z3993 u78 78),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1444 u91 91),(R (R Z4809 u78 78) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2230,Z5555,Z2230,Z2230⟩,⟨(R u121 Z2977 121),Z6425,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,Z6764,(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R (R Z4338 u91 91) u109 109),(R (R Z7704 u64 64) u128 128),(R Z969 u91 91)⟩,⟨Z1744,(R Z5227 u109 109),Z1744,Z1744⟩,⟨Z2600,(R (R Z5761 u106 106) u109 109),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z218 65),Z3593,Z6999,(R u65 Z218 65)⟩,⟨Z1146,(R Z4567 u106 106),Z1146,Z1146⟩,⟨(R Z1949 u46 46),Z5364,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2726 53),Z5838,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z464,Z3792,(R (R Z7166 u64 64) u128 128),Z464⟩,⟨Z1313,Z4714,Z1313,Z1313⟩,⟨Z2065,(R (R Z5480 u63 63) u91 91),Z2065,Z2065⟩,⟨Z2895,(R (R Z6165 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u79 Z734 79),(R Z4034 u78 78),(R Z7440 u46 46),(R u79 Z734 79)⟩,⟨Z1498,(R (R Z4848 u63 63) u78 78),Z1498,Z1498⟩,⟨Z2258,Z5573,Z2258,Z2258⟩,⟨(R u121 Z3039 121),(R (R Z6492 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3441,(R (R Z6828 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z4374,(R Z7755 u46 46),(R u68 Z1008 68)⟩,⟨Z1802,(R Z5271 u106 106),Z1802,Z1802⟩,⟨Z2647,(R (R Z5778 u63 63) u106 106),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z315 79),Z3651,(R (R Z7036 u64 64) u128 128),(R u79 Z315 79)⟩,⟨Z1175,Z4601,Z1175,Z1175⟩,⟨Z1973,Z5387,Z1973,Z1973⟩,⟨(R u117 Z2747 117),(R Z5856 u63 63),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,Z3835,(R Z7253 u46 46),Z546⟩,⟨Z1338,(R Z4772 u78 78),Z1338,Z1338⟩,⟨(R u57 Z2086 57),(R (R Z5498 u63 63) u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),Z6266,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z780 u15 15),Z4198,(R (R Z7473 u64 64) u128 128),(R Z780 u15 15)⟩,⟨(R u86 Z1544 86),(R (R Z4866 u78 78) u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2293,Z5689,Z2293,Z2293⟩,⟨(R Z3099 u128 128),(R Z6553 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3495,(R (R Z6877 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R Z4420 u63 63),(R Z7799 u46 46),(R u117 Z1064 117)⟩,⟨(R u4 Z1836 4),(R Z5290 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,Z5798,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z353 4),Z3710,Z7077,(R u4 Z353 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4648 u63 63) u109 109),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2013,(R Z5411 u63 63),Z2013,Z2013⟩,⟨(R u117 (R u86 Z2783 86) 117),Z5958,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3875,(R Z7328 u46 46),(R u68 Z586 68)⟩,⟨Z1397,(R Z4790 u78 78),Z1397,Z1397⟩,⟨(R Z2161 u46 46),(R Z5534 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2944 121),(R (R Z6348 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4250 u63 63),(R (R Z7560 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u96 Z1635 96),(R Z4883 u78 78),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R u47 (R Z2426 u15 15) 47) u63 63),Z5719,(R (R u47 (R Z2426 u15 15) 47) u63 63),(R (R u47 (R Z2426 u15 15) 47) u63 63)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6652 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,Z6731,(R u1 Z15 1)⟩,⟨Z928,Z4298,(R (R Z7666 u64 64) u128 128),Z928⟩,⟨(R u65 Z1698 65),Z5199,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5744,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3569,Z6965,(R u1 Z176 1)⟩,⟨(R u86 Z1125 86),Z4541,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u117 Z1903 117),(R Z5323 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2709,(R Z5823 u109 109),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z422 65),Z3760,Z7135,(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z4693,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2051,(R Z5462 u91 91),Z2051,Z2051⟩,⟨(R u117 Z2845 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z657,(R Z4008 u78 78),Z7411,Z657⟩,⟨Z1469,(R Z4815 u78 78),Z1469,Z1469⟩,⟨(R Z2238 u111 111),(R Z5559 u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2999,(R (R Z6445 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,Z6777,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R Z4349 u91 91),(R (R Z7722 u64 64) u128 128),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),Z5233,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,(R (R Z5765 u106 106) u109 109),Z2607,Z2607⟩⟩,⟨⟨(R Z249 u22 22),Z3608,Z7007,(R Z249 u22 22)⟩,⟨Z1156,(R Z4577 u106 106),Z1156,Z1156⟩,⟨Z1954,Z5370,Z1954,Z1954⟩,⟨(R u53 Z2732 53),Z5843,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3801,(R Z7184 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1322,Z4721,Z1322,Z1322⟩,⟨Z2070,(R (R Z5485 u91 91) u109 109),Z2070,Z2070⟩,⟨(R Z2906 u128 128),Z6184,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4039 u78 78),Z7447,(R u79 Z742 79)⟩,⟨Z1507,(R Z4852 u78 78),Z1507,Z1507⟩,⟨Z2267,(R Z5580 u63 63),Z2267,Z2267⟩,⟨Z3072,Z6514,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3451,Z6839,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z4397,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z1015 68)⟩,⟨Z1813,(R (R Z5276 u63 63) u106 106),Z1813,Z1813⟩,⟨Z2659,(R (R Z5785 u63 63) u106 106),Z2659,Z2659⟩⟩,⟨⟨(R u79 Z327 79),Z3677,(R (R Z7052 u64 64) u128 128),(R u79 Z327 79)⟩,⟨Z1179,Z4611,Z1179,Z1179⟩,⟨Z1977,(R Z5395 u109 109),Z1977,Z1977⟩,⟨(R u117 Z2751 117),Z5860,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3841,(R (R Z7271 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1346,(R (R Z4776 u78 78) u109 109),Z1346,Z1346⟩,⟨Z2105,(R Z5504 u91 91),Z2105,Z2105⟩,⟨(R u121 Z2931 121),(R Z6280 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4218,(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z784 u32 32)⟩,⟨(R u96 Z1581 96),(R Z4870 u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5701 u63 63),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3103 u128 128),(R (R Z6567 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3505,(R Z6897 u46 46),(R u68 Z160 68)⟩,⟨(R u86 Z1103 86),Z4493,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u86 Z1103 86)⟩,⟨(R u68 Z1851 68),Z5295,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2683,(R Z5806 u63 63),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z367 68),Z3725,Z7089,(R u68 Z367 68)⟩,⟨(R u86 Z1224 86),Z4664,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2025 u111 111),(R Z5417 u63 63),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2787 117),Z5986,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3879,(R (R Z7342 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R Z1415 u32 32),(R Z4795 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2194 47),Z5539,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2948 57),Z6370,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4257,(R Z7574 u46 46),(R u65 Z851 65)⟩,⟨(R u96 Z1643 96),(R Z4887 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u47 Z2463 47),Z5723,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R Z3205 u128 128),(R (R Z6670 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,Z6737,(R u65 Z20 65)⟩,⟨Z944,Z4305,Z7676,Z944⟩,⟨Z1720,(R (R Z5212 u91 91) u106 106),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5748,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),Z3577,Z6972,(R u1 Z192 1)⟩,⟨Z1129,(R Z4549 u63 63),Z1129,Z1129⟩,⟨(R Z1919 u109 109),(R Z5332 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2715,(R Z5829 u109 109),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z430 65),Z3776,Z7147,(R u65 Z430 65)⟩,⟨Z1299,Z4701,Z1299,Z1299⟩,⟨Z2055,(R (R Z5469 u91 91) u106 106),Z2055,Z2055⟩,⟨Z2857,Z6126,Z2857,Z2857⟩⟩,⟨⟨Z664,(R Z4021 u78 78),(R (R Z7422 u64 64) u128 128),Z664⟩,⟨Z1473,(R Z4822 u78 78),Z1473,Z1473⟩,⟨Z2242,(R Z5563 u109 109),Z2242,Z2242⟩,⟨(R u57 Z3013 57),Z6454,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3417,Z6784,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z4358 u91 91),Z7735,(R u4 Z986 4)⟩,⟨Z1782,(R Z5260 u109 109),Z1782,Z1782⟩,⟨Z2611,(R Z5770 u106 106),Z2611,Z2611⟩⟩,⟨⟨(R u86 Z270 86),Z3633,Z7014,(R u86 Z270 86)⟩,⟨Z1162,(R Z4582 u106 106),Z1162,Z1162⟩,⟨Z1963,(R Z5375 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2738 117),Z5847,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3823,(R Z7198 u46 46),(R Z515 u15 15)⟩,⟨Z1328,(R Z4728 u63 63),Z1328,Z1328⟩,⟨Z2076,(R Z5490 u91 91),Z2076,Z2076⟩,⟨(R Z2910 u128 128),Z6208,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4044 u78 78),(R Z7457 u46 46),(R (R u79 Z753 79) u111 111)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z4857 u78 78),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2276,(R Z5585 u63 63),Z2276,Z2276⟩,⟨Z3076,(R (R Z6530 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3469,(R Z6852 u46 46),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),Z4409,(R Z7783 u46 46),(R u53 Z1038 53)⟩,⟨Z1818,Z5281,Z1818,Z1818⟩,⟨Z2665,(R Z5790 u109 109),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z339 4),Z3690,(R Z7064 u46 46),(R u4 Z339 4)⟩,⟨(R Z1207 u32 32),(R Z4618 u63 63),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z1988 47),Z5400,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u53 Z2755 53),Z5864,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3860,(R (R Z7286 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1358,(R Z4780 u78 78),Z1358,Z1358⟩,⟨Z2138,(R (R Z5508 u63 63) u91 91),Z2138,Z2138⟩,⟨(R u121 Z2935 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z793 79),Z4233,(R (R Z7511 u64 64) u128 128),(R u79 Z793 79)⟩,⟨(R u96 Z1588 96),(R Z4874 u78 78),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5708 u106 106),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6598 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3540,Z6904,(R u68 Z164 68)⟩,⟨(R u86 Z1110 86),Z4505,(R (R Z7822 u64 64) u128 128),(R u86 Z1110 86)⟩,⟨(R u68 Z1859 68),(R Z5302 u63 63),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,Z5811,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z377 68),Z3730,(R (R Z7106 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),Z4673,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2029 u111 111),(R Z5427 u91 91),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2807 53),(R Z6016 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z607,Z3963,Z7356,Z607⟩,⟨(R Z1420 u32 32),(R (R Z4801 u78 78) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2207 47),(R (R Z5543 u106 106) u109 109),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2952 57),Z6381,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z885 u22 22),Z4270,Z7598,(R Z885 u22 22)⟩,⟨(R u96 Z1653 96),(R Z4891 u78 78),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2493,(R Z5728 u109 109),Z2493,Z2493⟩,⟨Z3209,(R (R Z6686 u64 64) u128 128),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3261 u111 111) u128 128),(R (R Z6710 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u86 Z901 86),(R Z4282 u109 109),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u86 Z901 86)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z4897 u63 63) u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5734,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z169 68),Z3548,Z6940,(R u68 Z169 68)⟩,⟨(R u86 Z1117 86),Z4520,(R (R Z7842 u64 64) u128 128),(R u86 Z1117 86)⟩,⟨Z1871,Z5310,Z1871,Z1871⟩,⟨Z2700,(R Z5816 u63 63),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z389 1),Z3738,Z7122,(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),Z4683,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2036,(R Z5455 u91 91),Z2036,Z2036⟩,⟨(R u53 Z2822 53),Z6052,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z621 u15 15),(R Z3986 u78 78),(R (R Z7369 u64 64) u128 128),(R Z621 u15 15)⟩,⟨Z1436,(R (R Z4806 u78 78) u91 91),Z1436,Z1436⟩,⟨Z2223,(R Z5551 u109 109),Z2223,Z2223⟩,⟨(R u121 Z2973 121),Z6414,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3373,(R (R Z6747 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z966,(R Z4313 u91 91),Z7691,Z966⟩,⟨Z1735,(R (R Z5221 u63 63) u91 91),Z1735,Z1735⟩,⟨Z2583,(R (R Z5753 u106 106) u109 109),Z2583,Z2583⟩⟩,⟨⟨(R u65 Z212 65),Z3586,Z6986,(R u65 Z212 65)⟩,⟨Z1137,(R (R Z4558 u106 106) u109 109),Z1137,Z1137⟩,⟨(R Z1945 u46 46),Z5358,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2722 53),(R Z5835 u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z459,Z3786,(R (R Z7157 u64 64) u128 128),Z459⟩,⟨Z1310,(R Z4707 u63 63),Z1310,Z1310⟩,⟨Z2060,(R Z5477 u91 91),Z2060,Z2060⟩,⟨(R Z2883 u64 64),(R Z6154 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4029 u78 78),(R (R Z7433 u64 64) u128 128),(R Z677 u46 46)⟩,⟨Z1495,(R Z4842 u78 78),Z1495,Z1495⟩,⟨Z2253,Z5569,Z2253,Z2253⟩,⟨(R u121 Z3028 121),(R (R Z6489 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,(R Z6814 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4367 u63 63) u91 91),(R Z7750 u46 46),(R u68 Z1002 68)⟩,⟨Z1793,Z5266,Z1793,Z1793⟩,⟨Z2639,(R Z5775 u106 106),Z2639,Z2639⟩⟩,⟨⟨(R Z303 u15 15),Z3644,(R (R Z7026 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1172,(R Z4590 u109 109),Z1172,Z1172⟩,⟨Z1970,Z5384,Z1970,Z1970⟩,⟨(R u117 Z2743 117),(R Z5852 u63 63),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3830,Z7239,(R u79 Z526 79)⟩,⟨Z1335,(R Z4768 u78 78),Z1335,Z1335⟩,⟨Z2081,(R Z5495 u91 91),Z2081,Z2081⟩,⟨(R u57 Z2921 57),(R (R Z6232 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z758,Z4190,(R (R Z7467 u64 64) u128 128),Z758⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z4863 u78 78) u106 106),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R Z2290 u106 106),(R (R Z5686 u63 63) u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3093,Z6546,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3475,(R Z6865 u46 46),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4417 u63 63),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u4 Z1831 4),(R Z5287 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,(R (R Z5795 u63 63) u109 109),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z347 4),Z3697,Z7072,(R u4 Z347 4)⟩,⟨(R u96 Z1213 96),(R (R Z4645 u63 63) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2007,(R Z5407 u63 63),Z2007,Z2007⟩,⟨(R u117 Z2780 117),(R Z5870 u63 63),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3868,Z7302,(R u68 Z580 68)⟩,⟨Z1367,(R Z4785 u78 78),Z1367,Z1367⟩,⟨(R Z2158 u46 46),(R Z5531 u63 63),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2941 121),(R Z6336 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4246,Z7533,(R u1 Z814 1)⟩,⟨(R u79 Z1599 79),(R (R Z4880 u78 78) u109 109),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u47 Z2412 47),(R (R Z5716 u63 63) u106 106),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6634,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3323,Z6724,(R u1 Z12 1)⟩,⟨Z917,Z4291,(R Z7656 u46 46),Z917⟩,⟨(R u65 Z1689 65),(R Z4901 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5740,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3563,(R (R Z6958 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u86 Z1122 86),Z4536,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u86 Z1122 86)⟩,⟨(R u53 Z1888 53),(R (R Z5319 u91 91) u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2705,(R Z5820 u109 109),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z415 65),Z3756,Z7128,(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z4690 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2046,(R Z5459 u91 91),Z2046,Z2046⟩,⟨(R u117 Z2836 117),Z6078,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z653,(R Z3996 u78 78),(R (R Z7397 u64 64) u128 128),Z653⟩,⟨Z1450,(R (R Z4810 u78 78) u91 91),Z1450,Z1450⟩,⟨Z2235,Z5556,Z2235,Z2235⟩,⟨(R u121 Z2979 121),Z6426,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,Z6767,(R u65 Z30 65)⟩,⟨Z970,(R Z4341 u91 91),(R (R Z7711 u64 64) u128 128),Z970⟩,⟨Z1750,Z5228,Z1750,Z1750⟩,⟨Z2601,(R (R Z5762 u106 106) u109 109),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z219 65),Z3594,(R (R Z7000 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1151,(R Z4569 u106 106),Z1151,Z1151⟩,⟨(R Z1950 u46 46),(R Z5365 u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2728 53),Z5839,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3793,(R Z7168 u46 46),(R Z487 u78 78)⟩,⟨Z1315,(R Z4717 u63 63),Z1315,Z1315⟩,⟨Z2066,(R (R Z5481 u91 91) u109 109),Z2066,Z2066⟩,⟨Z2897,(R (R Z6166 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z736 79),(R Z4036 u78 78),Z7442,(R u79 Z736 79)⟩,⟨Z1499,(R (R Z4849 u78 78) u106 106),Z1499,Z1499⟩,⟨Z2259,Z5574,Z2259,Z2259⟩,⟨Z3052,Z6494,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3443,Z6831,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4382 u106 106),(R (R Z7758 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨Z1803,(R Z5272 u106 106),Z1803,Z1803⟩,⟨Z2648,(R Z5781 u106 106),Z2648,Z2648⟩⟩,⟨⟨(R u79 Z316 79),Z3671,Z7038,(R u79 Z316 79)⟩,⟨Z1176,Z4604,Z1176,Z1176⟩,⟨Z1974,Z5388,Z1974,Z1974⟩,⟨(R u117 Z2748 117),Z5857,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3837,(R (R Z7256 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1339,(R Z4773 u78 78),Z1339,Z1339⟩,⟨(R u57 Z2089 57),(R Z5501 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),Z6270,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4206,Z7477,(R (R Z781 u15 15) u32 32)⟩,⟨Z1553,(R (R (R Z4867 u63 63) u78 78) u106 106),Z1553,Z1553⟩,⟨(R Z2294 u106 106),Z5690,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3100 u128 128),Z6562,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3498,(R Z6879 u46 46),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R Z4474 u106 106),Z7801,(R u117 Z1065 117)⟩,⟨(R u4 Z1837 4),(R (R Z5291 u63 63) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2679,Z5799,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z361 68),Z3712,(R Z7078 u46 46),(R u68 Z361 68)⟩,⟨(R u86 Z1221 86),Z4651,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2016,Z5413,Z2016,Z2016⟩,⟨(R u117 Z2784 117),Z5962,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3876,(R (R Z7331 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1398,(R Z4792 u78 78),Z1398,Z1398⟩,⟨(R Z2162 u46 46),Z5535,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2945 121),Z6350,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4252 u63 63),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R u96 Z1637 96),(R Z4884 u78 78),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,Z5720,Z2454,Z2454⟩,⟨(R Z3183 u46 46),Z6654,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,Z6732,(R u1 Z16 1)⟩,⟨Z935,Z4301,(R Z7669 u46 46),Z935⟩,⟨(R u65 Z1700 65),Z5202,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5745,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3570,(R Z6967 u46 46),(R u1 Z180 1)⟩,⟨(R u86 Z1126 86),Z4544,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u117 Z1907 117),(R (R Z5326 u63 63) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2710,(R Z5825 u109 109),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z424 65),Z3762,(R (R Z7136 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),Z4694,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2052,(R (R Z5463 u63 63) u91 91),Z2052,Z2052⟩,⟨(R u117 Z2846 117),Z6106,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z658,(R Z4014 u78 78),Z7412,Z658⟩,⟨Z1470,(R Z4817 u78 78),Z1470,Z1470⟩,⟨Z2239,(R Z5560 u109 109),Z2239,Z2239⟩,⟨(R u57 Z3001 57),(R (R Z6446 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R (R Z6778 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R Z4350 u91 91),(R (R Z7726 u64 64) u128 128),(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),(R Z5234 u63 63),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2608,(R (R Z5766 u106 106) u109 109),Z2608,Z2608⟩⟩,⟨⟨Z250,Z3613,(R (R Z7008 u64 64) u128 128),Z250⟩,⟨Z1158,(R Z4578 u106 106),Z1158,Z1158⟩,⟨Z1959,Z5371,Z1959,Z1959⟩,⟨(R u53 Z2735 53),Z5844,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3806,Z7190,(R (R Z492 u78 78) u106 106)⟩,⟨Z1325,(R Z4725 u63 63),Z1325,Z1325⟩,⟨Z2071,(R (R Z5486 u91 91) u109 109),Z2071,Z2071⟩,⟨(R Z2907 u128 128),Z6188,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4040 u78 78),Z7448,(R u79 Z743 79)⟩,⟨Z1510,(R Z4854 u78 78),Z1510,Z1510⟩,⟨Z2273,Z5581,Z2273,Z2273⟩,⟨(R Z3073 u64 64),(R Z6520 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3454,Z6843,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),Z4398,(R (R Z7768 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1814,(R Z5277 u109 109),Z1814,Z1814⟩,⟨Z2660,(R (R Z5787 u63 63) u106 106),Z2660,Z2660⟩⟩,⟨⟨Z330,Z3680,Z7053,Z330⟩,⟨Z1180,Z4612,Z1180,Z1180⟩,⟨(R u47 Z1982 47),(R (R Z5396 u63 63) u109 109),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2752 117),(R Z5861 u63 63),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3854,(R Z7274 u46 46),(R u4 Z557 4)⟩,⟨Z1347,(R Z4777 u78 78),Z1347,Z1347⟩,⟨(R u121 Z2123 121),(R (R Z5505 u63 63) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),Z6286,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4220,(R (R Z7488 u64 64) u128 128),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z4871 u78 78),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5704 u63 63),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3104 u128 128),(R (R Z6568 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3506,Z6899,(R u68 Z161 68)⟩,⟨(R u86 Z1104 86),Z4498,(R (R Z7817 u64 64) u128 128),(R u86 Z1104 86)⟩,⟨(R u68 Z1853 68),Z5296,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2684,Z5808,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z371 68),Z3726,(R Z7091 u46 46),(R u68 Z371 68)⟩,⟨(R u96 Z1226 96),Z4665,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2026,(R Z5420 u91 91),Z2026,Z2026⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6002,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z595,Z3881,Z7347,Z595⟩,⟨(R Z1417 u32 32),(R Z4796 u78 78),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u47 Z2196 47),Z5540,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2949 57),Z6374,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z859,Z4258,(R (R Z7577 u64 64) u128 128),Z859⟩,⟨(R u96 Z1644 96),(R (R Z4888 u63 63) u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2472,(R Z5724 u63 63),Z2472,Z2472⟩,⟨(R Z3206 u128 128),(R Z6673 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,Z6738,(R u65 Z21 65)⟩,⟨Z947,Z4306,(R (R Z7677 u64 64) u128 128),Z947⟩,⟨Z1723,(R Z5215 u91 91),Z1723,Z1723⟩,⟨Z2560,(R Z5749 u63 63),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z202 65),Z3579,Z6976,(R u65 Z202 65)⟩,⟨Z1130,(R Z4550 u63 63),Z1130,Z1130⟩,⟨Z1924,Z5333,Z1924,Z1924⟩,⟨Z2716,(R Z5830 u109 109),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z431 65),Z3778,Z7150,(R u65 Z431 65)⟩,⟨Z1300,Z4702,Z1300,Z1300⟩,⟨Z2056,(R (R (R Z5472 u63 63) u91 91) u106 106),Z2056,Z2056⟩,⟨Z2859,Z6130,Z2859,Z2859⟩⟩,⟨⟨Z666,(R Z4023 u78 78),Z7423,Z666⟩,⟨Z1476,(R Z4823 u78 78),Z1476,Z1476⟩,⟨Z2243,(R Z5564 u109 109),Z2243,Z2243⟩,⟨(R u57 Z3014 57),Z6468,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,Z6787,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z4362 u91 91),(R Z7737 u46 46),(R u4 Z987 4)⟩,⟨Z1787,Z5261,Z1787,Z1787⟩,⟨Z2613,(R Z5771 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R Z276 u78 78),Z3637,(R (R Z7015 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1163,(R (R Z4585 u63 63) u106 106),Z1163,Z1163⟩,⟨Z1964,(R Z5376 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2739 117),Z5848,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z517,Z3826,(R (R Z7201 u64 64) u128 128),Z517⟩,⟨Z1329,(R Z4729 u63 63),Z1329,Z1329⟩,⟨Z2077,(R Z5491 u91 91),Z2077,Z2077⟩,⟨(R Z2911 u128 128),Z6210,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4045 u63 63) u78 78),(R (R Z7460 u64 64) u128 128),(R (R u79 Z754 79) u111 111)⟩,⟨(R u96 Z1530 96),(R (R Z4858 u63 63) u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2278,(R Z5586 u63 63),Z2278,Z2278⟩,⟨(R Z3078 u64 64),(R (R Z6532 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3470,(R (R Z6855 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u53 Z1041 53),Z4410,(R (R Z7786 u64 64) u128 128),(R u53 Z1041 53)⟩,⟨(R u4 Z1822 4),Z5282,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,(R Z5791 u109 109),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3691,Z7066,(R u4 Z340 4)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4620 u63 63),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z1990,Z5401,Z1990,Z1990⟩,⟨(R u53 Z2756 53),(R Z5865 u63 63),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3861,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1361,(R Z4781 u78 78),Z1361,Z1361⟩,⟨Z2140,Z5521,Z2140,Z2140⟩,⟨(R u121 Z2936 121),Z6298,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4234,Z7516,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z4875 u63 63) u78 78),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5709 u106 106) u109 109),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6600 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3543,(R (R Z6916 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u86 Z1113 86),(R Z4509 u63 63),(R (R Z7826 u64 64) u128 128),(R u86 Z1113 86)⟩,⟨(R u68 Z1860 68),Z5305,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,Z5812,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z378 68),Z3732,Z7107,(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),Z4674,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,(R Z5428 u91 91),Z2030,Z2030⟩,⟨(R u53 Z2809 53),Z6022,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z609,(R Z3970 u63 63),Z7357,Z609⟩,⟨(R u96 Z1431 96),(R (R Z4802 u78 78) u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u47 Z2208 47),(R Z5545 u106 106),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u57 Z2953 57),Z6394,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4274 u106 106),(R Z7601 u46 46),(R Z887 u22 22)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z4893 u63 63) u78 78),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2495,(R Z5729 u109 109),Z2495,Z2495⟩,⟨Z3255,(R (R Z6688 u64 64) u128 128),Z3255,Z3255⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3263 u111 111),Z6716,(R u1 Z8 1)⟩,⟨(R u86 Z903 86),Z4285,(R (R Z7632 u64 64) u128 128),(R u86 Z903 86)⟩,⟨Z1659,(R Z4898 u78 78),Z1659,Z1659⟩,⟨(R (R Z2504 u111 111) u128 128),Z5735,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z170 68),Z3550,(R (R Z6945 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u86 Z1118 86),Z4530,(R Z7844 u46 46),(R u86 Z1118 86)⟩,⟨(R u53 Z1874 53),(R Z5311 u63 63),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2701,(R Z5817 u109 109),Z2701,Z2701⟩⟩,⟨⟨(R u1 Z392 1),Z3739,Z7123,(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z4685,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2038,(R (R Z5456 u91 91) u109 109),Z2038,Z2038⟩,⟨(R u117 Z2833 117),Z6062,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z637 79),(R Z3988 u78 78),Z7377,(R u79 Z637 79)⟩,⟨(R u96 Z1438 96),(R (R Z4807 u78 78) u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2224,Z5552,Z2224,Z2224⟩,⟨(R u121 Z2974 121),Z6422,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3375,(R Z6760 u46 46),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R Z4314 u91 91),(R Z7693 u46 46),(R Z967 u91 91)⟩,⟨Z1736,Z5224,Z1736,Z1736⟩,⟨Z2585,(R Z5754 u106 106),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z213 65),Z3589,Z6990,(R u65 Z213 65)⟩,⟨Z1141,(R Z4563 u106 106),Z1141,Z1141⟩,⟨(R Z1946 u46 46),(R Z5362 u63 63),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2724 53),(R (R Z5836 u63 63) u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z461,Z3787,(R (R Z7162 u64 64) u128 128),Z461⟩,⟨Z1311,(R Z4708 u63 63),Z1311,Z1311⟩,⟨Z2061,(R Z5478 u91 91),Z2061,Z2061⟩,⟨(R Z2884 u64 64),(R Z6156 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4030 u78 78),Z7438,(R u79 Z732 79)⟩,⟨Z1496,(R Z4843 u78 78),Z1496,Z1496⟩,⟨Z2254,Z5570,Z2254,Z2254⟩,⟨(R u121 Z3036 121),(R (R Z6490 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3428,Z6823,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4368 u63 63) u91 91),(R (R Z7753 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1796,(R Z5267 u63 63),Z1796,Z1796⟩,⟨Z2645,(R Z5776 u106 106),Z2645,Z2645⟩⟩,⟨⟨(R Z306 u15 15),Z3645,(R (R Z7030 u64 64) u128 128),(R Z306 u15 15)⟩,⟨Z1173,Z4595,Z1173,Z1173⟩,⟨Z1971,Z5385,Z1971,Z1971⟩,⟨(R u117 Z2744 117),Z5854,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3831,(R (R Z7247 u64 64) u128 128),(R u79 Z532 79)⟩,⟨Z1336,(R (R Z4769 u78 78) u91 91),Z1336,Z1336⟩,⟨Z2082,(R Z5496 u91 91),Z2082,Z2082⟩,⟨(R u57 Z2922 57),Z6250,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z773,(R Z4194 u91 91),Z7468,Z773⟩,⟨(R u96 Z1539 96),(R (R Z4864 u78 78) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2291 u106 106),Z5687,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3094,Z6549,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3488,(R (R Z6868 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4418 u63 63),(R (R Z7796 u64 64) u128 128),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u4 Z1833 4),(R Z5288 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,Z5796,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z351 4),Z3707,Z7073,(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),(R (R Z4646 u63 63) u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2009,Z5408,Z2009,Z2009⟩,⟨(R u117 Z2781 117),(R Z5871 u63 63),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3873,(R Z7303 u46 46),(R u68 Z581 68)⟩,⟨Z1394,(R Z4787 u78 78),Z1394,Z1394⟩,⟨(R Z2159 u46 46),(R Z5532 u106 106),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2942 121),(R (R Z6345 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4248,Z7550,(R u1 Z817 1)⟩,⟨(R u96 Z1633 96),(R (R Z4881 u78 78) u109 109),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R u47 (R Z2424 u15 15) 47) u63 63),(R Z5717 u109 109),(R (R u47 (R Z2424 u15 15) 47) u63 63),(R (R u47 (R Z2424 u15 15) 47) u63 63)⟩,⟨(R Z3180 u64 64),Z6646,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3331,(R Z6727 u46 46),(R u1 Z13 1)⟩,⟨Z924,Z4293,(R (R Z7659 u64 64) u128 128),Z924⟩,⟨(R u65 Z1692 65),(R (R Z4902 u63 63) u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5742 u63 63),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3564,Z6961,(R u68 Z174 68)⟩,⟨(R u86 Z1123 86),Z4538,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u53 Z1891 53),(R Z5320 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2706,(R Z5821 u109 109),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z418 65),Z3757,Z7131,(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z4691 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,(R Z5460 u91 91),Z2047,Z2047⟩,⟨(R u117 Z2843 117),Z6082,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z654,(R Z4001 u78 78),Z7399,Z654⟩,⟨Z1461,(R (R Z4811 u78 78) u91 91),Z1461,Z1461⟩,⟨(R Z2236 u111 111),Z5557,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2981 121),Z6430,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,Z6769,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R Z4343 u91 91),(R Z7714 u46 46),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),Z5229,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,(R (R Z5763 u106 106) u109 109),Z2602,Z2602⟩⟩,⟨⟨Z225,Z3595,Z7001,Z225⟩,⟨Z1153,(R Z4570 u106 106),Z1153,Z1153⟩,⟨Z1951,Z5366,Z1951,Z1951⟩,⟨(R u53 Z2729 53),Z5840,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3795,(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1316,(R Z4718 u63 63),Z1316,Z1316⟩,⟨Z2067,(R (R Z5483 u91 91) u109 109),Z2067,Z2067⟩,⟨Z2901,(R (R Z6168 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z737 79),(R Z4037 u78 78),(R (R Z7443 u64 64) u128 128),(R u79 Z737 79)⟩,⟨Z1500,(R Z4850 u78 78),Z1500,Z1500⟩,⟨Z2261,Z5575,Z2261,Z2261⟩,⟨Z3060,Z6506,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3445,(R Z6835 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4390 u109 109),(R Z7759 u46 46),(R u68 Z1012 68)⟩,⟨Z1805,(R Z5273 u106 106),Z1805,Z1805⟩,⟨Z2649,(R (R Z5782 u63 63) u106 106),Z2649,Z2649⟩⟩,⟨⟨Z317,Z3674,Z7042,Z317⟩,⟨Z1177,Z4606,Z1177,Z1177⟩,⟨Z1975,(R Z5389 u63 63),Z1975,Z1975⟩,⟨(R u117 Z2749 117),Z5858,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3839,(R Z7261 u46 46),(R u4 Z551 4)⟩,⟨Z1340,(R (R Z4774 u78 78) u106 106),Z1340,Z1340⟩,⟨(R u57 Z2095 57),(R (R Z5502 u63 63) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),Z6274,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4212,(R (R Z7478 u64 64) u128 128),(R (R Z782 u15 15) u32 32)⟩,⟨Z1564,(R (R Z4868 u78 78) u109 109),Z1564,Z1564⟩,⟨(R Z2320 u46 46),(R Z5692 u63 63),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3101 u128 128),(R (R Z6565 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3501,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z4478,(R (R Z7802 u64 64) u128 128),(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),Z5293,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2680,Z5800,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z365 68),Z3713,(R (R Z7081 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z4662,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2022,(R Z5414 u63 63),Z2022,Z2022⟩,⟨(R u117 Z2785 117),Z5974,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3877,Z7337,(R u68 Z589 68)⟩,⟨Z1403,(R Z4793 u78 78),Z1403,Z1403⟩,⟨Z2189,Z5537,Z2189,Z2189⟩,⟨Z2946,Z6358,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z845 65),(R Z4253 u91 91),(R (R Z7566 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u96 Z1638 96),(R Z4885 u78 78),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u47 Z2459 47),Z5721,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6666,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,Z6733,(R u1 Z17 1)⟩,⟨Z938,Z4302,(R (R Z7672 u64 64) u128 128),Z938⟩,⟨Z1706,Z5204,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5746 u63 63),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3574,Z6969,(R u1 Z186 1)⟩,⟨(R u86 Z1127 86),Z4545,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u117 Z1909 117),Z5329,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2713,(R (R Z5827 u63 63) u109 109),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z427 65),Z3763,(R Z7141 u46 46),(R u65 Z427 65)⟩,⟨Z1288,Z4697,Z1288,Z1288⟩,⟨Z2053,(R (R (R Z5465 u91 91) u106 106) u109 109),Z2053,Z2053⟩,⟨(R u117 Z2847 117),Z6114,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z660,(R Z4016 u78 78),(R Z7419 u46 46),Z660⟩,⟨Z1471,(R (R Z4818 u78 78) u109 109),Z1471,Z1471⟩,⟨(R Z2240 u111 111),(R Z5561 u109 109),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3002 57),(R (R Z6448 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3413,Z6781,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z4354 u91 91),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),(R Z5258 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2609,(R (R (R Z5767 u63 63) u106 106) u109 109),Z2609,Z2609⟩⟩,⟨⟨(R Z254 u22 22),Z3620,Z7009,(R Z254 u22 22)⟩,⟨Z1160,(R Z4579 u106 106),Z1160,Z1160⟩,⟨Z1961,(R Z5372 u63 63),Z1961,Z1961⟩,⟨(R u53 Z2736 53),Z5845,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z493,Z3808,Z7191,Z493⟩,⟨Z1326,(R Z4726 u63 63),Z1326,Z1326⟩,⟨Z2072,(R (R (R Z5487 u63 63) u91 91) u109 109),Z2072,Z2072⟩,⟨Z2908,Z6194,Z2908,Z2908⟩⟩,⟨⟨(R u79 Z745 79),(R Z4041 u78 78),(R Z7449 u46 46),(R u79 Z745 79)⟩,⟨Z1519,(R Z4855 u78 78),Z1519,Z1519⟩,⟨Z2274,Z5582,Z2274,Z2274⟩,⟨(R Z3074 u64 64),Z6526,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3455,(R Z6844 u46 46),(R u4 Z143 4)⟩,⟨Z1018,Z4405,(R Z7772 u46 46),Z1018⟩,⟨Z1815,Z5278,Z1815,Z1815⟩,⟨Z2661,(R (R Z5788 u63 63) u106 106),Z2661,Z2661⟩⟩,⟨⟨Z334,Z3684,Z7058,Z334⟩,⟨Z1182,Z4616,Z1182,Z1182⟩,⟨Z1984,Z5398,Z1984,Z1984⟩,⟨Z2753,(R Z5862 u63 63),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z560 4),Z3858,(R (R Z7277 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1349,(R Z4778 u78 78),Z1349,Z1349⟩,⟨(R u121 Z2125 121),(R Z5506 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),(R (R Z6289 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4222 u109 109),(R (R Z7500 u64 64) u128 128),(R u79 Z791 79)⟩,⟨(R u96 Z1583 96),(R Z4872 u78 78),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5706 u63 63),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6594,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3538,(R (R Z6900 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u86 Z1105 86),Z4501,(R Z7819 u46 46),(R u86 Z1105 86)⟩,⟨(R u68 Z1854 68),(R Z5297 u63 63),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2689,Z5809,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z372 68),Z3727,(R (R Z7094 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),(R Z4670 u63 63),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2027 u111 111),(R Z5422 u91 91),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6006,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z599,(R Z3895 u78 78),(R Z7349 u46 46),Z599⟩,⟨Z1418,(R (R Z4798 u63 63) u78 78),Z1418,Z1418⟩,⟨Z2198,(R Z5541 u63 63),Z2198,Z2198⟩,⟨(R u57 Z2950 57),Z6377,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z864,Z4265,(R (R Z7587 u64 64) u128 128),Z864⟩,⟨(R u96 Z1646 96),(R Z4889 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5725 u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3207 u128 128),Z6682,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3355,Z6739,(R u65 Z22 65)⟩,⟨Z950,(R Z4309 u63 63),(R (R Z7681 u64 64) u128 128),Z950⟩,⟨Z1724,(R Z5216 u91 91),Z1724,Z1724⟩,⟨Z2576,Z5750,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z206 65),Z3581,(R Z6978 u46 46),(R u65 Z206 65)⟩,⟨Z1132,(R Z4552 u63 63),Z1132,Z1132⟩,⟨Z1925,Z5336,Z1925,Z1925⟩,⟨Z2717,(R (R Z5831 u63 63) u109 109),Z2717,Z2717⟩⟩,⟨⟨Z436,Z3780,(R (R Z7151 u64 64) u128 128),Z436⟩,⟨Z1302,Z4704,Z1302,Z1302⟩,⟨Z2057,(R (R Z5473 u91 91) u109 109),Z2057,Z2057⟩,⟨Z2878,Z6142,Z2878,Z2878⟩⟩,⟨⟨Z669,(R Z4024 u78 78),Z7427,Z669⟩,⟨Z1479,(R Z4824 u78 78),Z1479,Z1479⟩,⟨Z2245,(R (R Z5565 u63 63) u109 109),Z2245,Z2245⟩,⟨(R u57 Z3015 57),(R Z6478 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,(R Z6789 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z4364 u91 91),(R (R Z7740 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1788,Z5263,Z1788,Z1788⟩,⟨Z2623,(R Z5772 u106 106),Z2623,Z2623⟩⟩,⟨⟨Z281,Z3639,(R Z7018 u46 46),Z281⟩,⟨Z1165,(R (R Z4586 u63 63) u106 106),Z1165,Z1165⟩,⟨Z1965,(R (R Z5381 u63 63) u106 106),Z1965,Z1965⟩,⟨(R u117 Z2740 117),(R Z5849 u63 63),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3827,(R (R Z7226 u64 64) u128 128),(R Z518 u15 15)⟩,⟨Z1330,(R Z4730 u63 63),Z1330,Z1330⟩,⟨Z2078,(R Z5492 u91 91),Z2078,Z2078⟩,⟨(R u57 Z2917 57),Z6214,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R (R Z4046 u63 63) u78 78),Z7461,(R (R u79 Z755 79) u111 111)⟩,⟨(R u86 Z1531 86),(R (R Z4859 u78 78) u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2285,(R (R Z5671 u63 63) u106 106),Z2285,Z2285⟩,⟨Z3086,Z6534,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3471,Z6858,(R u4 Z147 4)⟩,⟨(R u53 Z1043 53),Z4413,(R Z7787 u46 46),(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),Z5283,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,(R Z5792 u109 109),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z341 4),Z3692,(R (R Z7067 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4629 u109 109),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u47 Z1995 47),(R Z5402 u63 63),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2758 53),Z5866,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3862,(R (R Z7292 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1363,(R Z4782 u78 78),Z1363,Z1363⟩,⟨Z2151,(R Z5524 u109 109),Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z6310,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4238,(R (R Z7521 u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R u79 Z1593 79),(R (R Z4876 u78 78) u109 109),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u47 Z2402 47),(R Z5711 u106 106),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6623,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3545,(R Z6928 u46 46),(R u68 Z166 68)⟩,⟨(R u86 Z1114 86),(R Z4510 u63 63),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u86 Z1114 86)⟩,⟨(R u68 Z1862 68),(R Z5306 u63 63),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2697,(R Z5813 u63 63),Z2697,Z2697⟩⟩,⟨⟨(R u68 Z379 68),Z3733,(R Z7114 u46 46),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),Z4678,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2032,(R (R Z5430 u63 63) u91 91),Z2032,Z2032⟩,⟨(R u53 Z2810 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z618,(R Z3982 u78 78),(R Z7358 u46 46),Z618⟩,⟨(R u96 Z1432 96),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2213,(R Z5547 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2954 57),Z6402,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z888,(R Z4275 u106 106),(R (R Z7604 u64 64) u128 128),Z888⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z4894 u78 78),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2498,(R Z5730 u109 109),Z2498,Z2498⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R (R Z6697 u46 46) u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38728 ok38728)
