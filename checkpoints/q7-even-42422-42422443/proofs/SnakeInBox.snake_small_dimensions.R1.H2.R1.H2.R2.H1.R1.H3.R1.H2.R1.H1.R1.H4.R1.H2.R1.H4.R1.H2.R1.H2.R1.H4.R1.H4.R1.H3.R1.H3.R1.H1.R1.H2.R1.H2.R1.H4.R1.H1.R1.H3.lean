import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s36866 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 12617613324) (lf 90117)) (node (lf 125905692565667) (lf 125353251864654) (lf 8560172052492199690288) (lf 125905692565667)) (node (lf 55530505150531) (lf 810743594062610478) (lf 55530505150531) (lf 55530505150531)) (node (lf 1957999) (lf 1135033558256894030) (lf 1957999) (lf 1957999))) (node (node (lf 1646725) (lf 9060139036) (lf 846761402273316884) (lf 1646725)) (node (lf 1417261) (lf 126452897923174) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 98961818304564) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549813) (lf 1022407284762116108) (lf 16980549813) (lf 16980549813))) (node (node (lf 7674638256168252850316) (lf 1135001672419213317) (lf 12617695254) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 102260353220636) (lf 132503030833321) (lf 132503030833321)) (node (lf 14765605018) (lf 6443073590) (lf 14765605018) (lf 14765605018)) (node (lf 3547567) (lf 1022421579755667488) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 8926183478) (lf 114359947362336) (lf 18143888236557)) (node (lf 11511308765289616048152) (lf 810742494550982700) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 62129454227497) (lf 1135009369001033786) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375413) (lf 1044959921408114758) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597573) (lf 3375473) (lf 7969660050658608447502) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 9060483158) (lf 118759604551736) (lf 88859811120685952419553286)) (node (lf 98531217821732469624815622) (lf 95665967775790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454063665) (lf 125352782102614) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476770955) (lf 6442680327) (lf 7010510426915794632724) (lf 11476770955)) (node (lf 130304007577765) (lf 837764092583575580) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 1080962874132234292) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16645021926) (lf 1022421578547707918) (lf 16645021926) (lf 16645021926))) (node (node (lf 10182728842672787832836) (lf 95666437734446) (lf 91269800181786) (lf 10182728842672787832836)) (node (lf 837768498751226002) (lf 8456339484) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 827491) (lf 131948912230454) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 1044959919126413348) (lf 3326223) (lf 3326223))) (node (node (lf 12819112087) (lf 8456159239) (lf 7674674287159932289060) (lf 12819112087)) (node (lf 855787295844221082) (lf 94566456148012) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904835899593) (lf 125351037091916) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440955) (lf 6493893502061884063756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 565253) (lf 3473785) (lf 87970459942926) (lf 565253)) (node (lf 3825541157) (lf 131950321729632) (lf 1044956072446328924) (lf 3825541157)) (node (lf 7047159881) (lf 95663954706478) (lf 7047159881) (lf 7047159881)) (node (lf 1085498367650955440) (lf 1117019159478976608) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 79174300680324) (lf 138547391594524) (lf 7305793440084505690132) (lf 79174300680324)) (node (lf 26941189316623) (lf 95663283355676) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832672917) (lf 1026919677798645812) (lf 14832672917) (lf 14832672917)) (node (lf 1121531563521933496) (lf 1022425976996937748) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825410071) (lf 95666572345390) (lf 118757591285786) (lf 3825410071)) (node (lf 101716973625493) (lf 125351037239324) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705812644005) (lf 1135033558256894006) (lf 134705812644005) (lf 134705812644005)) (node (lf 3391773) (lf 1044959919931719728) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 1035930175722176519) (lf 846773498109362214) (lf 1318945)) (node (lf 69823216705591) (lf 1135001672419475500) (lf 69823216705591) (lf 69823216705591)) (node (lf 811051) (lf 8456503372) (lf 811051) (lf 811051)) (node (lf 3342667) (lf 7010438364923710062604) (lf 3342667) (lf 3342667)))) (node (node (node (lf 139269) (lf 3539327) (lf 990895281644732430) (lf 139269)) (node (lf 1400875) (lf 1117018060839911524) (lf 127556637229126) (lf 1400875)) (node (lf 1663171) (lf 1135002771931267118) (lf 1663171) (lf 1663171)) (node (lf 2023603) (lf 1117018060370149476) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 94563100622853) (lf 7969714098252183502870) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 1116991671687872540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419007622332438) (lf 1080962875072053300) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104597409980) (lf 1022405086678351898) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 14563942553) (lf 1080962874132037637) (lf 101165807632416) (lf 14563942553)) (node (lf 93696104730989123407855654) (lf 1135039055815114780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135805726941351) (lf 102261024473146) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260711) (lf 124809066807384) (lf 3260711) (lf 3260711))) (node (node (lf 11476967587) (lf 125353251864652) (lf 104464745218086) (lf 11476967587)) (node (lf 12685025441) (lf 1080958476085887020) (lf 12685025441) (lf 12685025441)) (node (lf 8389533805) (lf 131948912230478) (lf 8389533805) (lf 8389533805)) (node (lf 3227993) (lf 846766899294666764) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286727) (lf 3457383) (lf 104463000387596) (lf 286727)) (node (lf 125906229469349) (lf 131950321729614) (lf 114361021104176) (lf 125906229469349)) (node (lf 15369543875) (lf 810743596210094126) (lf 15369543875) (lf 15369543875)) (node (lf 7584210991) (lf 131949851967566) (lf 7584210991) (lf 7584210991))) (node (node (lf 1384601) (lf 102263641554972) (lf 84672327663636) (lf 1384601)) (node (lf 26941055082509) (lf 131950321844336) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758518798) (lf 837768491838160948) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2023543) (lf 1022425976460066828) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 810743593928343557) (lf 114359276273686) (lf 1812127763)) (node (lf 16174686377) (lf 1080966172666970140) (lf 16174686377) (lf 16174686377)) (node (lf 68725987057693) (lf 138546787221558) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227913) (lf 1022435873407041568) (lf 3227913) (lf 3227913))) (node (node (lf 51129237069837) (lf 125353251864630) (lf 6789149506826970382372) (lf 51129237069837)) (node (lf 136901614280873) (lf 810742497369554988) (lf 136901614280873) (lf 136901614280873)) (node (lf 108807456308923179341512744) (lf 8855473085556978401338) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522869) (lf 1044959922079203408) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3482023) (lf 7305586271203111387150) (lf 1597575)) (node (lf 127005338427555) (lf 131950321729622) (lf 936853188714823742) (lf 127005338427555)) (node (lf 126457260597382) (lf 837765194645454894) (lf 126457260597382) (lf 126457260597382)) (node (lf 13577312604388730732592) (lf 1117024657037197398) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476885643) (lf 125351036682247) (lf 7969786154746709934100) (lf 11476885643)) (node (lf 130304812884133) (lf 94564442800156) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027391120) (lf 98961818501172) (lf 14027391120) (lf 14027391120)) (node (lf 13872496543863466164312) (lf 1044959917650018318) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12147957909) (lf 95666572099630) (lf 7010591495007622332442) (lf 12147957909)) (node (lf 64325255864341) (lf 126450682937372) (lf 64325255864341) (lf 64325255864341)) (node (lf 1876195) (lf 125351037239350) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 124807187578918) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 102263641702458) (lf 101166076067876) (lf 1564833)) (node (lf 12685107381) (lf 8412553061706957799468) (lf 12685107381) (lf 12685107381)) (node (lf 9150666052579048063176) (lf 138546787237964) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244351) (lf 7969633027961332547596) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1613957) (lf 3391869) (lf 7010510423617259749390) (lf 1613957)) (node (lf 7046897705) (lf 138546787385349) (lf 108864402407486) (lf 7046897705)) (node (lf 15638012103) (lf 1116988373153202222) (lf 15638012103) (lf 15638012103)) (node (lf 958547) (lf 1135039055815114848) (lf 958547) (lf 958547))) (node (node (lf 9961448974183116652550) (lf 8926511132) (lf 8117504222524730900500) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 1080959575597105180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134155184308372) (lf 1135006070466150452) (lf 134155184308372) (lf 134155184308372)) (node (lf 1121530463204868280) (lf 1044959918052671508) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5972893717) (lf 98961147199493) (lf 6493992592248802672672) (lf 5972893717)) (node (lf 6936804533563976614036) (lf 138546787385372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707908163813707907236) (lf 136347898544182) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211553) (lf 1022421581366280248) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164750401552) (lf 1116994971095728186) (lf 96768163708966) (lf 10625756950164750401552)) (node (lf 12819325103) (lf 1026915279751987244) (lf 12819325103) (lf 12819325103)) (node (lf 1941731) (lf 1080990361923141708) (lf 1941731) (lf 1941731)) (node (lf 3490125) (lf 7010456379322219577356) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335889) (lf 138547391594503) (lf 7305793436785970806798) (lf 335889)) (node (lf 3959775267) (lf 125353252077668) (lf 120960775323736) (lf 3959775267)) (node (lf 51132458688525) (lf 1026916381008625710) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389599349) (lf 9298276032309361573990) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436088337) (lf 94564442800133) (lf 7305658333195195957270) (lf 5436088337)) (node (lf 26941189365777) (lf 5100716060) (lf 26941189365777) (lf 26941189365777)) (node (lf 53332287348761) (lf 102259682132022) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884832141422) (lf 1022425977399590938) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 32437539397643) (lf 1135006070465789957) (lf 12617777184) (lf 32437539397643)) (node (lf 1515577) (lf 138546921832476) (lf 1515577) (lf 1515577)) (node (lf 8781695141208057757862) (lf 1135009369000886330) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440941) (lf 127558584074344) (lf 3440941) (lf 3440941))) (node (node (lf 1351717) (lf 136348368306252) (lf 846777896827027504) (lf 1351717)) (node (lf 104466222612640) (lf 8855464070661142249516) (lf 104466222612640) (lf 104466222612640)) (node (lf 7315693645) (lf 125351037239374) (lf 7315693645) (lf 7315693645)) (node (lf 3318163) (lf 6494001588452941152268) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 114358605185036) (lf 548875)) (node (lf 8412526037914533249156) (lf 138546787237893) (lf 855787295641944120) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 95662612332590) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735119) (lf 126450683084886) (lf 8523735119) (lf 8523735119))) (node (node (lf 1138699) (lf 5234720773) (lf 7674566191972782178324) (lf 1138699)) (node (lf 11068532859376786292748) (lf 136347898544133) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62127843434573) (lf 8486340042399976734772) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147447) (lf 1044959917515800588) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 95661135872007) (lf 846764701210902554) (lf 12013707411)) (node (lf 3691421747) (lf 5235114012) (lf 3691421747) (lf 3691421747)) (node (lf 53332555800609) (lf 126450682937398) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178765) (lf 1022408385884373028) (lf 3178765) (lf 3178765))) (node (node (lf 51129237020685) (lf 131950455947318) (lf 91270471270436) (lf 51129237020685)) (node (lf 1531963) (lf 810742499382820908) (lf 1531963) (lf 1531963)) (node (lf 132506789404901) (lf 9150666026733141884986) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522871) (lf 1044959922616074328) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3424627) (lf 7010456380421731205134) (lf 1335443)) (node (lf 1035923583082487942) (lf 138547525812310) (lf 13154877508) (lf 1035923583082487942)) (node (lf 5436416071) (lf 9150422825756193669166) (lf 5436416071) (lf 5436416071)) (node (lf 132507057856721) (lf 136347898544214) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 24740957888523) (lf 131948911755269) (lf 855787293226024980) (lf 24740957888523)) (node (lf 8707709976289488486564) (lf 1116987273641295900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151171) (lf 1116991671688085556) (lf 5839151171) (lf 5839151171)) (node (lf 136905775456473) (lf 1022399588717477908) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256632912558071889926) (lf 1035923580733145134) (lf 972880883940524058) (lf 10256632912558071889926)) (node (lf 11363716797751741415444) (lf 8456355868) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1876069) (lf 138546787385398) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 1022435873809694758) (lf 3211543) (lf 3211543))) (node (node (lf 12819062927) (lf 102261024309253) (lf 12617809956) (lf 12819062927)) (node (lf 139100906021045) (lf 837764097147093036) (lf 139100906021045) (lf 139100906021045)) (node (lf 9150666052579047833768) (lf 136347495612492) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195205) (lf 846758103201513484) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3506557) (lf 846773496498749454) (lf 581639)) (node (lf 15637749927) (lf 8926511200) (lf 120959030493246) (lf 15637749927)) (node (lf 14564335817) (lf 1080959575597432878) (lf 14564335817) (lf 14564335817)) (node (lf 974899) (lf 138546921832544) (lf 974899) (lf 974899))) (node (node (lf 11745239183) (lf 810742494416699397) (lf 127553281785876) (lf 11745239183)) (node (lf 105015240155303) (lf 98959670804508) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106587159) (lf 9150611980239078457396) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 1022418280549646358) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 98961281417223) (lf 7010510433512864399392) (lf 10268893333)) (node (lf 9002857884217955877012) (lf 1117018059967332380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 57731273252903) (lf 102261024456762) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424547) (lf 1022438074040942648) (lf 3424547) (lf 3424547))) (node (node (lf 10625756950164750401552) (lf 102263507894330) (lf 8560118003799113007142) (lf 10625756950164750401552)) (node (lf 12819341497) (lf 1135001672419491884) (lf 12819341497) (lf 12819341497)) (node (lf 1958091) (lf 1135039055815114828) (lf 1958091) (lf 1958091)) (node (lf 3457359) (lf 84671790792716) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1106053) (lf 94567060045852) (lf 108861181181966) (lf 1106053)) (node (lf 12550774955) (lf 1117019159478976517) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 9298239972726016966702) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389566517) (lf 1117024657439916144) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456911) (lf 1026915281966759980) (lf 6789194535126662774806) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 125351036895260) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900403601495359512) (lf 1026922976333217846) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 1022438072027676698) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550627475) (lf 98965107228724) (lf 7674728328156437577760) (lf 12550627475)) (node (lf 66524279136297) (lf 783720898263105580) (lf 66524279136297) (lf 66524279136297)) (node (lf 62129454243941) (lf 1080966172667199546) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408175) (lf 936853182742134846) (lf 3408175) (lf 3408175))) (node (node (lf 55528357437477) (lf 138547525812300) (lf 101166881374256) (lf 55528357437477)) (node (lf 1597507) (lf 9298194935630231552044) (lf 1597507) (lf 1597507)) (node (lf 7315497005) (lf 138546787385422) (lf 7315497005) (lf 7315497005)) (node (lf 3473761) (lf 7010555458514021908492) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 6051198666989325418510) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 8456355845) (lf 104465953177656) (lf 56628540203047)) (node (lf 56630687883331) (lf 1026916379263418414) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175194287) (lf 1035953265466703958) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812062219) (lf 5771591687) (lf 7010501419716539875348) (lf 1812062219)) (node (lf 103915460059301) (lf 138547391611004) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192781) (lf 98961818484788) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 1022401787338113038) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 837765192095219719) (lf 6125057707475405668378) (lf 1220629)) (node (lf 12148170915) (lf 126450682920988) (lf 12148170915) (lf 12148170915)) (node (lf 12986944727638820388896) (lf 8456355894) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162383) (lf 1022421580024102948) (lf 3162383) (lf 3162383))) (node (node (lf 10805797007) (lf 138547391594550) (lf 96768029491236) (lf 10805797007)) (node (lf 11585104749883086422042) (lf 94563771793452) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 132506789404873) (lf 1116994970625966138) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277113) (lf 15571116136) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1089541) (lf 3375481) (lf 6493974567954688507918) (lf 1089541)) (node (lf 3288670247) (lf 125353251864672) (lf 990906279848018000) (lf 3288670247)) (node (lf 5973286981) (lf 95663954690094) (lf 5973286981) (lf 5973286981)) (node (lf 1085498367919587536) (lf 1117018059967332448) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 42334217805837) (lf 136348368306204) (lf 12617678868) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 95661135872028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832836757) (lf 1080962874132316212) (lf 14832836757) (lf 14832836757)) (node (lf 136905641238713) (lf 1022408384810631188) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 83573018345606) (lf 1135002772535476270) (lf 7969849208440028119066) (lf 83573018345606)) (node (lf 103915996995749) (lf 131948912230428) (lf 103915996995749) (lf 103915996995749)) (node (lf 107598678076773038304280612) (lf 1117018059967332406) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 124807187660848) (lf 3326231) (lf 3326231))) (node (node (lf 1237135) (lf 1026922978548154426) (lf 114360215797796) (lf 1237135)) (node (lf 139100905971885) (lf 1026915279751970860) (lf 139100905971885) (lf 139100905971885)) (node (lf 892971) (lf 126450683084876) (lf 892971) (lf 892971)) (node (lf 3260743) (lf 8117234002149041668108) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3408255) (lf 96766553096206) (lf 1630343)) (node (lf 12416589993) (lf 1035953267547095140) (lf 120959433146436) (lf 12416589993)) (node (lf 1663051) (lf 1026916379263762478) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 9150666049822886068324) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 94567060127788) (lf 84672461881366) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 98962489376796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426780905495) (lf 9298194940028278063156) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436586065690716) (lf 1022435872735952918) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10805780629) (lf 1026919680013271092) (lf 7674638256163890004000) (lf 10805780629)) (node (lf 34638441930775) (lf 1117019159478976540) (lf 34638441930775) (lf 34638441930775)) (node (lf 131407277777095) (lf 1116994970222952506) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309861) (lf 124807724630084) (lf 3309861) (lf 3309861))) (node (node (lf 2617548835) (lf 8926183500) (lf 7231979452087373643814) (lf 2617548835)) (node (lf 12819308705) (lf 1116987273641639980) (lf 12819308705) (lf 12819308705)) (node (lf 1663147) (lf 138546921832524) (lf 1663147) (lf 1663147)) (node (lf 3424599) (lf 7674566187574735667212) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646727) (lf 98964972404764) (lf 127552879132686) (lf 1646727)) (node (lf 11745452171) (lf 1135033558861054054) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1135002772065714222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2040053) (lf 1022398488668962828) (lf 2040053) (lf 2040053))) (node (node (lf 14026940557) (lf 1080958476085460997) (lf 7969822184643240591382) (lf 14026940557)) (node (lf 11879702697) (lf 138546787041308) (lf 11879702697) (lf 11879702697)) (node (lf 136354006106264) (lf 1135009369000722486) (lf 136354006106264) (lf 136354006106264)) (node (lf 3260675) (lf 1022408385615937568) (lf 3260675) (lf 3260675))) (node (node (lf 1532059) (lf 9060319286) (lf 8560181050895361425440) (lf 1532059)) (node (lf 11511025036863824265240) (lf 8412499018511429255212) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 62129454243913) (lf 1026922976333529146) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178801) (lf 15235317828) (lf 3178801) (lf 3178801))) (node (node (lf 88255274378863047984037892) (lf 9060401230) (lf 12617908272) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 1080958477025542188) (lf 13356277955) (lf 13356277955)) (node (lf 16980484325) (lf 1117018059967332430) (lf 16980484325) (lf 16980484325)) (node (lf 3391845) (lf 101164465455116) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 7674701295563557027852) (lf 155653)) (node (lf 125906229436579) (lf 126450682937349) (lf 107763951239216) (lf 125906229436579)) (node (lf 55530505183301) (lf 6862999539014284247086) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584211047) (lf 126452293746766) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253521) (lf 102258473926661) (lf 7010456383720266088468) (lf 1253521)) (node (lf 26941055131685) (lf 1135039055815114757) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435743043599) (lf 98962489393204) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007269) (lf 1022408384273760268) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 1135001673023848492) (lf 7674701301061115166742) (lf 1204243)) (node (lf 11879686289) (lf 102261024309276) (lf 11879686289) (lf 11879686289)) (node (lf 1810525) (lf 125351037075510) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 1022424878290599968) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521691) (lf 8926265398) (lf 118757993938976) (lf 51129505521691)) (node (lf 12416622761) (lf 810742496027377708) (lf 12416622761) (lf 12416622761)) (node (lf 66527500738601) (lf 102263037886522) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391797) (lf 15235334214) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138823) (lf 3408241) (lf 81373390077966) (lf 1138823)) (node (lf 96218610196643) (lf 125353251864662) (lf 120958627840056) (lf 96218610196643)) (node (lf 109964519030918) (lf 837765193303277614) (lf 109964519030918) (lf 109964519030918)) (node (lf 13577312605488510992464) (lf 1080990361923141718) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624254603) (lf 9060483100) (lf 7231871355800711905300) (lf 13624254603)) (node (lf 103915728511117) (lf 94563100622876) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901350691461298454544) (lf 1116991671688069172) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2039929) (lf 1022425976594284558) (lf 2039929) (lf 2039929))) (node (node (lf 10182836929063844724740) (lf 95666437799982) (lf 7010555466210603302938) (lf 10182836929063844724740)) (node (lf 1482805) (lf 5772001308) (lf 1482805) (lf 1482805)) (node (lf 843875) (lf 136347495612470) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 15235055652) (lf 3178773) (lf 3178773))) (node (node (lf 1319063) (lf 9060728886) (lf 7969822192339821985828) (lf 1319063)) (node (lf 855787295844155546) (lf 837764093791649836) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136904835899561) (lf 126450682937420) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473723) (lf 6789041407241773760524) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155205) (lf 3187075) (lf 6125057700878335901710) (lf 1155205)) (node (lf 7046766629) (lf 131950455947360) (lf 14765490268) (lf 7046766629)) (node (lf 13490512069) (lf 1026916379263615022) (lf 13490512069) (lf 13490512069)) (node (lf 1085497268139327664) (lf 1135033558256894048) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 94567463469188) (lf 138546786828295) (lf 8560172037099036901396) (lf 94567463469188)) (node (lf 34637904994319) (lf 95663954444316) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443285653) (lf 1035926877187604532) (lf 16443285653) (lf 16443285653)) (node (lf 1121531563521802424) (lf 1022431474555158548) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972893719) (lf 98959670804485) (lf 120956614574106) (lf 5972893719)) (node (lf 134702591025317) (lf 126450683084828) (lf 134702591025317) (lf 134702591025317)) (node (lf 128108474179749) (lf 126452293746742) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473693) (lf 11811971120) (lf 3473693) (lf 3473693))) (node (node (lf 53328528777241) (lf 1080966172666970117) (lf 7010555472807673069606) (lf 53328528777241)) (node (lf 69823216705583) (lf 94566456328236) (lf 69823216705583) (lf 69823216705583)) (node (lf 614443) (lf 1080989262411497548) (lf 614443) (lf 614443)) (node (lf 3375437) (lf 82472767504396) (lf 3375437) (lf 3375437)))) (node (node (node (lf 204805) (lf 95666437472263) (lf 12617629710) (lf 204805)) (node (lf 3154485291) (lf 1117018059967332359) (lf 118761215164496) (lf 3154485291)) (node (lf 1663115) (lf 95665968119854) (lf 1663115) (lf 1663115)) (node (lf 1859763) (lf 1135032458879664228) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 94566926090284) (lf 87970996813846) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 1135006070465789980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777753) (lf 9298276004821570879540) (lf 1777753) (lf 1777753)) (node (lf 139104597278908) (lf 1022418280818081818) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 14564139161) (lf 1080962875541815348) (lf 936852087324147744) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 131949851967516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135805189808295) (lf 1035930175722340410) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309863) (lf 120958896332892) (lf 3309863) (lf 3309863))) (node (node (lf 12013838499) (lf 126450682920965) (lf 114360350015526) (lf 12013838499)) (node (lf 12416589985) (lf 1116987273641721900) (lf 12416589985) (lf 12416589985)) (node (lf 7584194637) (lf 136347495612494) (lf 7584194637) (lf 7584194637)) (node (lf 3277145) (lf 7010501415318493364236) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548871) (lf 3539303) (lf 107761535320076) (lf 548871)) (node (lf 125906229502117) (lf 131950455947342) (lf 118759067680816) (lf 125906229502117)) (node (lf 15369576645) (lf 810743596881182766) (lf 15369576645) (lf 15369576645)) (node (lf 8523735143) (lf 1135043453861691470) (lf 8523735143) (lf 8523735143))) (node (node (lf 1646745) (lf 5100503045) (lf 6789122476433113088020) (lf 1646745)) (node (lf 59926672416781) (lf 131950456062064) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920480632667160590) (lf 837768491972378676) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523817079) (lf 1022431474018287628) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 810743599364210734) (lf 118757322850326) (lf 5570224147)) (node (lf 16174686353) (lf 1116994970222805020) (lf 16174686353) (lf 16174686353)) (node (lf 68725718491165) (lf 8456339510) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260681) (lf 1022438072430329888) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 125351036895239) (lf 846768000416923684) (lf 18143888187405)) (node (lf 16711622825) (lf 8412526040109193527340) (lf 16711622825) (lf 16711622825)) (node (lf 108807751456828358694338600) (lf 9150620990736868098106) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408183) (lf 13959454800) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3506545) (lf 82472901722126) (lf 1204363)) (node (lf 783718705347707014) (lf 138546787303429) (lf 990896384243367998) (lf 783718705347707014)) (node (lf 126457193447558) (lf 8412553062806469427246) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192074449) (lf 1135039055815114838) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13624369291) (lf 125353386082332) (lf 96766955749396) (lf 13624369291)) (node (lf 130303739076749) (lf 1026915279751708700) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107839632) (lf 98962489589812) (lf 16107839632) (lf 16107839632)) (node (lf 13872496543863466164280) (lf 9530269710) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 810731505810817156) (lf 1026916379263352837) (lf 101165404979226) (lf 810731505810817156)) (node (lf 11363716797751741530148) (lf 131948912164892) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1892579) (lf 126450683084854) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 1022421580158320678) (lf 3293461) (lf 3293461))) (node (node (lf 10403111055) (lf 102263507501114) (lf 855787294299766820) (lf 10403111055)) (node (lf 12685107373) (lf 8855274919476792344620) (lf 12685107373) (lf 12685107373)) (node (lf 9150666052579048063144) (lf 8456355916) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3350935) (lf 78074720927756) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122887) (lf 3416479) (lf 7305658328797149446158) (lf 122887)) (node (lf 11342766245) (lf 138547391594592) (lf 8117504245614475083838) (lf 11342766245)) (node (lf 14027399365) (lf 1135002771931119662) (lf 14027399365) (lf 14027399365)) (node (lf 958515) (lf 131949851967584) (lf 958515) (lf 958515))) (node (node (lf 9961593089371192508422) (lf 8455946247) (lf 8560226080294565445652) (lf 9961593089371192508422)) (node (lf 91277957943849737030778894) (lf 1116988373152940060) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134154915709076) (lf 98964503003188) (lf 134154915709076) (lf 134154915709076)) (node (lf 1024123) (lf 15234924564) (lf 1024123) (lf 1024123))) (node (node (lf 3825475609) (lf 98964972601396) (lf 6789140497428692369440) (lf 3825475609)) (node (lf 9002857885867424759972) (lf 8456503324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003056068993060733092) (lf 138546921832502) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244321) (lf 1022425979412856888) (lf 3244321) (lf 3244321))) (node (node (lf 1297089471455658008) (lf 1135009369000722437) (lf 846777896155938854) (lf 1297089471455658008)) (node (lf 1564859) (lf 1035922479140945964) (lf 1564859) (lf 1564859)) (node (lf 1941707) (lf 1135033558256894028) (lf 1941707) (lf 1941707)) (node (lf 3359055) (lf 7674539165976971395084) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598033) (lf 94560953008133) (lf 8560172033800502018062) (lf 598033)) (node (lf 3959775243) (lf 125353386295396) (lf 127558113624156) (lf 3959775243)) (node (lf 51132727140421) (lf 8855473078959908634670) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121131109) (lf 1117019159881777254) (lf 8121131109) (lf 8121131109))) (node (node (lf 5436219409) (lf 94566926254124) (lf 7674593214670058078230) (lf 5436219409)) (node (lf 62125695688749) (lf 5234933788) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769417) (lf 102259816349750) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529086) (lf 936833391532834842) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404224881745549475850) (lf 1135006071070359604) (lf 8117423164328507850784) (lf 10404224881745549475850)) (node (lf 31339772813353) (lf 6641611587432091074604) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076843046387410583718) (lf 102263037739066) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457325) (lf 1859772) (lf 3457325) (lf 3457325))) (node (node (lf 29140078338083) (lf 138546787221509) (lf 7231952435987167510576) (lf 29140078338083)) (node (lf 104466222547104) (lf 9298185928430976794668) (lf 104466222547104) (lf 104466222547104)) (node (lf 7315693613) (lf 126450683084878) (lf 7315693613) (lf 7315693613)) (node (lf 3375457) (lf 846767998806310924) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286739) (lf 3342697) (lf 118756651761676) (lf 286739)) (node (lf 8412526040113556504708) (lf 138547391594574) (lf 936852088934760504) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 95662746550318) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523735087) (lf 131948912312406) (lf 8523735087) (lf 8523735087))) (node (node (lf 1006739467) (lf 5234720775) (lf 87970862596116) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 136348368355448) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412361) (lf 9297996781644673400884) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 15234859020) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 95666571755566) (lf 7010483408616565243930) (lf 10403111059)) (node (lf 3959857203) (lf 5771984924) (lf 3959857203) (lf 3959857203)) (node (lf 53332555735073) (lf 131948912164918) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 1022413883442593828) (lf 3195149) (lf 3195149))) (node (node (lf 10478164980977407000588) (lf 136348368306230) (lf 6789194542823244169252) (lf 10478164980977407000588)) (node (lf 11585104751532957909034) (lf 837764092583657516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904835916005) (lf 9298239979323086733370) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178809) (lf 15235481688) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597587) (lf 3506547) (lf 7969687072256372719630) (lf 1597587)) (node (lf 1035923583015338118) (lf 8456421381) (lf 990900782289879110) (lf 1035923583015338118)) (node (lf 5973286983) (lf 9297996778346138517550) (lf 5973286983) (lf 5973286983)) (node (lf 132507057856689) (lf 138546921832534) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 42333143932939) (lf 131950321729564) (lf 936852086518841364) (lf 42333143932939)) (node (lf 8707655931444491223180) (lf 1135001672419213340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151123) (lf 1135006070466002996) (lf 5839151123) (lf 5839151123)) (node (lf 136905775456441) (lf 1022401787740766228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256777027746147745798) (lf 1035923580867362862) (lf 990895282450038810) (lf 10256777027746147745798)) (node (lf 103916265447603) (lf 6443155484) (lf 103916265447603) (lf 103916265447603)) (node (lf 64328477483077) (lf 8456503350) (lf 64328477483077) (lf 64328477483077)) (node (lf 3227927) (lf 1044959919260631078) (lf 3227927) (lf 3227927))) (node (node (lf 1269903) (lf 102263507648570) (lf 104464611000356) (lf 1269903)) (node (lf 12685058221) (lf 94563235102764) (lf 12685058221) (lf 12685058221)) (node (lf 9150666052578913616040) (lf 138546787303500) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227973) (lf 7010429357724455305228) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171591) (lf 3539325) (lf 7674638246268285353998) (lf 1171591)) (node (lf 11879653541) (lf 8456503303) (lf 127556100358206) (lf 11879653541)) (node (lf 15638077641) (lf 1116988373153267758) (lf 15638077641) (lf 15638077641)) (node (lf 811059) (lf 9150621013826612281444) (lf 811059) (lf 811059))) (node (node (lf 11745222795) (lf 810742499852582956) (lf 6051225692985136201750) (lf 11745222795)) (node (lf 97318524477583) (lf 98961147199516) (lf 97318524477583) (lf 97318524477583)) (node (lf 65426915254343) (lf 1026919679543509044) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088513050675347548) (lf 124807187447830) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805780631) (lf 98965106835508) (lf 7969741125347505913888) (lf 10805780631)) (node (lf 9002857885867424645268) (lf 1135032458745249820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 108203214782563847118798918) (lf 1026922976333365306) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178789) (lf 1044959920468590648) (lf 3178789) (lf 3178789))) (node (node (lf 1319065) (lf 102263642112058) (lf 101166210285606) (lf 1319065)) (node (lf 12819341489) (lf 94566456344620) (lf 12819341489) (lf 12819341489)) (node (lf 1958059) (lf 131949851967564) (lf 1958059) (lf 1958059)) (node (lf 3490127) (lf 6493974566855176880140) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1187975) (lf 95666437472284) (lf 114358739402766) (lf 1187975)) (node (lf 11611234443) (lf 1117019160351539302) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 1080959576537169966) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852564533) (lf 1135039055949430896) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940559) (lf 1035922479140667397) (lf 96767089967126) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 126450682740764) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12691900407449987383320) (lf 1035930175722176566) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162371) (lf 1044959918455324698) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 102263507337270) (lf 7969876233336327274528) (lf 1269907)) (node (lf 66524279136281) (lf 783720898397323308) (lf 66524279136281) (lf 66524279136281)) (node (lf 66527500755045) (lf 1116994970223034426) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440943) (lf 1044959920871243838) (lf 3440943) (lf 3440943))) (node (node (lf 55528894308389) (lf 8926511180) (lf 855787295105073200) (lf 55528894308389)) (node (lf 4765294659) (lf 1035922480751755308) (lf 4765294659) (lf 4765294659)) (node (lf 16175177957) (lf 8456503374) (lf 16175177957) (lf 16175177957)) (node (lf 3490145) (lf 7969786150348663422988) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 6124985643284297842702) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 8926511182) (lf 107764488110136) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 1080959575597170734) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911023) (lf 1080989262411497558) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033287691) (lf 9060401180) (lf 7231862348601457147924) (lf 5033287691)) (node (lf 95119232770189) (lf 138547525828732) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 98962489573428) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986798647) (lf 1022405085873045518) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465171) (lf 95662612267013) (lf 90170288537626) (lf 29139004465171)) (node (lf 12148170899) (lf 131948912148508) (lf 12148170899) (lf 12148170899)) (node (lf 1585320401323098144) (lf 6443155510) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211535) (lf 1022424878559035428) (lf 3211535) (lf 3211535))) (node (node (lf 12819112091) (lf 138547525812278) (lf 846777896021721124) (lf 12819112091)) (node (lf 94905178124557991190806554) (lf 94564442882092) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904835915977) (lf 1135009369135480890) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309881) (lf 5534662810227242549260) (lf 3309881) (lf 3309881)))) (node (node (node (lf 106501) (lf 3408249) (lf 6789122473134578204686) (lf 106501)) (node (lf 3825541159) (lf 125353386082400) (lf 13960183888) (lf 3825541159)) (node (lf 7047028805) (lf 1135002771931103278) (lf 7047028805) (lf 7047028805)) (node (lf 1085498367919587504) (lf 1135032458745249888) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 80999653353768227677749252) (lf 136347495137287) (lf 7969849205141493235732) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 837765192095219740) (lf 1433647) (lf 1433647)) (node (lf 16443449541) (lf 1116991671688151092) (lf 16443449541) (lf 16443449541)) (node (lf 136905641107641) (lf 1022418280415428628) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1253401) (lf 1135002772669693998) (lf 104463939911706) (lf 1253401)) (node (lf 103915996995733) (lf 136347495612444) (lf 103915996995733) (lf 103915996995733)) (node (lf 107598382910851810972958756) (lf 1135032458745249846) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162395) (lf 1022421580829409328) (lf 3162395) (lf 3162395))) (node (node (lf 1564823) (lf 1026922978682372154) (lf 120957285662756) (lf 1564823)) (node (lf 1135011022429913260) (lf 1035922479140929580) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 909411) (lf 131948912312396) (lf 909411) (lf 909411)) (node (lf 3293511) (lf 81373255860236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 204807) (lf 3441023) (lf 7305739393590442262542) (lf 204807)) (node (lf 15637815465) (lf 1035953267681312868) (lf 127556503011396) (lf 15637815465)) (node (lf 5302231115) (lf 1035923578652721198) (lf 5302231115) (lf 5302231115)) (node (lf 2007267) (lf 9298240002412830916708) (lf 2007267) (lf 2007267))) (node (node (lf 2214731791) (lf 837764092583575557) (lf 6125039690877872898070) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 1026919677798285340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419557713788998) (lf 1035926878798266420) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14020088513050675347548) (lf 1022438071759241238) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416393365) (lf 1026919677798285319) (lf 7969786161343779700768) (lf 12416393365)) (node (lf 31339772698647) (lf 1135033558256893980) (lf 31339772698647) (lf 31339772698647)) (node (lf 131407277777063) (lf 1135009369000869946) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326245) (lf 124807858847814) (lf 3326245) (lf 3326245))) (node (node (lf 2885984291) (lf 8926265420) (lf 7305766428382346068006) (lf 2885984291)) (node (lf 12819243169) (lf 1135001672419557420) (lf 12819243169) (lf 12819243169)) (node (lf 1071986468854513834) (lf 6443155534) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3490135) (lf 87970325725196) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1187973) (lf 98965106622492) (lf 5903633724897170210836) (lf 1187973)) (node (lf 12550758563) (lf 1135033558995271782) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 837768490630168628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712114357) (lf 1022399588180606988) (lf 16712114357) (lf 16712114357))) (node (node (lf 11879587985) (lf 1080958477495304236) (lf 101165136543766) (lf 11879587985)) (node (lf 11879702673) (lf 8456159260) (lf 11879702673) (lf 11879702673)) (node (lf 1810635) (lf 102263037575222) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 1022413883174158368) (lf 3416479) (lf 3416479))) (node (node (lf 12550627475) (lf 8926117942) (lf 7969930276531855818784) (lf 12550627475)) (node (lf 11511308765289750364184) (lf 8855220876281263800364) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 62129454243881) (lf 1035930175722487866) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211569) (lf 1022431477910601798) (lf 3211569) (lf 3211569))) (node (node (lf 88255274414891845003001860) (lf 8926265422) (lf 8117423173124600873008) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 9298276000423524368428) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 1135032458745249870) (lf 15906676909) (lf 15906676909)) (node (lf 3424613) (lf 855787292689154060) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 90119) (lf 3408231) (lf 7969849200743446724620) (lf 90119)) (node (lf 99517413531813) (lf 126452763508814) (lf 8560181059691454447664) (lf 99517413531813)) (node (lf 11953832472922519257092) (lf 810743595539005486) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8523751535) (lf 1117024657037197390) (lf 8523751535) (lf 8523751535))) (node (node (lf 1384593) (lf 102263507337244) (lf 7674539170375017906196) (lf 1384593)) (node (lf 26941055131661) (lf 1135039056419192944) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920481182758551622) (lf 1135006070465806388) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16443547829) (lf 1022418279878557708) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 1135001673158066220) (lf 104463671476246) (lf 1543675923)) (node (lf 16174686381) (lf 1026922976333217820) (lf 16174686381) (lf 16174686381)) (node (lf 68725987057741) (lf 126450682921014) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178761) (lf 1022425977802244128) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 9060483126) (lf 120957017227296) (lf 15944730714125)) (node (lf 12416622745) (lf 810742496161595436) (lf 12416622745) (lf 12416622745)) (node (lf 66528037642313) (lf 8486529196882861523002) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424565) (lf 1022435876628267088) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3441009) (lf 6051207674188580175886) (lf 1204359)) (node (lf 127004935774371) (lf 126450683002885) (lf 127555697705016) (lf 127004935774371)) (node (lf 1035937878814244998) (lf 837765193437495342) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13577312605488510992432) (lf 1135033558256894038) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403045515) (lf 125351036682245) (lf 91269397528596) (lf 10403045515)) (node (lf 130304007577741) (lf 94563234840604) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461164236816) (lf 1135006070465986612) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 66528306077785) (lf 1022431474152505358) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182836931263069331460) (lf 95666572017710) (lf 7969786158045244817434) (lf 10182836931263069331460)) (node (lf 31339638579221) (lf 6443089948) (lf 31339638579221) (lf 31339638579221)) (node (lf 811075) (lf 138546787303478) (lf 811075) (lf 811075)) (node (lf 3195157) (lf 1022413883576811558) (lf 3195157) (lf 3195157))) (node (node (lf 12819112079) (lf 102259682131973) (lf 8117396144929766834212) (lf 12819112079)) (node (lf 846779546229620890) (lf 837764094462738476) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136905372803273) (lf 131948912164940) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506491) (lf 7010402336126691033100) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1220741) (lf 3219847) (lf 90169483231246) (lf 1220741)) (node (lf 3825606697) (lf 136348368306272) (lf 15570796648) (lf 3825606697)) (node (lf 14027399367) (lf 1035923578652573742) (lf 14027399367) (lf 14027399367)) (node (lf 974965) (lf 126452293746784) (lf 974965) (lf 974965))) (node (node (lf 94567664820356) (lf 138547525812252) (lf 107762072190996) (lf 94567664820356)) (node (lf 34637770743823) (lf 1026916379263352860) (lf 34637770743823) (lf 34637770743823)) (node (lf 134155184308420) (lf 1080962874132398132) (lf 134155184308420) (lf 134155184308420)) (node (lf 9187586568371679461560) (lf 1022435872601735188) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214797333) (lf 98964972421172) (lf 127553684439066) (lf 2214797333)) (node (lf 103915996881045) (lf 131948912312348) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003074085041039229124) (lf 1135039055815114806) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490077) (lf 15235153968) (lf 3490077) (lf 3490077))) (node (node (lf 53328528777233) (lf 1080966174076698682) (lf 8117360117232259432486) (lf 53328528777233)) (node (lf 69823216672815) (lf 94563771990060) (lf 69823216672815) (lf 69823216672815)) (node (lf 109412288176133264657432618) (lf 1135032458745249868) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391821) (lf 6789095450437302304780) (lf 3391821) (lf 3391821)))) (node (node (node (lf 335877) (lf 9060139013) (lf 8117423154432903200782) (lf 335877)) (node (lf 3959791659) (lf 1135032458745249797) (lf 120960238452816) (lf 3959791659)) (node (lf 51132458688581) (lf 8855464071760653877294) (lf 51132458688581) (lf 51132458688581)) (node (lf 135256306630834) (lf 9298240003512342544486) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 5435957261) (lf 94563234840581) (lf 6125057705276382412822) (lf 5435957261)) (node (lf 1450033) (lf 98964502642716) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 1116991672091082804) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104060407996) (lf 124807187480602) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1269787) (lf 1116991672560844852) (lf 972880884343177248) (lf 1269787)) (node (lf 93696104703966975552176150) (lf 1135043453861691420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076870068535266394310) (lf 1080966172667134010) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375405) (lf 124809335242844) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 126452763508812) (lf 118758396592166) (lf 11476983971)) (node (lf 855787295642878112) (lf 1135001672419639340) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 7584194605) (lf 138546787303502) (lf 7584194605) (lf 7584194605)) (node (lf 3293529) (lf 7231862344203410636812) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 8117504218126684389388) (lf 155659)) (node (lf 6641602578041397330052) (lf 136348368306254) (lf 120958090969136) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 9297969756748374245422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927759) (lf 136347898544206) (lf 7449927759) (lf 7449927759))) (node (node (lf 1646761) (lf 8926101532) (lf 846764700808249364) (lf 1646761)) (node (lf 11068262641749675245580) (lf 1135043454465704056) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 837768492509249588) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 1022435872064864268) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 95661135872005) (lf 120956346138646) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 1135009369000722460) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 2072797) (lf 5772001334) (lf 2072797) (lf 2072797)) (node (lf 3293449) (lf 1044959918857977888) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521685) (lf 126452897726518) (lf 7010510435711887654948) (lf 51129505521685)) (node (lf 16711622809) (lf 8855247897879028072492) (lf 16711622809) (lf 16711622809)) (node (lf 108807751488355205487591464) (lf 9298194943326812946490) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 15235416144) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3539313) (lf 6125012664882062114830) (lf 1335435)) (node (lf 8486285992611741450374) (lf 138547391594582) (lf 1044939579771912254) (lf 8486285992611741450374)) (node (lf 1646665) (lf 8486340039101441851438) (lf 1646665) (lf 1646665)) (node (lf 132507192074417) (lf 131949851967574) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7453250302387237781643) (lf 126450682527749) (lf 7010591491709087449108) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 1035922479140667420) (lf 130304812884109) (lf 130304812884109)) (node (lf 131955422724240) (lf 1035926877187457076) (lf 131955422724240) (lf 131955422724240)) (node (lf 13872496543863466033208) (lf 15234875406) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1237015) (lf 1026916381478387758) (lf 855787293628678170) (lf 1237015)) (node (lf 11363716797751741530132) (lf 136347495546908) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1859779) (lf 131948912312374) (lf 1859779) (lf 1859779)) (node (lf 3326229) (lf 1022425978204897318) (lf 3326229) (lf 3326229))) (node (node (lf 12819062935) (lf 102263641718842) (lf 936852087592583204) (lf 12819062935)) (node (lf 16980091067) (lf 9150422824656682041388) (lf 16980091067) (lf 16980091067)) (node (lf 8855486620552901755048) (lf 6443155532) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 5903624713299868942348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3441021) (lf 8117315068041846112270) (lf 188423)) (node (lf 11879653543) (lf 138547525812320) (lf 114361960628286) (lf 11879653543)) (node (lf 14564270277) (lf 95665967972398) (lf 14564270277) (lf 14564270277)) (node (lf 974947) (lf 1135043453861691488) (lf 974947) (lf 974947))) (node (node (lf 9961593105863866925062) (lf 9060728860) (lf 114359142055956) (lf 9961593105863866925062)) (node (lf 97318524510375) (lf 1135002771930857500) (lf 97318524510375) (lf 97318524510375)) (node (lf 134155184144532) (lf 8486529193584326639668) (lf 134155184144532) (lf 134155184144532)) (node (lf 1040507) (lf 1022405086409916438) (lf 1040507) (lf 1040507))) (node (node (lf 5972959257) (lf 98961281417221) (lf 90170691190816) (lf 5972959257)) (node (lf 9002857885867424759956) (lf 1035953265466703900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003074083391570215076) (lf 102259816497210) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277089) (lf 1022431476971077688) (lf 3277089) (lf 3277089))) (node (node (lf 1297089471455658000) (lf 1135009369605242938) (lf 7010591501604692099110) (lf 1297089471455658000)) (node (lf 1564847) (lf 1080958476085739564) (lf 1564847) (lf 1564847)) (node (lf 1941675) (lf 126452293746764) (lf 1941675) (lf 1941675)) (node (lf 3408207) (lf 7969687071156861091852) (lf 3408207) (lf 3408207)))) (node (node (node (lf 335897) (lf 94566925828124) (lf 107761669537806) (lf 335897)) (node (lf 11745468587) (lf 1080990361923141637) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 9298194936729743179822) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121131061) (lf 1135033558391292006) (lf 8121131061) (lf 8121131061))) (node (node (lf 9731956877) (lf 94567060471852) (lf 8117315072439892623382) (lf 9731956877)) (node (lf 62125695672337) (lf 5771804700) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769369) (lf 102260353220662) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884832141374) (lf 1022431474957811738) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1270030489893355530) (lf 98964502642693) (lf 104464342564896) (lf 1270030489893355530)) (node (lf 31339772813337) (lf 783720896786710572) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076870067985174806694) (lf 102261024538682) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506477) (lf 1540219) (lf 3506477) (lf 3506477))) (node (node (lf 55528357404707) (lf 138547391594572) (lf 8117396151526836600880) (lf 55528357404707)) (node (lf 104465954111648) (lf 1026915281496997932) (lf 104465954111648) (lf 104465954111648)) (node (lf 8389501005) (lf 131948912312398) (lf 8389501005) (lf 8389501005)) (node (lf 3408225) (lf 7010510422517748121612) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 120955675049996) (lf 548883)) (node (lf 8412526040113757855876) (lf 138546787237895) (lf 12617973816) (lf 8412526040113757855876)) (node (lf 47834057990211) (lf 95663283421230) (lf 47834057990211) (lf 47834057990211)) (node (lf 7449731119) (lf 138546787385430) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 9060335644) (lf 6125057704176870785044) (lf 1812045835)) (node (lf 11068532859376786243596) (lf 136347898544135) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62128917192783) (lf 837768495193604148) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800663) (lf 1022398488803180558) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 837765192095219717) (lf 7674566195271317061658) (lf 12013723795)) (node (lf 3959873587) (lf 6443073564) (lf 3959873587) (lf 3959873587)) (node (lf 53332287299617) (lf 136347495546934) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 1022418281489170468) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875768844) (lf 136348502523958) (lf 8117360116132747804708) (lf 10478164982626875768844)) (node (lf 11585104751532957909018) (lf 94563100704812) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108608659625) (lf 1080966173606936634) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211577) (lf 1044959922884509788) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597603) (lf 3539315) (lf 84671925010446) (lf 1597603)) (node (lf 1384489) (lf 8456421383) (lf 13289095238) (lf 1384489)) (node (lf 7047028807) (lf 837765196658720814) (lf 7047028807) (lf 7047028807)) (node (lf 132507057660081) (lf 1035953265466703968) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 42333143965709) (lf 131950455947292) (lf 990895282047385620) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 94566456066076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832836805) (lf 98964502855732) (lf 14832836805) (lf 14832836805)) (node (lf 136905775325369) (lf 1022405086275698708) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84023517546404981246148614) (lf 1080959577006932014) (lf 12617728026) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 125351037157404) (lf 101716973740197) (lf 101716973740197)) (node (lf 57731139018789) (lf 1035953265466703926) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 15235072038) (lf 3277079) (lf 3277079))) (node (node (lf 1564827) (lf 102263641866298) (lf 107763145932836) (lf 1564827)) (node (lf 16980091061) (lf 94563771973676) (lf 16980091061) (lf 16980091061)) (node (lf 909421) (lf 8456421452) (lf 909421) (lf 909421)) (node (lf 3342661) (lf 7231790286609372577804) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3359103) (lf 7969786151448175050766) (lf 1237127)) (node (lf 12416524453) (lf 9060728928) (lf 108864805060676) (lf 12416524453)) (node (lf 15638143177) (lf 1135002771931185198) (lf 15638143177) (lf 15638143177)) (node (lf 679987) (lf 9298194966416557129828) (lf 679987) (lf 679987))) (node (node (lf 783705509597364358) (lf 94561624227845) (lf 6125012669280108625942) (lf 783705509597364358)) (node (lf 131403519221927) (lf 98961281417244) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106488855) (lf 8855473082258443518004) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065756268) (lf 1022425977131155478) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393367) (lf 98962489376773) (lf 91270202834976) (lf 12416393367)) (node (lf 34638441930803) (lf 125352782102556) (lf 34638441930803) (lf 34638441930803)) (node (lf 108203214782563847118798886) (lf 1035930175722324026) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 15235219512) (lf 3195173) (lf 3195173))) (node (node (lf 1319057) (lf 8926117964) (lf 855787294433984550) (lf 1319057)) (node (lf 12819341473) (lf 94564443144236) (lf 12819341473) (lf 12819341473)) (node (lf 1859787) (lf 1135043453861691468) (lf 1859787) (lf 1859787)) (node (lf 3244369) (lf 846764700271378444) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253511) (lf 95666571690012) (lf 118756785979406) (lf 1253511)) (node (lf 11745452195) (lf 1117019159478976519) (lf 11745452195) (lf 11745452195)) (node (lf 100344237589254090412032012) (lf 9298276001523035996206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980582645) (lf 1135043453995942008) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805715085) (lf 1035922481221517356) (lf 846777895082197014) (lf 10805715085)) (node (lf 11879702701) (lf 131948911968284) (lf 11879702701) (lf 11879702701)) (node (lf 16711885001) (lf 1080966172666970166) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 15234973722) (lf 3195139) (lf 3195139))) (node (node (lf 12550627467) (lf 102263641554998) (lf 8560172043696106668064) (lf 12550627467)) (node (lf 66524279119913) (lf 783720898934194220) (lf 66524279119913) (lf 66524279119913)) (node (lf 57731273498697) (lf 1135009369000951866) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457327) (lf 12751495230) (lf 3457327) (lf 3457327))) (node (node (lf 55528894341157) (lf 8456339463) (lf 990895283926433840) (lf 55528894341157)) (node (lf 5570601027) (lf 9150666019036560490540) (lf 5570601027) (lf 5570601027)) (node (lf 16980517101) (lf 1035953265466703950) (lf 16980517101) (lf 16980517101)) (node (lf 3514795) (lf 96766418878476) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 6789068429939049660430) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 8456355847) (lf 8560226100085774745656) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1116988373153005614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957436235950) (lf 1117018059967332438) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9597722763) (lf 6442680325) (lf 90169885884436) (lf 9597722763)) (node (lf 103915728511141) (lf 783720896249823260) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192777) (lf 1026919677798481972) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 1022413881966198798) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 95666437718062) (lf 6789149501329412243482) (lf 29139004497941)) (node (lf 12550824099) (lf 136347495530524) (lf 12550824099) (lf 12550824099)) (node (lf 1585320401323032608) (lf 125351037157430) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244303) (lf 1022431475628900388) (lf 3244303) (lf 3244303))) (node (node (lf 1319067) (lf 8456159237) (lf 7010591500505180471332) (lf 1319067)) (node (lf 103916399648939) (lf 1026915279751790636) (lf 103916399648939) (lf 103916399648939)) (node (lf 136904835915945) (lf 5772001356) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 5903597691702104670220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 172037) (lf 3424633) (lf 7674566188674247294990) (lf 172037)) (node (lf 7046766631) (lf 126450683084805) (lf 990910677894529112) (lf 7046766631)) (node (lf 5973352521) (lf 95665967956014) (lf 5973352521) (lf 5973352521)) (node (lf 8892402629997261095088) (lf 125352782102624) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 81000833945388945089052676) (lf 136348502523932) (lf 8117423157731438084116) (lf 81000833945388945089052676)) (node (lf 26941189349391) (lf 95662612267036) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564237461) (lf 1135006070466068532) (lf 14564237461) (lf 14564237461)) (node (lf 136904835801273) (lf 124807187431444) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1677910037) (lf 95666438127662) (lf 8117504225823265783834) (lf 1677910037)) (node (lf 103916265447589) (lf 138546787303452) (lf 103916265447589) (lf 103916265447589)) (node (lf 107598678076771388835266596) (lf 125352782102582) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195163) (lf 1022425978875985968) (lf 3195163) (lf 3195163))) (node (node (lf 1564815) (lf 1035930175722176517) (lf 127554355527716) (lf 1564815)) (node (lf 1564735) (lf 1080958476085723180) (lf 1564735) (lf 1564735)) (node (lf 909387) (lf 136347495694412) (lf 909387) (lf 909387)) (node (lf 3342663) (lf 5682272791614206427148) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335879) (lf 3473791) (lf 101164599672846) (lf 335879)) (node (lf 15637881001) (lf 1080989263820882020) (lf 8117504250012521594950) (lf 15637881001)) (node (lf 5167996939) (lf 1080959575597514798) (lf 5167996939) (lf 5167996939)) (node (lf 2007219) (lf 1080989263351119972) (lf 2007219) (lf 2007219))) (node (node (lf 3288473615) (lf 837764097616855084) (lf 6789122477532624715798) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 1035926877187244060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419557713788950) (lf 9150666023434607001652) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 139104127525053) (lf 1044959918186889238) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14563877013) (lf 1035926877187244037) (lf 96767761055776) (lf 14563877013)) (node (lf 34638307680279) (lf 126452293746716) (lf 34638307680279) (lf 34638307680279)) (node (lf 135805324288167) (lf 102263037722682) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162407) (lf 114361826566224) (lf 3162407) (lf 3162407))) (node (node (lf 87650737709102135901454371) (lf 6443073543) (lf 7674701309857208188966) (lf 87650737709102135901454371)) (node (lf 12685090993) (lf 94566456410156) (lf 12685090993) (lf 12685090993)) (node (lf 1941613) (lf 125351037157454) (lf 1941613) (lf 1941613)) (node (lf 3178841) (lf 6125057699778824273932) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253509) (lf 3624108037) (lf 6789077440436839301140) (lf 1253509)) (node (lf 12550758539) (lf 126452293746693) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 98961147215924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980549861) (lf 1022401787203895308) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027071633) (lf 1080958477629521964) (lf 855787293360242710) (lf 14027071633)) (node (lf 16174686383) (lf 102259682131996) (lf 16174686383) (lf 16174686383)) (node (lf 1810587) (lf 5235114038) (lf 1810587) (lf 1810587)) (node (lf 3482023) (lf 1022418281220735008) (lf 3482023) (lf 3482023))) (node (node (lf 12550627467) (lf 5234933767) (lf 8117504229121800667168) (lf 12550627467)) (node (lf 94300641405253634983526424) (lf 9297942734051098345516) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66528037642341) (lf 1080966172667281466) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260721) (lf 1022435875957178438) (lf 3260721) (lf 3260721))) (node (node (lf 99517145063587) (lf 9060483150) (lf 104465416306736) (lf 99517145063587)) (node (lf 1017924579749298371) (lf 1116987274044571692) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 16980484269) (lf 125352782102606) (lf 16980484269) (lf 16980484269)) (node (lf 3457381) (lf 936852085981970444) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155655) (lf 3424615) (lf 8117423153333391573004) (lf 155655)) (node (lf 125905692598437) (lf 126452897726542) (lf 108863462883376) (lf 125905692598437)) (node (lf 11953940559313576148996) (lf 810743595673223214) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584211023) (lf 1135039055815114830) (lf 7584211023) (lf 7584211023))) (node (node (lf 1646737) (lf 102258473926663) (lf 8117261028144852451348) (lf 1646737)) (node (lf 24741897609229) (lf 1135039056553410672) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920481182758551566) (lf 98964502659124) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007221) (lf 124807187365900) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 94566926499884) (lf 8117504223624242528278) (lf 1812111379)) (node (lf 132503030833297) (lf 1035930175722176540) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332555702301) (lf 131948912148534) (lf 53332555702301) (lf 53332555702301)) (node (lf 3211529) (lf 1022431475360464928) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069845) (lf 125351036895237) (lf 127554087092256) (lf 51129237069845)) (node (lf 16711622837) (lf 810742496698466348) (lf 16711622837) (lf 16711622837)) (node (lf 66528037642281) (lf 1026922978078392378) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 1022438075651555408) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3457393) (lf 6124994650483552600078) (lf 1335431)) (node (lf 127005338443943) (lf 126452897726550) (lf 882809993186279486) (lf 127005338443943)) (node (lf 1035937878814244998) (lf 837765193974366254) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13577312605488510795824) (lf 126452293746774) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476787339) (lf 125353251864604) (lf 7010555462912068419604) (lf 11476787339)) (node (lf 103915460010125) (lf 94563771711516) (lf 103915460010125) (lf 103915460010125)) (node (lf 16107839688) (lf 98964502839348) (lf 16107839688) (lf 16107839688)) (node (lf 66527500640313) (lf 1022435872199081998) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147925139) (lf 95666437881902) (lf 96767358402586) (lf 12147925139)) (node (lf 31339638464533) (lf 125351037091868) (lf 31339638464533) (lf 31339638464533)) (node (lf 811043) (lf 8456421430) (lf 811043) (lf 811043)) (node (lf 3227925) (lf 1022418281623388198) (lf 3227925) (lf 3227925))) (node (node (lf 1319055) (lf 102263507484730) (lf 8560118002699601379364) (lf 1319055)) (node (lf 855786745484361882) (lf 837764095133827116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136905372803241) (lf 136347495546956) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522875) (lf 7674485122781442850828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1351813) (lf 3375485) (lf 846767998940528654) (lf 1351813)) (node (lf 7046832169) (lf 136348502524000) (lf 8117450202418946539582) (lf 7046832169)) (node (lf 14564270279) (lf 1080959575597367342) (lf 14564270279) (lf 14564270279)) (node (lf 958563) (lf 1117024657037197408) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 8455946245) (lf 108861583835156) (lf 1171471)) (node (lf 34637770711055) (lf 1035923578652311580) (lf 34637770711055) (lf 34637770711055)) (node (lf 120960776175764) (lf 1116991671688233012) (lf 120960776175764) (lf 120960776175764)) (node (lf 1121531562716496056) (lf 1022438071625023508) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3825410069) (lf 837768495663366196) (lf 6125057710773940551712) (lf 3825410069)) (node (lf 134702322458773) (lf 136347495694364) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003074085041039229092) (lf 131949851967542) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178785) (lf 124807187726392) (lf 3178785) (lf 3178785))) (node (node (lf 1297054836503805968) (lf 1080966174210916410) (lf 8560081975002093977638) (lf 1297054836503805968)) (node (lf 1432179320012849198) (lf 94564443078700) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1958125) (lf 125352782102604) (lf 1958125) (lf 1958125)) (node (lf 3457357) (lf 846761401736445964) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204817) (lf 138547525812229) (lf 104463134605326) (lf 204817)) (node (lf 3959808043) (lf 1135032459349426276) (lf 127557308317776) (lf 3959808043)) (node (lf 42336231399437) (lf 9298185929530488422446) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 1080990362862747750) (lf 2007157) (lf 2007157))) (node (node (lf 3288604689) (lf 94566926106668) (lf 846767999477399574) (lf 3288604689)) (node (lf 26941189365801) (lf 102258474139676) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769431) (lf 1135006070600597556) (lf 66526963769431) (lf 66526963769431)) (node (lf 1139544861982818492) (lf 1022421579353014298) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 32437539397651) (lf 1116991671687872519) (lf 990895282852692000) (lf 32437539397651)) (node (lf 93696104730988573316399126) (lf 136347898544156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076870068535266394278) (lf 1116994970222968890) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391789) (lf 120958896529500) (lf 3391789) (lf 3391789))) (node (node (lf 12013854883) (lf 131950321729612) (lf 127554489745446) (lf 12013854883)) (node (lf 104466222612656) (lf 94566456492076) (lf 104466222612656) (lf 104466222612656)) (node (lf 8389501029) (lf 8456421454) (lf 8389501029) (lf 8389501029)) (node (lf 3342681) (lf 90169349013516) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286731) (lf 3260777) (lf 8560226075896518934540) (lf 286731)) (node (lf 8412490009117514285188) (lf 136348502523982) (lf 127555160834096) (lf 8412490009117514285188)) (node (lf 1630279) (lf 810743598894448686) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 138546921832526) (lf 7449927727) (lf 7449927727))) (node (node (lf 7379454317793767374980) (lf 9060319260) (lf 7010483405318030360596) (lf 7379454317793767374980)) (node (lf 11068532859376786292772) (lf 1135043454599921784) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750412365) (lf 837768493180338228) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147479) (lf 1022438071088152588) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 95666437537838) (lf 127553416003606) (lf 10403094675)) (node (lf 1466419) (lf 102263037575196) (lf 1466419) (lf 1466419)) (node (lf 53332555800657) (lf 6443089974) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 15235022880) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521677) (lf 131950321729590) (lf 7305658340891777351716) (lf 51129505521677)) (node (lf 1116994424494424216) (lf 9297969755648862617644) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 108807751488355205353373736) (lf 1035930177333149754) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473719) (lf 1022438076188426328) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3391859) (lf 6789095451536813932558) (lf 1597579)) (node (lf 1035920284480454790) (lf 138546787303431) (lf 12752224318) (lf 1035920284480454790)) (node (lf 4899528773) (lf 8855274920576303972398) (lf 4899528773) (lf 4899528773)) (node (lf 132507191877809) (lf 1135043453861691478) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1155085) (lf 126452897726492) (lf 101165002326036) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1080958476085461020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131955422724240) (lf 1080962874132250676) (lf 131955422724240) (lf 131955422724240)) (node (lf 13872496543862660726840) (lf 9530466318) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 47832447000599) (lf 1035923578652311557) (lf 936852086921494554) (lf 47832447000599)) (node (lf 11363716796102272647188) (lf 138546787237916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1859747) (lf 136347495694390) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 1022431475763118118) (lf 3162391) (lf 3162391))) (node (node (lf 1269911) (lf 102263641784378) (lf 990895283121127460) (lf 1269911)) (node (lf 103916399665325) (lf 9297996777246626889772) (lf 103916399665325) (lf 103916399665325)) (node (lf 9150634525732254580904) (lf 131948912230476) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178821) (lf 6051198665889813790732) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3473789) (lf 91268994875406) (lf 319495)) (node (lf 12416524455) (lf 8456503301) (lf 118760007204926) (lf 12416524455)) (node (lf 15638012101) (lf 95663954772014) (lf 15638012101) (lf 15638012101)) (node (lf 974931) (lf 136347898544224) (lf 974931) (lf 974931))) (node (node (lf 96216999387275) (lf 783720902088310828) (lf 120956211920916) (lf 96216999387275)) (node (lf 97318524510351) (lf 95665967710236) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106587207) (lf 8855464075059188760628) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007675) (lf 1022408384944848918) (lf 1007675) (lf 1007675))) (node (node (lf 5973155865) (lf 98964972617780) (lf 6789149504627947126816) (lf 5973155865)) (node (lf 9002839869819446395028) (lf 1080989262411497500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1892455) (lf 102260353368122) (lf 1892455) (lf 1892455)) (node (lf 3326241) (lf 1022435875017654328) (lf 3326241) (lf 3326241))) (node (node (lf 1297089471455625232) (lf 1135009369739460666) (lf 7674674288259443916838) (lf 1297089471455625232)) (node (lf 12819325103) (lf 1116987273641574444) (lf 12819325103) (lf 12819325103)) (node (lf 1958115) (lf 1117024657037197388) (lf 1958115) (lf 1958115)) (node (lf 3440975) (lf 8117261023746805940236) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760605869320014184452) (lf 94560953008135) (lf 8560181040999756775438) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 1080990363332509798) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140365) (lf 1035923580263383086) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389566565) (lf 9298276037806919712880) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715087) (lf 1026915279751708677) (lf 91269531746326) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 6442893340) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691792317210438467608) (lf 102261024309302) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884832075838) (lf 1022435873004388378) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1270046982567772170) (lf 98964973010996) (lf 7305793446681575456800) (lf 1270046982567772170)) (node (lf 66524279136309) (lf 6862972516317008347180) (lf 66524279136309) (lf 66524279136309)) (node (lf 1908841) (lf 1035930175722405946) (lf 1908841) (lf 1908841)) (node (lf 3522861) (lf 1022425979815510078) (lf 3522861) (lf 3522861))) (node (node (lf 55528894275619) (lf 138546787221511) (lf 8560118009296671146032) (lf 55528894275619)) (node (lf 103366442483872) (lf 8855473077860397006892) (lf 103366442483872) (lf 103366442483872)) (node (lf 8389500973) (lf 136347495694414) (lf 8389500973) (lf 8389500973)) (node (lf 3440993) (lf 91268860657676) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 127552744914956) (lf 548899)) (node (lf 1368103) (lf 138547525812302) (lf 7674701319752812838968) (lf 1368103)) (node (lf 56630151012419) (lf 95663954509870) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175194343) (lf 8456503382) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 5771591685) (lf 6493992585651732906004) (lf 5033271307)) (node (lf 97318390292645) (lf 138546921832453) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 98961281613876) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 1022399588314824718) (lf 8523800631) (lf 8523800631))) (node (node (lf 801725406134829203) (lf 837765197128482862) (lf 87971265249306) (lf 801725406134829203)) (node (lf 12550840499) (lf 125351037075484) (lf 12550840499) (lf 12550840499)) (node (lf 1585320401323098192) (lf 138546787237942) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326221) (lf 124807187562532) (lf 3326221) (lf 3326221))) (node (node (lf 10805797015) (lf 138546787041285) (lf 8560081973902582349860) (lf 10805797015)) (node (lf 11585104751532957843482) (lf 94563234922540) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136905372803303) (lf 9298276008120105762874) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227961) (lf 15235514460) (lf 3227961) (lf 3227961)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 6125039686479826386958) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 9060728918) (lf 972891881338503248) (lf 2751782949)) (node (lf 5436416069) (lf 95662746730542) (lf 5436416069) (lf 5436416069)) (node (lf 132506789224625) (lf 1080989262411497568) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 42334217707533) (lf 136347495137285) (lf 1044938477575929876) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 810743593928343580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443482329) (lf 98962489655348) (lf 16443482329) (lf 16443482329)) (node (lf 136905641238745) (lf 1022407285298987028) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10256777044238889312262) (lf 1135002771930857477) (lf 7674701303260138422298) (lf 10256777044238889312262)) (node (lf 101716973740181) (lf 126450683002908) (lf 101716973740181) (lf 101716973740181)) (node (lf 107598678076773038304280644) (lf 1080989262411497526) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 1022418282294476848) (lf 3293463) (lf 3293463))) (node (node (lf 12819030159) (lf 1026922976333217797) (lf 8560226089090658467876) (lf 12819030159)) (node (lf 16980091053) (lf 94564443062316) (lf 16980091053) (lf 16980091053)) (node (lf 893003) (lf 125351037239372) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 7674512144379207122956) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3383707) (lf 8117360104038119899150) (lf 1368199)) (node (lf 15637749925) (lf 1035953265466703877) (lf 114362363281476) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 95665968037934) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 111830139851395718072385586) (lf 1035953267077333092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 94566925910060) (lf 7010456384819777716246) (lf 1187857)) (node (lf 105015105872015) (lf 98961818288156) (lf 105015105872015) (lf 105015105872015)) (node (lf 47834326425623) (lf 9150620987438333214772) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436586065756252) (lf 1022431474689376278) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14563877015) (lf 1026919677798285317) (lf 6789194540624220913696) (lf 14563877015)) (node (lf 34638441930791) (lf 1080990361923141660) (lf 34638441930791) (lf 34638441930791)) (node (lf 108203214782563297027211302) (lf 1080966172667117626) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 124807321976894) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 9060335692) (lf 12617826342) (lf 1335331)) (node (lf 12819308721) (lf 1080958476085805100) (lf 12819308721) (lf 12819308721)) (node (lf 1859755) (lf 136347898544204) (lf 1859755) (lf 1859755)) (node (lf 3342673) (lf 7010483400919983849484) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384583) (lf 98959536390149) (lf 120955809267726) (lf 1384583)) (node (lf 12550791339) (lf 1135033558256893957) (lf 12550791339) (lf 12550791339)) (node (lf 100344827885064449117683724) (lf 1116988373556199470) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712114405) (lf 1022395190134030348) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879456909) (lf 1035922481355735084) (lf 7674674279463350894614) (lf 11879456909)) (node (lf 132503030849709) (lf 136347495350300) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711884953) (lf 1116994970222805046) (lf 16711884953) (lf 16711884953)) (node (lf 3227907) (lf 1022407286104293408) (lf 3227907) (lf 3227907))) (node (node (lf 1269899) (lf 8926101558) (lf 107762877497376) (lf 1269899)) (node (lf 66524279119897) (lf 783720899605282860) (lf 66524279119897) (lf 66524279119897)) (node (lf 66528037642343) (lf 102263037804602) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522863) (lf 15235268670) (lf 3522863) (lf 3522863))) (node (node (lf 88253503491431971867082756) (lf 9060728908) (lf 1044938479454978096) (lf 88253503491431971867082756)) (node (lf 5033746499) (lf 9298239971626505338924) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 1080989262411497550) (lf 16175177901) (lf 16175177901)) (node (lf 3375461) (lf 7231952416195958210572) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 7010429358823966933006) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 9060728910) (lf 114361557975096) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1135002771930923054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 1135032458745249878) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 8926265372) (lf 6789149498030877360148) (lf 10403029131)) (node (lf 97318390243469) (lf 94561624227868) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 1035926877187440692) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 124807187382286) (lf 16712130791) (lf 16712130791))) (node (node (lf 83417800140907063963435012) (lf 95666571935790) (lf 7010510430214329516058) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 138546787221532) (lf 12550824083) (lf 12550824083)) (node (lf 1585320401054597152) (lf 126450683002934) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260687) (lf 1022435873675477028) (lf 3260687) (lf 3260687))) (node (node (lf 10805764239) (lf 8926511158) (lf 7231952429390097743908) (lf 10805764239)) (node (lf 855787295844221098) (lf 1135001672419295276) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136905372803301) (lf 6443089996) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 6124958620587021942796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 303109) (lf 3449251) (lf 7969714093854136991758) (lf 303109)) (node (lf 3288670245) (lf 126452897726560) (lf 14497054808) (lf 3288670245)) (node (lf 7047094345) (lf 95663283617838) (lf 7047094345) (lf 7047094345)) (node (lf 1085498367919390896) (lf 1080990361923141728) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 774698310208405636) (lf 138546786828293) (lf 104463537258516) (lf 774698310208405636)) (node (lf 34637904994343) (lf 95662746484764) (lf 34637904994343) (lf 34637904994343)) (node (lf 16443449493) (lf 98964502921268) (lf 16443449493) (lf 16443449493)) (node (lf 1121531563521933528) (lf 1022421578950361108) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214797335) (lf 95665967710215) (lf 114359544709146) (lf 2214797335)) (node (lf 103916265447573) (lf 8456421404) (lf 103916265447573) (lf 103916265447573)) (node (lf 130307766132901) (lf 1117019159478976566) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277083) (lf 1022431476434206768) (lf 3277083) (lf 3277083))) (node (node (lf 855771900466610318) (lf 1035930177802911802) (lf 6789194543922755797030) (lf 855771900466610318)) (node (lf 34638576148527) (lf 1116987273641558060) (lf 34638576148527) (lf 34638576148527)) (node (lf 909355) (lf 138546787385420) (lf 909355) (lf 909355)) (node (lf 3244363) (lf 6124994649384040972300) (lf 3244363) (lf 3244363)))) (node (node (node (lf 598023) (lf 3506559) (lf 936852086116188174) (lf 598023)) (node (lf 8560118009301034123428) (lf 1117018059967332357) (lf 114362497499206) (lf 8560118009301034123428)) (node (lf 12175202411205714526218) (lf 1116988373153349678) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023651) (lf 9298276031209849946212) (lf 2023651) (lf 2023651))) (node (node (lf 5435957263) (lf 837764097751072812) (lf 7010483406417541988374) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 1080962874132037660) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419557713690646) (lf 9298239976024551850036) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 139104597410012) (lf 15234940950) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 12416458905) (lf 1035926879268028468) (lf 7969822190140798730272) (lf 12416458905)) (node (lf 34638307581975) (lf 1117024657037197340) (lf 34638307581975) (lf 34638307581975)) (node (lf 128108608413863) (lf 102260353384506) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227943) (lf 124808529936464) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 9060483148) (lf 8117423167627042734118) (lf 11208532131)) (node (lf 12685090977) (lf 1026915279752134700) (lf 12685090977) (lf 12685090977)) (node (lf 7584194661) (lf 126450683002958) (lf 7584194661) (lf 7584194661)) (node (lf 3211609) (lf 6789140486433576091660) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384581) (lf 8925921308) (lf 82473304375316) (lf 1384581)) (node (lf 6862972516324592599178) (lf 126452763705446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523139655) (lf 98961281433652) (lf 44535523139655) (lf 44535523139655)) (node (lf 2072821) (lf 1022405085738827788) (lf 2072821) (lf 2072821))) (node (node (lf 14027202705) (lf 1116987274514333740) (lf 990895282181603350) (lf 14027202705)) (node (lf 11879686313) (lf 102259816349724) (lf 11879686313) (lf 11879686313)) (node (lf 1663131) (lf 5771984950) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 124807187529760) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 9060335670) (lf 8560226086891635212320) (lf 18143888236565)) (node (lf 11511308765289750265880) (lf 783720901618548780) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 62129454227529) (lf 1116994970223116346) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309873) (lf 1022438074980466758) (lf 3309873) (lf 3309873))) (node (node (lf 99517413499043) (lf 125351037091845) (lf 7305793455477668479024) (lf 99517413499043)) (node (lf 1613893) (lf 1135001672554086444) (lf 1613893) (lf 1613893)) (node (lf 1135039063399366828) (lf 1080990361923141710) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3506533) (lf 990895281510514700) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p36866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19dc2cf8544a7ab0e1c1a753d390521ff2384c8370e1201ba3a7c7d703921eac3a753d189461f563ea806ea79f1fec41f884ca79b055404753cba7564ea436147dd8fba1cbe421872ea753057c9d4482f909620bc32b53c983924ed69da8732a78f1f7c392c8450e494f169d78706a7871d2c0e853c1820a04ca974c1c70e274ba438953bf878a30ca9d2ccf9274a352a9dec6930d36352a642c313062a32129ddc83f0f194ee63398831907e20c432b478390961e0a3f0c8370fc14ede3a3871990861c629dac8370e954ece9c087a2a7630efc6a553af908a1c4a9d6c3151a614eae0b093a981f6023a9d3c3c1274b0f0c60f53a3947228ec047478ba51a1e2a9d0c4f30e1701bc38587e28fab1c2441b87d4a73f0f7431d539d80a60b8a9cdc71d0eaf20dc3ab4a6b94d229ac047539987ba1b029cbc0f3011d4e560b1808ea7270c2c184808ea7230bdc9c7c61905bd4e3636783c10fe54c6e132826903ed1f6641f87d8902b1714311931b10294e2e92b853523714d8630384910b8a4d8424253898fea1f4a9c3c16304b24e1607f808ea7071eb43d3538190522022985c5c526161e8a984c6cf07824c229bfc8550f3a1bae36686eb0ca20e4a9bed107108d4dee42587eca6f3211c3e5c8570f954c36291930ca6ef1a4c30586e8a6eb175428053738836154a9b8c5f50dc14dbe28385f101724aea9b6c67f0dc54dae227808ea6634d8c1d28501063a4cc2954c6e30dca197495453698e8e1cee421873aa6cf1d349b2c70b00dd4d8e2ec85008f2f20dc3cb5361902e212c3e647e58fca1e6e3f4879a8e071c0c3b2535f8c0a1ba29aec6190c7d206640c85c4a6b7172c37246fb8df621229acc4910c4d4d5e13b83c907454d5613b85daa68f4d1c3ec53538cba13229a8c4e309911bbe36686eea69f184437744ab89561f2a3f9c6970dd91bfe37f87f2a5e301bc9788380a69b18149a5c6970dd14cfe2f7933f0dd14d2630986cd0d2e0f143755347907e216a369c6cd0da64d1693e93438d9a1a4c30586eaa683148c2ab533fa4fa1b6299ec2510496151a99dc52b0a5e08b299cc703102a171299bc6db266b1714423885710294cce17e83eaa6630c7c2318461006d4cbe988885aa65b14b42978036a6571254926532987960e9a993c6950dd11f1e41487c6a64b05e41d153238bca124422d80b908f14c86312931f9092212c411531da4e6208298dc85710414c6630293178d9a1baa98ac5290cfa17e42a3531385d6189a93ed2fb10a91e7e291927c8eef1c0c42386d48dfb148c3cf87a30df61bf43b8880510320b2c2ab84830b891c0638087768ee71dcc988c83f100d4c3e13182eb059149ee93d85c4a61b106c2ab52f98de24be4164530b90522062984c31507250af62dc85c30c4e0af4243530784ce0c541cd53058bc24c0e36586d4a60319fc97fc50d0dbd1ba636686e8a5fb215442b87c2a5f7215c423477590521dd297cc7751052217297bc22b0c3608ba97ac0570456186c96252f386fe01bc978c7990e17207c38552ef87f210922adc0570ab60b5411652ed808e092c0ef821086930d2432e8352817f010c15180bea5d71c94974c8450e914b9e07081c6a5cb044433252e3862e0e7a8bfc441087a45fa970c04502b6023a96fc55f0892109a8bcc1df041d45d6126824b056145be8b79179085e45d28b7c435087645ba1fdc3fb08454b760b1845525b1109e02b8426a5b7091c1219148a5b3015c127808ea5af043c09552d5848a0de2969c10f02b604aa213c22f006a109a968c0590892023a967d1870c424602966c2a725914b2e087834102554b2602180be8eab21143aa52c780ae4b1a962c24b00ae077c11742d185a24b12963c22f003e023a962c057049a08c23dbc8430f6d4b0e2fc867d0dc14b061c5838d011d4afe229808ea57b05e4957c3cb255d4ae694485c308f54ace3e485c50dfe206a94dc17302ee00da883c8570f3937266e48e669c471b3418a8697073637fe94786ea9b932d5c9598dff0c222d5c6e484a70a0e123c22d81af09fa4a6c883885510ba388c38186fd0fd61f4428b84d509094ade94a85168957215c3f544a7894e021c25552b3a56e4acc381885525354ade2838dc8a5671b3442392b31cca4adc95a8bef0f864ae43668847256639942868500a577123c22d8478a57311646e48dff0be202e42478478a56f1b3442392b30cfe399295ac5fd25494ace28486d90bda3722914d2271ff611b491452b1891e1472957c27107560e8a944c5f125114ab636683c30c26099c377928f072d4a1629086730bd64a12955c3ad07961b84954c5cd073d4a9e2fe867f254b0edc37052a3862e0d42950c0c7037d4a7e2948544a53b1ccc41b871ca5371b347118dff0d2a18443745299870e0d3294bc44d0d7d4a5693987eaa527140c28052918ce217bc36a528b8d9a4a42940c6cd25161c0c42392810f3e1bec42c92918dda1bbc32285b50da94a061ca864b25014a3e42c928d90961e7a945c6cd0f3a21541ca86510dd94a2605c8292a50f0c4c1c9528583ea14f2941c48f0a2d4a061cb85b90da916c622785b0a4ff1b34309826324fb1bac2e2885924f7212c40b52798cd217b436a5277862a0e6293ac31d045d49ce42b8854a4e319fc373526f8dfe217a936c3fb085516ae22d841b090916a62d4808d0b55) (ReplayFast.packedGroup 6 0x27ca9f5c1f5223a011c9f589bea80f01c403f801f045644741de81970d9601249eb9407125a26e44788a59250e0c1429182190d36183c3d193d9105215bc4048554a80f0c4433883bd032e1b2c02180470bce501c4678917060a0acc130887307261e7442b88470db6142c48e540780e201fc00f822b223a0ef4a02c1970086011c2ab879f060a0acc13086130bce19c436a91d8a7ff08642aa51d9937e26cc44285090da5473618282b8a387184c36ac6cb0da9428e0a392f28e071c0c3ce4773832e1dca3cfc6710d9601249eb88cf11ba23c494385e70eed1dce4a283bd0d9601249eb867112e6262448792870bce1e7442b884710fe1b6c28589768aaf01249eb8a69120e0c149ec922d0ade1e7c53f4197832e19ec18b8dfe832f01c403f801f04564474023804327e601249eb83cb214601c403f801f0456010c02380490aae065c34b91c3121625644af861304c60f14290821923b246347f68535051215543b982c8a38701c403f801f04560114021804727fe24b452c83c5043246348ea8fed21420a2419391c307ba47329ffc5ef03ea0c44338807100fe007c11580470f1a4ffc195835723214ffe365804500921e243d6885322331b6c281886d8cf213320cbc0450086011c49e896f14d229fc0fa8219231a462c84a8fdd119206140c59119228e065c1ef90e506b246222abc6cb008a010c02388cf120e234c47888f50c260f1434b86710bce08648c68fed2142155c36d819110d9428e023804327e626244a2890f11ae179c0fa826321460a3c487807100fe007c11580470f1a0afc8c850a38d961dbc3d6885325211e3602391b28f0314843fb87810a720cac2b783690d81155e1888521109e2134414883f10121e342ab855506c2103c2b78535064e428a9fdc66f27ef179c981511d8a5644729f9c30504e20aca9f2c5210fee1d9429c828f0ade0b9431d476b90521daa9f0c1851dc11b5e36586d6a50f099c943511d8b2e1a7c97c509fa23a427c0bf914ea7ab48b410b82e505914dfe8498fdb030a445a97dc1f5236148b62cb86170c75489e0fa91988dab1b5497d937ea33b467491647d190521f428cec535244d434e8698fd5030a4442869c17f03163f1a3cfc5e70a4219c436589d10f3e24f4133831307261e7442b87f7108e14dc36d846513e51dde3bb879c8f3f274449e826706260e4c307930a86a701249eb8a670a421e7c2b7859714f20d4c32d86630bae173c6ff896b0ce64f949f682fd12062a642f581f50d26182c29c87f710ae1e7440193f70aaa085c16d4dff808a011c9ea43538f3e165c53c856f00924f5c533807d00f60114021804700fe02049f993e10c324fb448182fd153237fc9fd896b0cf60e1c1a98999258e0ea41ea82e1139a23041e0918d21323f8c8ce818506b606640cf90d2a7f7182c34986cd0bd6148433985390fee1fec3fe8857107e20a43ce88030ed21e1c9fb8555042e0b6c1308277139a0c4c9ff4dff94f22a6430586930d9a01f403d8045008e01fc04093fb03ea25ac1c3834913324b1c1d482db139a098498483c11bfd500e3d688610de14f869f9879f0b2e29e42b7804927ae299c290804500e2007c023807f127208b430793e113321a6c10c85551006215c3fb94030cf60e1c1a4834f062e0f544e683bf2319500e2b7804927ae299c29080450086007400f804712d619cc29c85eb12060c141598679099609c43589401864219929ffc39905260cbc0c288c0a7c31e7c2cb93e114f14ff63678267077e0e4a9fdc3d9008a010c02383db07aa0ae41a4890303ea25aa9fcc86126854fce3cf859714f215bc02493d714ce14849f2861927da240c2f582fd15321a4c30593f312d619cc0fa85390fee1ff442b88290f3a200c3c38555042e4fdc1f682db06d209dc1958c8513994fde1e48999139a4fd61329308a7e70e1c1e683eca7e30cac9f7c7fd10521e1a9f6c043008e0bdc13682b2a7cb4f9403f80710f3e165c00f822d127229e4023899927d708648c853e9851e4f9e3fd883f0ed14f963cf859714f224e49f0c60f0ade01249eb8a670a42011402393e512d619ec1c38349069e26641d983a9061e1a6c10c8903139a155413186cf077e4f829f2c79f0b2e29e4307856f00924f5c53385210086011c0fa8903060a0acc1308271139a1b3c18989990d3608641df93e38aaa4f869d98392a7bf174c31f53dd8eea1e8a9e2c1f51e2d1e7e3cf80471e461e7c02493d714ce3de429a8f98a18708dc79950c1a78a01ba851c0450092428c860855121854f6e42b879d07254f6602180470c76174c159448384c617ac0fa8482a5f3185c2b3479f95321e7c5095043808a012426584cd09c6140c28b479f8f3e3fae30c82fd0c751e7e30889390f3e266434b830527b11e7e02493d714ce01c400f807f12061e7c53c869f0c2e08ac2b3479f8bd6006c038807b01aa24e400f807f0a9e08b43cf899901020084038854f084a1a4c13186110d9a010c02383c50432120c97c82891fd51e7e03f8071003e153c11680810042109434985eb1272098c00d807b01aa1844366804713320f1410c84830dfa07d4984896b07522732241c6930c221b341e282192086463c241879ea7af14a49eb53d98086011c15c83b312d60acc366826104e227341e186f1062621649468392900f201c41f87cea7af)) (q (ReplayFast.packedGroup 6 0x20423bfc7e90efd1d8e3f487628eb31fa43ac46f5908a1bd23d8c8450f611cf6422873c8de7210c379475d90861d7232bc8350cad1d4641986568b8b20742e2470f9036171222fc7c108bd1c363df845e83bb1d440ee406f8e1e01ba383c70d00dd1c16383806e8df31c1403740198df2006237bc6f700311bd637a80188f4f1e9c3d6940590c24c5a9a7c6cd269d0e4e367839287371b3c1cd43958d9e0e521ccc6cf07311b6e36586da8db31b2c36c52798d9649e229cc5210a7114ee290853a8a7b148429e48558a5a21526ffc67b1bfd4be629592f8a72309b49c8455b849a156a97ac24b25e94bde02b92f6817f03dc05f533d8a524cf2977c05925dd500e3089326a4db016493643fb80b20fea8bcc24b22f14b4e02292d2a5bf094496f52d7808a4b5a115c057045508b602b822c845f015c117423380ae08ca215c0590855109602c842488470164211442980b210a2118c0570461083e023820ea4eb015c93a40c38086030a060c04301810ff629683fc8257011409540d580a603522b6c52b0ad904e602a8138818b010c06245478a52151a2a5c5290a9515ae295856a8ad314ac2b445678a56159a2b2c52b0ac90836023820c842b011c10a4211808e0842109c04704251036024840ca5231b2c94845498a5215222a6c5290a991e76023879ca7af17cc9eb53ed8bee4fb299dc05726751bce3798018a7ff19e436053f9a41e482c35391f0a7ef199408b926ea7d745a491d8515247d49be2eb85d5015a4cb23e9c60b0aa91bc63668611090e1bc493787d2a7cb196c32f86bea7c7014c02b82dca7b70c44366867303ea0caca018788a7b319dc2cf86bea68b17ac0fa828ea52f14bc2eb82110565476629085231ca945ae22d848f090d42f633c84f70d853f3e34986951c4926fe83382c123c1151633b92970a891b2689381811fe91b1e36386590d91257e80390bd031645aa42ac447089a0ff2424c17f03163f3a3fec6790cc91e7603b80270421120e7eb908f032245aa1a9c67909ea1afa0cbc387069101c6040807f00f601f40388feb0b2e065c9f6835300924f5c3fe867b070e37fc18784830f3a26e44c48a5914d2205e13283c1261220263d387ad27f11e762f7807b00fe01f404092c705fa1864337880904ca1e723bbc6cb0eed1e7636588490db6211c42b879d07260ef440b4849808a012488c48098bde020403f807b00fa065c17e861913a2202440bc2e1034e0fb2404c3bd23b1120e02493d711ea2374478890711ae19bc24147fd810201fc03d807d00e23fac2cb819706a601249eb88090bde1ff44dc89591312296453482650ce20f049a247fd80f601fc03e8feb0b2e020496382fd0c32065c2b783cd05b609842ec87fd10aa21244a283c1102d212633785210bde1b2c0fa83130a724f943fd8857107e1e7442688490731215633785210bde1b2c4cf896f03ea14e49f287fb10ae20fc3ce884d24ee212636d816525251ff633785210bde18643658947137e27444b981f50d26182c188853927ca1ff442b8829100621543c3855506560d5c37848178bde1b2c337881704ca21244b7895f268b182c36a484984ca07d418993db27c9205e0238849128d2026040807f00f601f40388feb0b2e065c9f6835311a623d446e89070ce2235c241c3c1268a01249eb93f711e1065e17e861904ee0f2496382da80e30d4c02493d7008a01c400f804700fe065c241867b070e37fc1a4830f0cc208ac1d986c1223a15bc40491c3102e4dec48783c112794dee1e183bf133d470e46b88cf077e2372404c6cb008a01243c685ef102e09941c9879d0f46215c414884710124dec8e1892ca6f74dec4c48a591263148c498537b8d96011402491c38cde1b6c88cc503099924c6307869b27fd205e2f786cb1372245c4b989bf0a4219bc13182190c1e1a6c2aa8803100a215c42587f7108e205c9bd85368f1b23d446b88cf11ba148c307869b0432099c9f1448386a6065c02493d70906242c4ac894712de179c2abc66f04ce1dca241c353032e01249eb86710aae17bc241892d137229a413187738786470a241c353032e120c2ab81f50ee624c448b893d07821e32498d11912611dce1a981970906155c487877312614dee36d85c508ca269a498c047109307d48d94557832e1b2c02493d70aae24b44dc88f114d20c149ec83c30c2648b42b7928714b21e8c2918693105220242aa82191311155e3388197008601c400f804700fe179c2ab822b223a21244678917127a24c418282b30782182c13086d49093065c4249119877e0f144e8484980e201fc00f822b223a50122abc557121d1e7e9bd88488aaf065c2ab877392e60f0c4cf45578bce19c40cb8043008e155c3cf8613060a0acc13086d5032e25ca241c353032e1b2c02493d700e2007c03f83bd0ee608ac88e8483121625644a3895f0bce099c18a839304321a6c30786fd129d120e038807f003e0d4c0cb8773045644741de86cb00924f5ca0385ef090624b44dc8a5904c64a1c10c869b0c1e1bf4500448386a6065c3b994070bde0c4433883bd0d9601140248483122e09941c9879d10ae211c88c448386a6065c3b9940703ea148400f801b0bde19c4038807f045644741de86cb00f60084023808104c64fac943879d10ae1fdc3b288470a7a0a4c36d847101aa10944f289d50906) (q (ReplayFast.packedGroup 6 0x18c431585daaa8f062c0905545820e05fc090493f8d0a153239cc7bd0e71244649f891907822442aa1c4050f6a1c5aaa0c08909f154fe07f84aeaa7b020c27c553b81f212b2a9cc1310026086aa9bc44908511cb63da872caa6b058427c5533811a021425655018bc25402a98c4350e1154be2e585d9056154b61c183e4aa571a043735529848200fc026814126c9549e27c86790d3e199225dc4bb0cc91c9e393871caa4b0414090552383c608421a3c25700624b941a3854104215486125822aaa3f047c00680baaa3b1af41c7551b820e06140905519813e0302a8bc35b03b2087aa8ac093019602f438dd3af0e35544e0b687118e761c42375d273220e1baaa88c6cf2a1a543e40887a310ba1baaa86c64d0ca6542e98b9509a51e0e4aa83c0a12a0b03e4060550384a60842a80d3210db54dae024936aa9ff1fa435554fd8ca20e4a8acc0dd01b64562a7dc099019553e607480df2071426e01e8041007e426aa7bc43d1f1153d67be8f310aa23e42a79c7070f7e163a977c44325dd53c63f4885aa9df07640fb54ed853e083a369c66f0da553ae94a851ca9d317bc36c54e78f9a1f149b754e584e20e8aa71d27d0db1065605c8194a9c303d406254df8e4a1cc2a6ec0ed0189536e3099316a9b31e141964daf891e36ba2d5c48f26de16ac3e587c2a9af090c9b254d58cd21b5aa66d3652999534e3ee84f0a9a3184c62e54cf998a38dc0fa8be0a99b1f8c27854cb8bda1b62a64cd65091e355aa63c4e3289953160f483ff0a99530e34594a8a98307a429c54bf83ea19cc29c54bd85ea0ecc1f554bb8756518aa5cc6810dc152de3468830a96b1a041da86e0a967192c2dc8398a96316e436d54af84da0b7aa56c1f5065552362f6948ca957179c2f78be8a81f1a14a0754a98db649f437654a78d0a4a7aa24c67728915296338949ea94717b46dd54a1813a00daa4fc5ef0db5527627386aca9371a7c2b654998c2631aaa4bc69f0cf552061e49480a92b0f24a49c2f507d5524633886da8cf719ec1c386c2a91f082c2a3548d8bde2ef2a45d32f12615226291869b1061521e18b83a09c471854711548584fa0e8aa41c56f0acd520613b9458a8ff19c436b547d8fd21ab29b3d367038d51ee10c91e0a8f3103c26f54778cd24dca94cc67b253151d62ec82b4a8e70c541ca5471849e08c2a37c087081951b604184aea8d70c5c1a642a98552176aa34c20b28cf17ec2a65465899a058422684f8a8c709c41cf54618f3e146aa2fc5e70cde1b6aa2ec27128b107fe0ff82b0a8931a7ca24545ba8a6146aa2cc3a925c5515e2c986bea82f0f24a0b5455870e1b029a3d34709b9514e3f687eb0df649cca28c6db0b6a1ba2a27c5bd0dd151362b786bea89715bc2078564a893164ca23c5650ad6171c30d943ba67a50ec11554458a1a1312a21d27d2605510630d8564a87f19d434f85930bf24b0c94b8547076e0ed41c5943d83c60832a1dc1df0a8d50e61fc8422a61f14149b9848f04f34c3c42840cf84f2033c16f543784a208aaa1ac337025550ce20294318f6a01baa17c5f90cfa1b7aa16c44708921afaa15c3870d8d15162d08544a8530da41a553c18bf24f02a13c67909ea1b0aa12c6fb10754c1e22d9306a847058c27c5421891a1212a0fc25d0b59507633585730d55506e16f82e104ea08ba3bfc77f0e0d50660ad812aa82f09dc1cf541583ea1e02a09d2e502555046383877f05e1503e105834aa81b092411d87d2a81713dc36354098dea1c6aa03c13527e71cbc37c53db8d064a7a9e0c67d253d4ea617d82f9011d4bfe33e85f925fd4dce28293618bda1b6a99fc48f0b554c6e133931aa66f0eb4961531b8db64df41cb530f8dfe145a983c6cb04ce4cda979c1c107d94b2e12292f2a52f19d4360528784b616b217fc30305fe023a179c7070efe0bca93bc4e70d514736133839a9c47098c40848578de61be2425c69527b51e0633987808f1b470c3c646fd8c2a1bf2424c45b26c10af630a82bc908b1b2c99f48438a524a5a2a2c5290a8920fe34c9372907b0f0471145ab8c1a16aa3e9c5230fa520de0c68848906b1b3c9434833809a4f02414c5f72399209e2fb93f2903f09649d4481d807e4c6a40dc609261d20661df93068fe71b343f9481388a212a2407c15b25950e5e36783968a6f148429b411f807a047a2a9c5230aa507e601f81f883f700fc0fd41f7807e07da202c0410809101e0208406817700ec05d40bd807602f209ac04d026904ce0268132826f013409b4131809a04c2091c03d0245032602580c88197012c06540cd8096033210ec04f0439087e027821e8437013c10d4125807a0492110c04f0441048601e8120901b1b3c93b441f80a2107a210c05108411076028841c8ddb1b3437645558a4615523b3c84b0ecd1d0642587408f8b212c3e247f990961fe2401c8571005006640f80188ec3207c3b047f5903e203a3bec81f0ef91c7e40f871e8f73207c3dc46f7906e1bda3d9c83710191eb641b87b28ebf20dc3af4733906e1cca393c8370e4d1e463d687908f131eb43c4476f8f5a1dba3edc7f50fb51f263fa87c88e8b1fd43a24811905220623fdc829104d077641f81dc8fd320fc41e4785907e1e123d5c83f0ff5117e3d5845e8f6b1eac3da47e78f56204a3ebc7ab0fcd1f063d587d68f7b1eac3de47bf8fd2) (ReplayFast.packedGroup 6 0x58562bb857d169933762b88cdcac2703649b2471383021c4a3efc1510fbd584638c80c88e27038404a80bb0e260722aa4d5490e8d523e294852f291d583e294852b168615cc5a0560d9ea21a9c7c74e3fac1638d42be8e3eac1715cc2bb8e36ac1300ac0604f038a6a3c0ab03c13f02655816028804d1da9580e060802b025558067cc95ff9f261a9c7aa55fd8a5214ac5ab8573169d57ee295852f045d57e6afc85150a263e3aafccf870a223e12afbc5290a5e095c108484380f6021407c80ff108557d63df8706abe714ac2968424abe321e443d808eabdf3e4c7c685151e1d57b6225840cabd70c0412e863aabd30d6c766470b808a1c2aaf3c5290a562d665a88b5f0ae22d62af2c44b2a75578e294852b00f201dc2d648098786202441a477b8dea1dea763d5e31e163a3c0c581811d8e56e477855e3abc639fc0c1818d1cfa56e473c55e3831e06240c88ee12b723ad23facf9503061fd2ae9c7092ba51dfe3bf82eeabc303e4254542d8cbe196ca1655c782ee05cc996548f84aa08424b3c6730a6a0caa3facef31f2a06340c78ec91d221c2e08786bb813e4cb2261c4530c6e54fa25dc67d0dcd109e302868b262d054e342948e80b7013402d902a80bf1c2c277405d8b8e173416f405b9d5a01440279071209e109c2af85630976016c35f86bb0d81016e756804f209e014483884270ac612ec08a805b2baa41d202dc4c30a62016c027904f2a964174756805120e2109c2b184bb022a157c83c854f00be0174353858b0fea1f8c0a981388987016c027904f2a964174756805120e2109c2b184bb022a157c83c92ed208a130c83a86a712ce571caeec32712b704ac81144c3809e413c756805120e2109c2b184bb022a575225dc05120e2013c82784270abe41e42b1805b1d5a197433c86832a964bb482e9045098641d425d84bf20da256c81155dba5da5714ae5c5fb253d109e027904f00a241c4ae5822f0062109c09c44c38d0619e4aee86a720da259c2618327204557560ab8138ab970144838808d0112109401981388fbf0434095405b809e413c028907100b6572c0aa8157084e417483a855f0d4e41e202dc323000e016cae5812902a6408c3ef87250245572eaea8687009e413c02890711d5a576a0a9c05b00be054c0ab904120ea572c27955df821a04e2aeac08d01161a1caea55dd8d4e14d4531495b864e14d44ad55db827200cc08a8563084957661ef9062abab013c82795d5045e575e0188138abab013c827805120e23ab42b19558aba71d2c0e744278116022421355d1849e08baae7c10d02a204e2ae6c55f0ac61afaae5c05120e214548398445084600cc09c95c9810612a2ae3c15102aa408c193905cab8b077c10651c1858e4702ae1c21125da095c2b354478cc2197494f83f9288d0e7e18e827b073d57060ac812aab7f15b4a1b8564ab7b153412b929eab77126424a8c36a90b05f4a4255b982ba4b5aabdc66b2af556d631a862f0bb556ce960808f0b4e1b1a560c697262d085612a8214957b2af4560557f875a56daa5cc71f0e7d2b261d894b8957b2b3cad9943b0d2a2b0c37488590df62af4abf8acc957b2b0cad986950dd2216437d83ad157a2b24ada8acd2b6f17d4ad655b5a87655faad9cacf0c222afa321d3930c83190c2e38640907f148c41f55b18cea4dc2ad7c5f526015096a1286a8957b2af456755ab909e1fec31153c38e124f0aad0c45b090955be2b78622957b2af45615565a8861ba2562c57d0d512af6ab786050dd2217442c885f0ff61bec37f9565159a56845658675075a1b8c37092c30a0617745628abd0932145c31184e30ade15c435f869f158d568630286e910b21becab28acd075a56b45678605158650ec2e685dd0bfa17e455e8a9d158a12642be95630c4656acad055ad8a1a49c2ad5c3bd28b156a698b85bf0725569e35595a58fd22092ad1c1650a01568655b882503ea1eac29c47ff8f921ffaa1dd43b1585567e227840cab37106ca01885d0fa21212a1dcacf28762b34acd8ac50ce62adc333850d2b3b0ed4371559ba8764bfc56655998c0a178c24c8622ab2f09941c9543b957a14142f694e32875565637d86d8a87719bc562866915961914333937726be2b1c56485930be650ec88e559384ca2a72ac8c56f2b1f0b9431255638c0a1a2c2be9563262d563615882b706060302ac5c461081950a642e885b27a61fa429c86ab03d250a2ac4c6610695561eab285e10db2142c61c5571aae22172ac2c5e10db1560e10585fb056156063fc8822a9ff53fc42d557fa6e62af2abec57d0a7255e4355557b8afa14daabcc7f9107553069e994c0aaef49cc98b5565aaca178428286d8aaeb1d2c0e3482d8ede20b2ab9c5090db155c63fd8624aacb1784ab2556f8d2e2ae2ab6d2730dd155ae3389302aacb559436c5569a63a1ba2ab3c179074155962848abca91f17eca475563a63a188aab0cdc91c7d1e46498821910161e441b3555f8b4e01c404746b78d6e1ac4332551583125452aaec2c70435556e06d81c68d77055435d86b52ab304e408ac1150cc9555e3de8720aaab08a4aa9c61b05b5526e08281228e9f16b4a4d85b2894303a43a784a0aaa30c7413d83a48e571e6c395554f8bf6151aaa6c0050179552e0aa824f071d552639781308c63038401d804d020a1c1439295468c57)))) (q (q (ReplayFast.packedGroup 6 0x177c213857d2ae15cc62f4852103ea098c99c876525115c3642385bf2e194f569ea911cae5f09b42fb85daae5b1124211572b8ce615f4b8955a7ab4e1892b94c02d04de5632abcc5eb0ce615f4b899579297d5c9e05c8fe0ae4b15f4b9147f98bbe15c43fc971cae470f14b8994f1084d5c863b78852a887510c98b571faad64df441a571d8ae224c2acbc3132b2d1cfe39f816cae370c4c13283930f461e843b587850ce607d49a2832b05ca0da41f3571386de1a44355482f8a4620ba003c145000d1f960a787e4aabf1694aaf55278a56549ab88c5e12e2159260a29648a78f05249e356b782825ada424c5e310915bfe34b9712adeb053cb7f56c388825bd29e4c1092791593e09f964eacbb1a2cb61559b81325972a8ac0d92a2918c609f8630aa1b1844acd47918d361e422ddc5bb2a195c663028ac0ae03050cb8056f188825bc2b75c1472dd55b8622596e0999f051c66756a981be5aa2b2fc0df2cbd595e0a196568e2704fc38946bb80861aeaaf5c5f72bd5551e0a29546a92b050ca4d541d87565252293c68d2839077629381dcadef095cb7b571782c259dab34c2552cd1547612e951cacc7113cb31569784a25a5aa77c23729dd210e2e48842aaf7177cabd483f8c1a20fab8ac445084553b612994eca2b3037c8ac54f981d653e2a06c693281952362f0948ca9571784a5547d38d261f4a419c13d106520663678818901f0114407561181ba0bc4b08877895772af455d40a781e2029a02dc04b00b551a63429468a5eb077c97a5179808e45e2b89c3c10f4e4c22b6ec31b2db95c46a218ac0ae1f4e0c42986d6ae1b441c1c9570b8b6a16e4a85570986de0d829cac25927295c1e07c80c4ae0b1a0c2a55703888a10a2b80c4d5021204d2b7fc6a706fd575e046808b2bae08aab7ec04d02861c22a53c20d294e083ab7dc23d0a6a07640fc56f98cee151ab7bc54304215bd6124814f0e115bce2fb863cade3053c35384f2801701043d6870900161012b77c0f72d8d5bb6000800302d95bae1938124add303e4a8c56e7879a0b62b72c749038d5b8e2e385d305615b8602480f9011e00a420652bf81e60352055c25b257d02a605580a90bb55b7e07e84aeadbb0c6401b56db806a083aa90c1df2a415b6607984a88f170c541b3878b07255b5e22d8472a63f4c7c31356d5888a1092b4ec4c7098a1a1c96b553da9f60424b4e42e1810e54f216cc2e10ba60b6225dc5f909755b4e13682f500ba0ad2b68c8610ddd5b3e3389564ad9b165c36356cb909e4f4c29e56c985fa4e3ab63c09f25915b162f0956aad8719a4ab256c184e602b2b5fc26710795af60ce850099a304146685525827a5492b5dc5f30a8d5ae61408212ad6f0df4b5ad5d3026157d6afa858aad63024cb5856b383520f9ab58c0d901790a6e14d85daad5f076410d56ad808210dc9b256ab888e023ab54c0992cbd5a9e0c0803b01d259c609f9670ac17582cab056a580a24f0a9e3c121278e13c215cc0952d1d0abe15785cd05715a8e1918378ad4304d439c8420ad3f0c8c091569da53a04c2b4dc1612cb55a662a7822eaa3f062c0e8951f0e9154760b1951cad2f157c1175695841a572c1085549aa92071ab49c0f501815a4608f92eba5d6071ab47c0e508da02f2b46c0950179592e0a2964aa79304fc9e48132ad170974047568982820924098968786fe574e3cd873699a304f4ae98cd0ad0b024c06c80caad07167c2f9863aad03111c211564b820a592ab3fc113027159f604e80ed018159ee12b92d0acf30434aea567788a213e2a98c0512a6159d600d8023011d0d0e1a183350cc9547e9d7951e8e571cac092567388e202f2b38c04d26cd59be228966d81fa12a2417c82f100a4d02b35c12b0cf24b92b34c3350421599e12e85aeaa8b0514aa25665867e4b4a050c0a10146176a003c03d03a21d243a587250e12001c09047e589e61f941c056638a861032b30c2c70191571612595c4acbf1204065565d85820322b1bc03d2c6d596e02180f5011d59663349302acaf13540994ccf820e0c9c08f42958476333a146c28d0b720a522a0c54125d9595602796538e0e1e6c1bc421f8ec6087ab28c03f0286013422094d6ac9f09041ac8378ac9b097412a8546aba7537c09042cf81ce574a053c0a7059e0352b25c18d2c9307249758120a873110ca1c52bf81fe4afab23c04108724d92b22c09901914a962fe865b2549590e26a8edc8ff314e43fc8804ac833bbc28a8eec8d77587c35d563f8c0a1244acd563d9d7a3d1a752c0db1d4958ae3108f06a18704f4668c1050261333e1ab8378999b14a42958ccd19a215dc6674f21ac56430c790563b802607dab1cc14d028a3b12b1bd3650e520482b1acee503023a1ab19c04700860adab18d3650d4e1e641c055038a5214bca814cdd81d603747524cd799ba335a75ecebd064e3c5ab17c0f32c5b0274060562b848608f47885629808200fc78d56279d7a05fc772562581c203a4745551f8e4a547ab11cb190ae62c5ab10ce8703163af2b0fc02300e60302b0ec341291d45d67c485151f213d068ba822e9e4b3c947a082391e653c96123823d1e4957ce22395f2ac373b1428a8ec2ac333c1c0bf8eec9d633b0426a8eb0ac2f20443d18398abfb579c7cc55638bbe558aaf3c5290a56579a3eec1330fba13baaf3d5e72bfa) (ReplayFast.packedGroup 6 0x19ac2f48538a8e717dc18282af2dc60ac42ddd5072e81149e247852683f3139c0fc8737106507e60ec81f88737611c1e083150d2217049dd8df7073661242dd86050c2260ac7039845079a5c24c2145bbb0920eccc2383c1062a1a442dd85c10fd21e146fb970b07364c5c42e885910be1f1c94686ff28e6613cc22949d1bc9613e348984f15c62cf4a4ec36f0cda5272c27c691309e0dbc336832d0d5a06140c384e7257636cac27cca5197a123c283984d89ce145ac24d84707820c5434885bb1bee5c2c1cd8bd10c224c5c42e885910be1f1c94686ff28e62f042478ab30a4f141c29392ba8b770e6c2dd8df730923322c25c4410e1161261d98be5308f4fd49c188612719611665983b317a1610e136861905ee0b6ac20c0d109514d461e682da9bef1a4433498208b7719b42dd4759a5fe37da293c1810a3907e63b18759043a149c0fc439ba6a219b41cd53518d220f0418a85c10fd21e14286867f07360dbc19686ad02324d421cdc3b5076e14341e08691260250bc2e585f5073609945c68b8917162e0c24c95628b771a441e083150b7617043f493bb0f0a0dbcb89832d0d5a0d8c082813d088213443ee583f884e4c5c3088e06b07b17dc7f5583b892a145ac1cc5f51fd560ce1329832b06f184498b582b8c2660aac10c31507825c2c9819821304560d613682dcb0671814b7f58318b96174431d582facfa0b72c16c5d32b7d0a5e14b82a10bb560ae3088c4ab053185c2b45827a87215a2b5fc6132d7d609613182eb22451d4613380b905d60e4c3818750b0475c2ca215821908e16fc8839308b03f099cc0c581d891a1222c0dc5f70c7560661c9937d0db55f4e30b97d28dcb17f437255818afa5602b88c6052e21605e3c2832ab02b2e9c9488c8eb027178436d58118c0a18446f6580f80aa014c0df54d9a9b22132c06d5770dd1602e17a92e2b01317f4a5a58078bfa6012bead7d5084d601617a976c87370f0418a850102ca0e6c376580384ca5bfaaf5c2552dc657aaa25c2190f424eec1b045558aee1a4498887e90aaa0d5c355541b88b6188ca258484839b0214068941a8397072c03381cc89c318342705801a4fa500abffd28d0df652c41c957bfaf7e211abfec2d904a2506abfdc15502715f4e2f997d2aff3114c2545709842e5c22bfbc2672fa14b8e136958295930ec497185cd15915fd636782652ebf116cbaf5767aece24c21cdd28f07351f6e30c87daafe71a2c9af57f18bd61c3abf7c52b0b523e62bf6c5df05d652fc9f3d3e726895fae04f9692afd30c4c19757e785ca0da41f657e583ea52fcbf1d3ef065d5f8617e935cafbf0c4c345950b8786184c133950aafbb0bacab857db8bb20b7abecc5f50dc95f5e88387f6afab21649469596afa7164431d57d18c2a116c99c57cf860a0faabe6c2fd05b15f2e9da8136af93174c15a57c78bde184cb2e57c58be64a7abe1c5f705655f0630885ef2cb95efe93991072b515ef62fb82b4aee7148cbb957bb8ae652fabdcc60b26811dce13285ef0ee55ede18997b584ce0e6271ac57d1c695ece2ef8810af63034416c57af849a0c32bd6cdbf1be2124472457a7af4e326abd5d2ed05b95ea633e8546af4f33142488caa8147030cba280a30a015e96b8391290c7d5e8e2fa86deaf43148c3069334af3f0ce433247db85ee1f6abcec1792e915e6e10c93408b771b342dd572f8b22151aabbc6132e5d195e3099577108d17063d085c08b7716ec32b88312706170642d95a88b7717042dd579981a602b2b97c61118815c3eb878834a6ab18649aa417d8c325cba0bdc17d02f64cb2bcbd185219e062c80a5795906a3182bc9c5910c792fbe2f68db697d32fa42b98beeaf231fec3f8578f8092011c2a654b78a4652da3c4c78910a55e262b79788af1b0284061578badba1992bc4c15316a95e1e2b783ff253d159634f8564af0b197433086c4a60f17b430a930688ff11fc408578380ae01642b657818bb20aca3b0c21b0ec21cd2bbfc2191035155630185770d1a1552a07c317075e503abbec5bd08f15dee9db81c8aed7148cbb55401806600d4a00577989225b5abbbc0d102015dd6291860d10215dce3069338905b20b431357718bbe15f4311576f8922188aac0d57b2b02188abb6c26d105e1f6c97a82b0aed71a6441857698eea1fec1648625042e520abb3c56f02a55d960238043055d5d8e2f185df1b89448e05c85f10521429e22d847a9fe3429c89181851fe15d8685a8fff0316459abafc5f110215d760c89166874b09c418b83af07494d663039358aeb739bc72d85731cc939a62be8e68aafb177cabe575981420302babd58d013e0ada894c0f7018942b6894818721595d563048624aea7164c4afc69f0acd120e4af8483031a063c7d957518ade07a42a3574f81f25b1aba6c5711cd95d2e2bb8e56905f0ad4b3e82d88fb70ad4b3e94ae8ea3179414845b18a8e16c42a644e18d3a148c20d882f0ea20d7c3ed84e0ab7b1534ade820cae9309dcba3c3cf074d5d1604f80c2ae874ce441054c18afa19ac2ef9571084e0b9442e94c105615d06182973f8bee18fa3c7c21906c20b243ba878eab131964ac441ff84de07fab9ec56f0c495cee2b781e92e73179c3378538ae6f177c2be93d30ff655ec2358622ae6b17dc13882b0ae6715f4a7f8426ac2f1b3cb0b55718c0a)) (q (ReplayFast.packedGroup 6 0x49dabb7c6072edd5fde30b95be85071484c5241f78d9e5fda0edc23f0506076c0fb58bd8c7218ec07f84a8b177480c29a9198b17335d40fc8d24b16f07e468658b5a4e64d22c59c50b28bd5dbe2be976eb1630f0cab858af8526038c14758ad98660f1467c58ab9ad207e468b58a99b2607e46a258a783f23422c52c5eb1c45628e0fc8af8957b520455e54f18d165fcca788ac4b1431a5459d589fa4fa1bba60ecc1d078230c2a7ec6ef0dda16fca7e519da33a46aaa87c6cd0c22116ca875895878234babded3491a455a4630286eead1715c441f53078a164c1aafac57130c9559e0a29690a9634a3437d94b1072d53fe34b9820a8f705e41d246338c66176a9c3c3cb2acd397e1e2947a9b1f0f146784d8d87520e826c5c3cb0752559a6c4c68b29fe5fca6c2c6070c1231326bdc5770ae2397a6b7c3051ac7167c3204d55afe6126495b4cf3888e1092648c3052f7915162f9859f2d064f642a28639270e1b02616c50b0db12c1e229968a937b35ec6b18d55137a141c58349bd9ade35546c7940310be1bfc4de867f185a21743e3845b091e145c27184c507fe11cc2ee9300985b14344de49c18d2a4d7a4decd8d312a36346bd8d8f1ade1a544e089bd313e138c27384e509d2362cc518c2d1b124d7c42e885910be1fec37d86ff28be57d428e4c2d9b1a363c6b78695185a3614a2f98a1108d30b6679859f0be61b1c6aa8feb070e17b46168c91078a19c4a5455f58c0a17843138623048e039cafa58a3b14635eac4fcd7b1b1e35bc34a989f1b124d7c42f86ff0a2e12646aa589f9b1a35ec6c78d6f0d2a627c28b98a39ac6123c6aa58a1a4e6500c6b1589f8fd6514c93986690cde1ba46c58d850c02184cb4182fd1859627624a85e10a2e1e7c36d589b8d161ba22a3c6830a8d62660f49314b12f114ca0f58959aaa142c58358938876038cc48c14d048e4d9aa9cc7330ebe54e2c47c0930191623615196eeb11719d436f5751aea20d8ac44c15925ad621e3948122af3309dcbcc5885a62a2d52c41c02b010604aac40c4e7261d605ea5281f5302e2132bbed77d0c4561fe2e184788d0b02e42f986850b224a7c2a383ff03d24ae2c3ed739279e517a085c10b296d60be30c826d05ee60bc15a587ba62a57142b355eb860257aabddc5eb2f755fbe29497eeaebb062cbae56f584925bd2acdc0dd2b355e4e2f99792b0170eccc0558378d2a60dabdcc6932f715d8e2f09762a97f17aca5f58798bea52d2b34c1e32cd150a63359428acab00fcb2a559d870656729f8c5eb297e07d49f858778ae63972c3acc5518da106c625544b862a512c9fe530b84ce4c2c9fe5333879a4ccac39d28d27f9564e1339592b0e3086437e559d84ae0d22340c6812b395d9e9c09766ab0717e4bc745bb8416560cb7185bb105161be2c885488e071c0c944552b876a54aab6bc48f2dad61b6a178b54b0d7177cad2c57d158a5694c335869a6fa4ff2c33c607092a188ac32c6030c45618e1df8c0eb0c317e4a5a585f8afa2d529fec31527f961761338392a6b3178c9ac57718c0e1254bb8585b85ee5bcac2cc56f091a5bcac2bc3f90819614e34195cab0a3054c71d5845a446487c2899160b07f15bcc1e576d891e129c9265313892a4c4a971c499262537de24a862698cf12642f1862683f34e34c228df703f24b8c1e083152eda16e41328ab31782319c5e8576d90b24a34984575f8c0a188a606c0e126cd0fd62f18bc087371844baf41f9a71a0c5434898451bee0e6c0fc950b187507e66068691308a4b8c6fb81f907360fd418a83c10bd2319ca858c4a98cf21743e3885f0dfe216494685270729303634898451bee07e41cd83f510ba2b3458f956308b62cba1fac3152a16319a1cdcdf7308a0e6c1e0869107ea5db4c1f43f5862a1a441e0885b2776613c0fc8df725c66114c2885f707ea4b8c1cd8c0d09325c4e253923a981b61149718df70736381c253848f24750fd66e289eb07ea37420fcd853271a07e442e8df725c661143488c0d28d20ffc3e383c1062a542cb895855892a3742b89cacd1876312c283848f2e165b5a606c3152a1630320fcc66d06de4b8c1e08691062a216c9dd87e906c25c4c11e81f8b0a717ecc28c39b079a6012ad0c48f2b415e4e30b9792ae2317b42f38b16a5c76114971839b2e22187c6df8df1094e124491d571187824b8c33497108fbb050c3ee584f809e01341b357878c465e1c23b559182a65644ac152e39bee4b8abb6c3cd0fb709b42fb87daa5c761149718e48aac714842f49562ac9b59341c752e38d220f04c22984717ca17dcc27885b0f0a0c141cd83152eda38ecc288c6104da4b8c1588cc903d20dbc336832ab0a30c54a85576d8d226114c238be507360f042fb984f0a4221741828dbf0bd2614463083cd2ed96146ab1845b1be1613e98b86111be15cce20684ccaac71b3c309826710215316335831506de07d4acb849db02e1e821b1c66d2e2507e642c928d27ea216c3f493bb0f0a0f04348831506de19b4c27832d06c20d8ca8581f906550dcea62928886e30dcc1b8936687eb0f04213885d27a6216c34883150d9e148433595712e66558cabd883101d60dcc1b8849d07ea50ca562c66b1589613e1e08691062a0dbc33686ad0fd21702c24c0e726cd61161cd936d8a1a4db2b84c44d0999541e1ff84cca93b) (q (ReplayFast.packedGroup 6 0x360ca5d8be6ac5316bc2b783690bae14a42e4838707ae0f44afb82b12c5263c471e8d33323f332c5f3831127e319cc9f858f18b5e0e1cafb83d9071a1af4295852f04ba08bc29498f12bde3cd479184530432507c634893d108563c62948d3d0b5e175c2e4838707ae0f44afb8c8705623c8c0fa8ba0ac5314a42958e5719b663c45f953cb84ba197c294852b0cb6507c9e59920ab6716bc35e95ef27a30f7c7b54843981e25040fa95b310862dfa2d7c52b0a5216a412e98e50b5e648c22a8449085a187cc8f852f045e173c2e497410c7e291c1f195ef2c523bfc7b08f5f1e2e3ca47ad814d01d2013c11b806f27a21f0424084a51d3e53747ac57d78ede0a4ab3ad4bf2fae565a964c0f72cea4b22c95c45532494f869f0992983160604759592784ba6392c92c25b30456426294852b32122fb2c79c5290a5e63ca78dcf1d1d0211b478d59238b9e17241ee863ea73f173c2e4939eb23f14a4295825d323d64862e785c90c7d3d667438f5908da3d7ac8fc44f0b5d64769f68906b23739fc77d82891ded6466128822ca7c34f8475a591788aa608ac8ac087010a608ac89cf371e2a0a247424f138482091478959118a5614bc18482fd04593afe78c8f49064e3afac87c5cf0b9218eac86c65f0cb61b0ac85c3b307dd64265fe857317e5641e27184ca9e073c0c77b59058bae172415982f706024ceaba6d74d1cc5640e294852b19a615c466d59018c06181c70158ff86260caac7ecf231e8a0a2474958fb9e463d541938ecab1f3094499d574b8a5214ac2d6c087010a16b2730c52b1cc215f42b88e6a9cc314a4295974b1cc163de3108f44b1eb14a4297829d31e7094c107562b9e1a58ac77d58f183ea3c8ac77c5732fdd63b63618455250d63ae32f85290a56196c2d482510d8663a622a85acb1cf114425657ed84c65fb2c72c4533045638e6728cd30ae6336ac70cb6716aa15cc5ae58df8b9a174c31d58dd96ba2d9c2bb8b62b13703840a2818b038d6256c4a911703123f6ac4ac183031e3f42bbbd7772126063c7dd5777831a5dda9cbc451272d5ea69bb932f2f715dde0c88fdaa4d34614934851524c95ca690491b905124042b55c0450086011c84e8fe703164532b3dc5fb0b265be2a6cc5130a22498a737d4d90db5201e99f8807107d26be0ea9776935316942d3808e8e9f26b44da84e30e9e273c4d489af1cde145c3f592732806274a737ce6f13691d3e97f874eaaa3116ca8649a9891e26a2851d011227e06148664e718c22626a3a7c9bb0e9e273c33789b509c64c3c4d44e6f8a1222223a7c9d3136a016402b807700f226bc4d49301091e116c2e385f50e9e15a4a8689bc9cb3165c2b24e4fa8fe1e241974e4d808e59ea723c5fb04025ca2505ca0b141200da714c0b91ba5381649889bc9b9f0bd41594d91818203142fb80a09b1b0164b554d2f862e36325facdcf16bf34bc5fa8be316be39c47028e290c224dbc34a956d0f8534be69792bd1b2139062fe86e69a5f34bc7378e4110ba1f1c72383b717ea2d7c6e78be326de3812723c85d0a1a39c436795ad0976373c2fe8e5917ea1484132839b1c0934be72088590df62f8c69785051b9d39067388e292806381271cc859251a216c3c2885d0ed64f4c2f58265062619cc0fa94bf26120a3c19598af065e14f421d82472145317e3078c5e9b7b09941e18d7f8c261b52697c6d90bda373a416c5e30c120bac4169122998f1f24aa84be3948a393a5a3d8110dd24a3c1cc4a45948a35fcc4a8def1c9a2d1c1db8d2f1c8e37bcadb8e4c968f34bc7238def1c9a2d1cc3c8cc6968f2d1c5228d7f17c609946f78e4d1a5e391c2fa8dbd1c9e565c3d193830ed62184944934303d207d47208e390b225ea2697cdef1c9a63747278605148a35fc1328d2eb1bb4a9c5f158db862619c4c0c58d985ca0b62c6bc64b2605632634c98c8af171a1c2ea84632f15632e42e9402a8971a6ca2558c3ab2e4a3cc1b57b38a425eca99ac5210bce4cd49fd4777908e1b6223ec777073111d623e85b708e9608e29585290b5d34beb7f8d2e9bdf37bc2f68dbcab8762d44234def9c9e29146bf98951bdd54269e994be9bdf393ca8486111bdd542672795c3108e49ccc1193168dab1b54c61864b2a11630e98b86450da9570eae18b46afe30f04b8c47a590be1e9418a95a98d2e56a2ae1c6d90a1636f2adfc64b0731554629086cf04ca5fc29eec5210bd2116c3874c5f877e4ff410c93dd0591127618988350ce21272522ca45079605e4c65935718be34bc72082192aa208ccc6191d4948b0f2c5224a4784ae083a522ca451c7205e4c65955131864af45f183a10746198418b85d32b86331c0fa91aa948b05e4c659357257a291c52283cb07420c5cadf58d5824e045aadfd55107420e8c32e8661063e17342e9827d2b7a56fc1fc8036863b0c7413d83a6b1970ea466383ad1c9a4af45f19291108e49ccc6198cb1c9d634e05080beb1a308647f658cf88121332c66c1f51e31632e3f98d2eb193183498658c3b186331c6c5c3171b15630e72798c31bde34bc34b8e4d0ce24af45f185ef318f1844ab258c58d2a5592c61ce4f3186317c1e28d2eb1870eb40bc9356b183142c2f69490b17f027c01b46d38bce1b4ac11c6971a5d193e32a864f07861e9c8e6570dae16608cb869302b14b1424c0c52778d1e) (ReplayFast.packedGroup 6 0x14b402198bea73b0934169933aa61b025407180baa52f14a42978a47076657da7b9c0e903913d5e331865b31ea0d34a814f47854e537205fc09d017d086e11d835b04353cf6339867117d533ee2e785c9322233ecc7c863a99f70b5c2e48feb2fc2321e12898e485af197c32d95d105ad268632f865b31d61b022d7c5730ae22fd216bc2d70d81122e2b786c08343014c02b82e282a316bc7aa81a102a20d5c295852f30ee05441de85af09163e642e785d70a5214ac16b82db05fa3b4c2d4499d86be3b420d0c5291a7a06849528ba10bd63d1c4ce82e50b92196c37094b5075a3cf46438cfb297e09949f441a1933a267c4d185af0cc6196c7b581a131ea0c2c4d08c87069e3d5c32f865b0d821b0c0ae89a89eaf3d1c4ce8f6b1342321c57d98f50b5e198c32d834f03420f844cf89a31a923d5c31b992508aa57bc6994f579e1a580425c87f493433d5c610899d1a9606841828ba104c60b942958d430a5234f42d7865f0cb607d49a287690f565ce4bdd856f13413d5e4ce82fd034326742d78ed303413d1e2958d430a5234f42d7865f0cb615bc2b989a18d8235224cec151077a14ac297899d046663c4610499d8b5e05441de865f0b9e175c2e4865b05b60b5c360863b034105460a8899d1a16197c32d85af0d8234cc2b7852b1a86349c4038d18933b642429481511a7a16bc2e785d70cc6172432d899d034218ec31f98e504ae0ac41a58ba1278a321a4cec52b02a2350c2948d3d1a9215ccbf78f7707aa05446a499090b9e172430f990f0c7e0b5cc72823504ae3d1c2948d3d0cd614ac6a18573133a26842d78f451eaa3c8c79a8f0f1f26039c0a58f3d1a96179c9fd884f27a614dc21c965503ea0bca79ec5291e7a34f27a3c52b02a2350c34685291a7a19ac2b984e31e461aa441d86fb27f6352c79ed2a5076a2e840fa8c86834314ac6a185291a7a63bc6a4415182a206841e98f769da7197c294852b0cb663b43604e618a5614bc126822e8aeb15d402b8e609cd757a477e4e618b9e175c1e7939d0aeb198caaf41a183420f342458574814b0114297852d014a043c01b4c698bc2179c72e45758b9e175c16d82d71ee5122e2d7865f0b92196c2b78feb0d8239820d0ce6b18c639ac0a885750766303c1888acf075630d40d08c790a5231a42f3866f0a5631bc34d85af0a5a1424c5297ff0b7e170c13587cd100a31342158c5708364c3441f8f4b1e7a122c11d85712c213af618a8e9f84ca60622bacebd034205447358529159e3a7c1dd8c0f0aea0f2c78c4e9f9cd62dfc0d08c790a5231a42f3866f02a20ea474f8c349d7b39ac5bf81a118f214a463485e70cde05442978213075230d45678e9f862a0994c0c850b1879334e0c1817f1cdd06860a883b5034115d663481f516fd06860d085af1ea906867bb8151075a39ac0d0836f079a4a942d7865f0a5231a461a8b7f18ee59d42b7929685af14ac29782d184a208ba0d0ce6b0341054673594591eae05440dd8ed2836f1d1c0e341a1879a303a0a8c1510b5e3d1c33185290a5614bc32d804d06b60504794822f04660b5c16892c5046a094474f8f3906963da406e896d19a6640c2ba941082a314ac29781511e520f3411941518b5e3d1c1b683230a5214bc1ad8ed3036e0684044815104223af20dbc3230b5e3d1c294852b0a5e14b40868ebd2bee08447b4808d0aa210947ad41a1835a06840db8ee51dfe3a7c06d96450e321d1c0e3812b2c4d3b3e7678edd0aa23b529a8c5cf0bae4d42af4d5e91df151662958e6b18de0f347ab4e6b9cd60aecc31821907965162c31c52b0a5e61da735ce6b0a5614bc15d823330c63cd2a2cc52b0a52395c2eb86630a5e5164a5d8cdb17e6084cc664e6b9cd60c54295852930ba1e8c9c1938110a624c472b98e30b924a94a5a991ea98b19bca62591f8a5214ac72b8bf32cea336ac84cf7707a63daac71d3fb1cd961de1198f34a98b179cc524e6b8a5614bc15d82331e6a197c32d85af0ade1b0473085c90b9e18ec182990931e618e415d86630a5214aca0f82191cd6395c53f95ff298a1144c71939302520d3ac31c9bd043230d22d7cf6b0b5e3e64ae8986307a20f742d7939f30ee63c679a99211eed61de294852b18de31cc2b88c689cd739ac6a4821918ed618e2e785d707ba0f4416d56cbb0c63dea733d6cb1e09398673085290a562fd4c3b8e66a9ef53dc220843f1f0953dea7b8f90b12f14a429695ecb0c73e242a88f2ead973be42a88f0cab6756cc7cc56298bce19bcb65945eaba314ac29795d0ab673cd42a88f82aabf05ecba4541f93462a0410c89409e233e647bc85351e45210ec318c948b5f507c1de85291e2238f442185af0ade175c2e4838707ae0f441e495f71996360c158967517cd507e2e788430bae14ac297825d045e0b6c7888d330a5238f42d7856f06d20e1c17a991e9e23210c2d786bd0a5614bc12e822f0b9e175c29485c90cb60e3478883d707a20f649f182dd0dc257bc07984532abe507a788c52b0a5e097411785cf0bae14a416d95b305fa625a421c5af0d7a14ac297825d045e14a4b148387071a57dc78895b308a6507cc788843325a3dda421c52918d224f44218f22b25b14a42958453283e18dcc90c2bf1e8963c6295852f04ba08bc79a4f118cc614a42958e451c7a318c6998ccb04323cac78883bf03ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3e04028811380be1c147a487250226551477944a19ef202943f180071b426334c4b94f70a5214b426084a11e9e3d347428ebb0a2a03a401e840d08863d2c028805f0e0a13543928ed12a8a044c77144a19ef20294c4b84c109421f8c0038da1319a53dc2d780a51ef21304c4b8da114c63e147628e8d01d24f143f287052c821c94aa24a63814a3de426098971b42070453185152c363a2c9e2967d2c3259047528a75820e58da531c0a51ef21304c4b8da10fca03a4752967d1d15128632f865b0d8a173c29485c90a5600f475b8ec51eae1a9c31e84a08b5f3de43f180070cbe196c36298970b9e14a42e4852b0096335c3538a6314ea18e42d74cd79d1a59f475347e59b423de4382806f0e4a1f5cb788ec51d1a55149e28eee8fc7175c29485c90a5614bc11a87e3048e0924121823d1e6e3c54793820f31ea3d023f1c2350a5614bc7a9823b045e3cca003c7e31b4203847bc80a5312e53dc3f28a5f0982001c7644a5f9b423de40c584c11d911f960528da11ef21f9452f818b09823aea52fcf79312e1f943f18da101c200ecc6694f71daa5a947a547e58fc63684c668f79014a625ca7b87e514be13047624a5f9b42038401d8f790a5214b435392db09824e840288ec08fcb1f8c6d080e10076197c32d86c5319a3de4c4b94f703163b543f286a711764f0a3f2ca5f1ef91f8e6d098cd1ef2625ca7b852b22ea1f8cb0d87e51e9e297c9778f7c94bf09246d0818b01c200ec294852f00a254c438287150e4a551c09296eb001a0c8c78f96b901751f966d08f79014a625c8ba87e32c366334a7b85151e9a092427e8da103163de4c4b80e10a5659043f292ef1ef51f9608380512c6d1f8e7bc84c10149128653885af14bd02967bc98970149043e12e936a814b63e46d0810f014a3e3c746846f2a0502966d0810f01d23de4294852d31f21034221844f085a022c75a95f9029a029427787e30fc21d2c2508f730fca063c0c18e891cfa3a1c02892d7068a63da3f2ce8f1efe00ec0c080511de23d949b2966504923d42250cda101d23de4294852d081a113c03c80490fea0742052cda1029a043c7bc85290a5a63e42068443089e10b4046808b00f23ad4afc80490a5602943fa8f951f0263b458c841b0941029632f865b014a092412182110fca1b147a8818f08de557c58e47e58a5614bcb0e822f1e410846740961d1d09029666b95f90a5214bc052803b2ef658741088e8506461a9c3f24cd7abbe5812052c14d01d257e49b287050fc64ebc27980a51d2e135476d963519ae0cfc3ef8ede9db757e4b074e979efe3a240c7846f2abd02960528e971efe3a2478e8ea29d2f13540d78e7b1db63a5c78ec18f31c5043e7bc85290a5a63e42068443089e10b403c8eb51b4257e40248f871f0a3a2c7c48f7b029a00ec0c780e100a2043c78e805f09aa4f24a278ed69e3b09241218f4d2c3a3c729e4c4d503723b5a087c10f021a4f2477658f98cb61324b06d3752c3e1c2a66bccd703065832bf2c6732fc94f269e48ed6b1ef5dec7488e8d1d1e3a040a685110486017ac77c14d027e3b62796c051009e3cb2c76cf8908de3a42c71c46f2d6163360a698bf82963d3abbdc03f00763a0299dc23526763c82b21d77b2c893a960748ea49d6f00f401f8eb69e933e44b218f80933b3c9c4ce8f4899af3bbc77986a71dc5335657681f9160133362958ccd19ae16bc2be8cd4b0c70d6466847dd82121f726d0cda130c63c3a970c25d25c157de1a295f6b0c7069c75655e78a5e14b4029809d006e198c0cf8199022d335e2958cd7199938fe71f8be2a8df12d425e8eb49f3318e4afe4da19b4251bc7cc55818bbe5602a37cf7928de618a6d1cda32bcd618e29592ef0cbe14a42969863081a368cc5f83532bcd62fe7c484811f0161de44488bd03f222022abc5eb0aad58aeb1e887aa8df625c7bc544f835e49ba96dc44308193e667bc8f99312e3e328bfc5290a5618dc9434f999b423de4c318b11091a2c946d1849916553ad6294852d0cb6103422684c89bd71754b5e4da19ef21754c3b8da11bd61404c4b8f0701be012c294852d096a130478498631d6a10348bf81491e1a00f40438eff018a0a0415382a31df64b6cb1582f29bd73b8473f93e1031213047854da1b0ee36846f54f5b9f3263dc7c64ed58a564bba6f5cf7926ea031c294852d098210347bc80490cbe198c32d807903464fda6d1c5cf0b9218e26d0cf790a564bbc7bc98771b423b547744da1b0ee3de47ad80f5015e14a429593750a06031495281a302a251bc34a8da11b3e37c46f48deb0bda19bc30595649b431a546d0852b1c024ddc42f86ff0a36135476f4da18a5214aca278da31b42182caffc5e71edd513e2f69573109e211c3e39273289e11eaa37c5290a5637746ef8d9d1bca17a430586931edf19bcab24f5bb12e3e3429592ef09023e0a76ac0f50a5214b420680c50182022c227844d00563e0476a812b07663d6a76acec1020e3d6c1ef81a307aa57fc7a58ed51ede0d64b4453c58a5214b404f946f0181044e02a8113278961de0ce8f0eb0c714a4296959eaf771c6c05d53c989aa4f22b6ac35f1225528602994a0acab0f7cc86562385865842af4c15d2ced38fe294852b1c7d557e294852b2c45540e289818f162951661c392d6814b014c05253e98a5614b4b6a53c58a5e) (ReplayFast.packedGroup 6 0x3a647528a989d330114024867f1d313a96c8e8e9f15262944a3b884f0f8e286c9b788c89d3f01140248679099a2944281850d153223244f985ed1d3e64749eb80b914d219bc36d884f0f8e4aec50d4e9f8092011433c84cd13e6143454c85ed0a06132c2718a5100fa01ec023807f01022a2424c8a1b313a181c821866f0fe229ac3fd956f2e09065e1da81969d3b14849dc4e9ba7da297274cc50d09993a5e2b797049d2b17742f385e12f1e2972748c3ab13fd3a3602280490d0e1332741c65909993a061db899c9cf719dca334e7785020eea735cfb1211a06048404e61937219f44e64e19931219f44cc4da38bce17bc4784da192f628341b7894e9a7f26644b5836f151933762f78e9e999b024c06c97bb311d2cde05c8fde94c7148499c87652689297e9f394be93ff0bd4bb2467d8cfa560a4cec26d0bfa58ca171c05700a617642e882e28fc703c4bd747d78886615a3dec171063e5d223ddc03b0096584a3b0c621087e5042390d2f7295e08aa352c0df2d5916be09f954889e34ed40e344d3897e1992250d8a316c9087e57f821f16062c3c30886670d161ba442c867f0df6128458644a3864e42da250d37315f9087e33c8b0a80d7179cb2e401b803601ac10f970687b70094095421f80d6128c00d80d7000e0ffc32d80c1005659bc265821f02b20ecc095421f8036035c060802b0cc6196c10f84a3000e0ffc294852f0996056409581a9069653b41f3421f80d6128c00383ff0bae172432d821f07be0f8c158966f2c3a132a10fc06b2e0e006a035c4a3003601ac10f84a10086579a10fc06b0946006c021800707fe173c33185290b9214bc32d84cb02c2579c1ed94ed07c20d3cb1e821f2e820c2431c84552591087e1ed85290a563b4c2d48ccd1d52037c7c4406b8946006c10f80d72c12056433185290a5e196c035812b07b653b41f0834a843f128c00d821f00d612861f183db99ba3a7406f8f3e843f006c06b960880d7010c297852d2941006e749801b01c6036474e806d034e3bea033c00707fe196c265401b8942006c9f48e9301b201b400383ff0a5214ac10883db00ce39841f18ecd1d363c247868ef91cce3c141af84d51e02386478181b12c3a4f8459b406787b63a4c06c806d00ce4e741f18e9a80cf0f6c250821100364fa4036806700d601a400384d307c63c2477c8e671e0a0fcc26a84212d421eec009821e89a70f6c03683e31d990f6e250821100364fa474980d900da197c295865b0d8a39841ed85af09a63b6476e8ed11d9e13c22d7c65f0cb61b1477e852b1e123c3473384f18d4e34fa269ce610cbe084432d86c527d214acb008d3f1a4653d426a81a71d450f6e7308e6b07b63b7c1ad8f3487b739841ed899c89431284749401b9d2603947c68e9301c6036406b8451094605842698e9d00a612b4a9a84f100fe006cafd935101a913c62e785c9135218ea269c4a307c60844228865f0cb61b04a9a44a380da3c3a250c0e51f1902fe00383ff0cb61312036c06b01ae001c07080db00da02fcb128e7704224e747488e8327d23a241f98551094239ec0d98e7d0212128c21087392c0d128e9f48e8909aa204c74644a181c202fc06d81b91ced02fe03680e909423a9405f8f5e8943036cb178eac8423114c8bf411387e61072052c761026101b60738f4480bf144c7c640079ef251bc0034015886a4d92003cf790a5214b4acf8007002a017c7c8823d2ba23cc202fc015000e044c00a805f047a02940038f79312e36841088f2f0a2a01b2108d5d1000d049694e90c280db01b403482350a5214bcae88eb91d063c84a47820f06460a04a8f405f802a001c02f948f067a3da2089c05f0a5214bca7695d11e49029600a80072c3a017eae88f20802b3de405284c1002a3b146d09639000e12845318f79312e3e1407494f70fca3bbc02f93c51d19017e00a8da11ef2625cb1c8ec51f0a03a4250803d1f223df4a98874b1d023de4c4b8da1038257ba00acf79312e36842d78da100be14540038f79014a625ca7b84a114c60534294852d022600f4382806f0e4a1ef43eb840d010e297c3f284f12c821a8c00a95191d1500567bd818b2a8e18c409280151dae0c8c210954b2d95044e6d0805f1ef20294c4b84c12c35017e0038f79014a625ca7b84a114c6044c6d0814d06d213043f184a304221c2402f874b09a639e475881af32520722269ca63029a0da410893a100be1f9477a84d303163a2426a81af1cf5134e3518da2894702947bc989729ee001c250852d0a5213043f18e97081a021c53181131b4205341b493c52cfa030404884a3007a1f943848ee91d321c74b2f44a3829a14a47608eb31d2a1204b54871d0e421f8438487c109de13cc01f89ff0946134c352957c9d2f298c6d0814d1ef2625c52f8ec3007a017a740c18b03a1335e0c0968c842300f401f803b042239e2531d5d11e59297e6d0814d1ef2625c7bd805109aa3b5c0d78eed0fca130476147e582fe29d23f1cf79312e36842d7c0d71d4a58b4b1244a19daa3de2089cf790a5214b496d8da1029a3de4052989722ea044c7488a5f1f1203a4a7b8f8100a200ec9e141139f0201446d08f79014a625c7c480e922ea0534a7b84c11d9200f408940079ef20294c4b94f71b4214a429698cd0fc6001c2508f911f123a448ba80e909823b24206803d0886)) (q (ReplayFast.packedGroup 6 0x104c31891469d4b0a1c02380491d4a27a44a5929106220dbc42688470f0a1fa4939832b06c64d240fa856f2e0a24b2752c6690ce2259274dcead12b13a462f98e909d2b0114023868707524a8a748c047009261ba73dc5f711c5292e34380450086011c52581f91b424a8c46e8829138936861d983a911b9292e021804717ea23fc1d98828948b4d7c51cd27d3025284ec018944941b1a1ca2a4a05920619f447849ff8c0a18924d9c5f53115260e02380491cf525ee1e08ebc916752949e79284913f0eb49ab4197808a011c0cb484181723f9a143c8b3050e3a6444f4287850e19e40248841008e262470c89812e0a4f5c2b78977131e3a5430289c110ba1fec31184991305253e10b911c91d7012453393d71509227e03e8049050e19e4459884100f6011c03f8081113e299cb8293d70a9a15bc2c98a850b8e17342ee85fb258e18144819833139a0f2416d82e51425227e4208697050e19e4459894f113e23ac4788e9113fe0ecc4dc89590ce26082475c2870cf2012402397050a9a164c2fd88e3140a23ac42f84990dfe410a44fc287008e012444f93d70a9a17ec47d494f916625ec4a788591365280688c86d8936721044d9861100920a1c0238a051402164cb8249b3a69621024a7c2871082012494686fb27ea4a4450693d7129d25ee459897b1365284e50986249367210430285ef050e19e403e807b008e012403f80813006253cb8285930a9a15bc96385c70b9a284c311862505ca0b6c1e489a7093226ca509c82124e628124bdc8410c0a17bc34b96ce92cf1a7c2cb86be9167259c1438045009219e426688b30a06517c74c8998916722cc4bd850328be3a64525497b80920a1c022886c91670a1c33c88b310be1bfc4bd8e99142528a60c0817f1f75284e1438679008a012426684cb0a06138c4f69283142525ee02280492232517a459ca050c36210434b8287004202049c686e926be184451c88b312f628364e28a8529024a444b148b3850e010c0238a0d138a22cca4083ad12c607d4b9389e6941b165cc1c49ab8cde4dca4b3c84112ce1a5c4239273140a26ac9af88411413211c9398a2928062822502c8410d2e1ba49bb8611140926ae0408021050e18644bdc4231cb1259e423927310822604a01897a929f2564a4089b8913f3a6c478488d8086011c024919f1fee0a248f54287913e276c5068287108225dc0fc89a72902252c74c89ed129e1424446494f8bce0c441b7866b302e1b6c471884d27da1fa4b9589e6913f3a6444f48e7809a501a44fc287141a239c2be889f108201ec04084a91356253c6d0896727da29124d5ca0d113e2104343899d0a063a94a3b884724e639c44bd948103f226aa752c0450092284cc838e809b43210403e804700fe253c4b38903142607d4247838f1a7e46824b3c57d108251dc427884d108e4f4c3c292731ce228e4942897b1b420c444b3494f929e25ac4fdce7124fa51da473c89f1082283434582870a623a944fd8e7111ce3a6450985051d6261f434381f5129d3a9603d807f01024fb42d984af1d3f010c024901724b611b49334b5f83ea61f24fdce9f1d322d7c481489f850e283474c8a4b13f63a9442c86fb113d3a967388840913f62cc44f4e9f8cd60114024885b10b21fa437d86a928be138c28184c69d034a0c94a8e7096bf217442d93d30fd219ac0228049297e1aa427184cb0d0e19fc4b54a459d022a1251cca0927da239a506c9e91082291451c848f141928e64208287148a3a6451c93ed11fe2a344f4850528be214437f884f0ed61f1c2f490430d0e25940fa88b9251202e4c3f4a3993d214c403d8047009201fc0408b5f0b6612bc24c938b24cd288e0fa8fe6850f3a7c42086cd00f6010c02380490102288c5228a6113d21a0c2a68ead0bba17ec5af84af050e23fa511c841008e01245118a390cfa1a0c2a68ead149626742fd8a410cd2140c75988ea9447210474f807b008e01240408a230cfa1a0c2a68ead133a17742fd84af0a063a944f688e313ce19a4759d49f108e49ccbf94ea58d9a010c02380491d4a3ac454282878c0a126480891b924ae3e2c3118467050e5d0a758c68b008a01243349477109a1fa475c4ea5920623eca3b8605093256aa511ce9f13c2288c74c8a66944719a4a3b884d0fd249dc5114e9f908201f403d8047009201fc040856f2e0a278451c8a611d3e29742578499131207e44dc948112b20e3c1b7921e9d3f01240239705147229844f08e9f3072299a74fd477108e49cc4208e711401210642089f2933b011402484cc90833a94544807f1d3e0204758867d0b662a4c75b884106462a4c03e807f133e0e3c1b79224908301fc74f80811d4a3ac433e85b31d662a4c534866b1512178c75b807b008625bc75d884127a61feca4e83b514a212bc4ce8499201e241c14486289d673a7c7608a929d633a9454485e31d3e2a4c75b8049153219a475a896f1d623accc099469109e241c52888c90f8e1fec24c80b92ef93b06348899e9d7725bc343804500923ae6c8386a89d6f01f403d8047009201fc040856f0afa5c145354eb59d4a2a2474f8a93153219a402380491d62604c42687e91d665c142b78363133d3ace5498a990cd22a247589813109e1fec2f18a692ede286a758c50514a13a9675289f29d5b011c0248ea98d063a9e2f9854c9d4b) (q (ReplayFast.packedGroup 6 0x46622a6c01d00722a143b782e505d6240cbb283ab0a9a2732145c01d00722a143b7828b05ca0bac481976507560ecc4e6896b0a9b1e3c34a8a2c88cf0614893428b8ede184c00e828b12d63a544cc89cd0763099cb7f428b8516007401c8a850ede0a1c00f807f08ce240c4c18a670bbe0ec41308267139a0eacb19822b1332171c9a4885d27021fecb8e89ff14f215bc4af43b1803a00e4542828b08ce240c4c18a670bbe0114024854d076220844ff8535218a0c9c91883dd2435153600e8039150a0a2c23389031306299c2ef876f0c26011c024976531760eac31289cd10420f0c37544678516007401c8a850ede184c366828700f6010c024807f0502098c2f281f5061a299c9018ff51e8619dc400882313da119c93d428b803a00e4542876f0c2601140238049151a1a2c2a690ab10c60a2c4818263077225ac336832703ea569c74b8a6687731fdc3b7428b803a2a34bb283b90515153600e8039150a1dbc2a68a67104e55c22a6c07b00720a1c03f830d003a2a143b78047009217eca34854d0a9225ac333886d8ade5c8c4cc48698cda0074b92899890c7007401c8a850bc627b2400c04700925e3c2a585dd2e790ec600e876f316a2662145c3ab139900e600e83b1007220044b5828b03ea3ab45334827878a2662145c039003a23041d88043008e3f9c05c89ec807300e41d8876f003a0114021987905160a248008fbb075a209c0fa83271cc23fe41e183d12011209e3b786131426251a145c3b1007261e43b782630086011c7f391b105160eb43b48879128e5aac1e183d523651da602391b1075a19f43b78613104e229c442876907860c4c375878f0cea1a243c048278086011c7f38045213a06440c291bb09fa446a3b4c76f110a5f7c45c40398ede0ec4131861f003a209c431803911d6299c748876914f11e3e189950a8ed30074546868b12d6184c4cc8d3f078a0c443c74039803a218c413896b10d21dbc1d88263008a010c01c804703ea4d143b487ab250a52fc21d886d233242747f383dd07c246a4b55914d028e0924606486d808e46c2431d5b70ede184c1d88263104e19f400e83ad10c6256473083c32b2e0c4c3d1950b0eea1a2c34982c914c2253c52c48638d9a1dbc30983b104c6209c1d68043008e01242f58863109607d45318fe708ce46d2425c76f04c6184c43c89471096448a431c76f04c6184c4a589a7268a212e1e186eb0ec9209ec3c88018ede0ec413187f78c26007474a89992dfe27322fac66b008e22348c985350d550ec600e83b12b6e010c023882912050ec600e83b1120617dc2fa8071151917d600e8043008e0ee441389cc87731a2c3b7801d2a160c4c1d9896a87630edc1d885f50ede184c46983ad11ba0f0c1338313106a542c3d1868b0d261dd447f93d511e90ec63b7861307720ec43b9c8dd04ce5bfc46b476f850e007474c89388b8b0edcbb245578cea4ad2234c3c3121d100e1d582ae8043213c36c401d803a100c281846513820a1c01044658bc2538a201c01d0c3e01f403d807f010211942578469133a1a0c2d98e9f0aae100c6f745578a0a12649324469808a01244364465808a012443689db008a012426384e3003a26744f486830d162784c3589d4880715f49d1402192464d244c0401d8042100c4b18671003a2904504937288071a1c1438021126a00742f680450092263c9a488590df628021b5c5ed0a4207d4201928508ca5294427876b06d62042232c46508e25f5c2e244038bda1fdc40087ab26721dbc426829308d25292010cead0042212c00e82870aae242c467892d252207d442793d3250a52fc2018287119e242c948884f0ed61f1c43185ed008a010c01c804710e602e428592891f5e0a342e1811d048e11e4493849b2821155e425855711e24fec42392732692235a2abc0210aae3a6c948884724e64d244c4455784c6184c00e86cd00fa01ec03f808127f64cd442793d30aae02e423392852be1155e9fd884724e64d24427876b003a098c2f6829303ea25121b5c467052500861438ead1d2a0dac425801d1d5a3a542f68613004223c44dc82630aad00867568e95004219bc3b993fb108e49cc9a4897290970a04425804928d20082425c921123a184c425801d0bda510c34a86971301248633786711d352476425801d050e242c33885f70bda010c0238827060a245c159831304c221cc2859818909717dc00e85ed050e010c023884b0786242c189956b060a213c423885105661f1c88386ff04c221cc1cc89270a4e2482425c2870086011c4258827122d212e1e289e512e500761438043008e007442589e7123a252c4718d7f0786292a6bfcead13c2179c143891d0086011cb8f8a4b904e269a4f2c043008e209a4ecc6171cb125de1389632909700740238049109639ec49f8021850e3a5401083b31b42368c46791c3121f099c6bf4021808a010c02388290692008446b484b803a011402388fb0766263c1a48021870e292a00ec01d0042279a2abc3c30da9008675682871d2a00841b5c92d122e243c33794fe80433ab44f08557134d00762f7828712ee1a5c00e893512c60f1430986712885007603f8287003e08ac03e804500860074010804700920204752911d27ae24744a589e113ca0f1430981f5043204e44ec84251fba43948c690952316212c8c783d506d6) (ReplayFast.packedGroup 6 0x12642488d6086d740ec8a782c122ad0a1e00e808f272a096c36041e3803a03fc05593950d8102062f9859f2df101fe00e8055279901f6aea8033084901ee1ac90c280e3492c803846d248d012634383d706920d3412981e3041d010e01d80e12ce1007e020846d086e50ca00ec01d133e010c00f854927f6211c88393fd0b89011e49893b327f9010e2a6801d13a1007e2a6836b0d0e0a1c03d8043003e011c024807f00e2245c4dc893f0a9651a42f9822b12e6269c46e830d138a0bac03e89c90b2622144de80b904323fa203ec54d050e01c448b804906d626e4a3488dd008e24fc2f989c505d61824343854b0ade152433487032a0101c61b5801d00fa01ec024807f010201c4a348a6a80e317141b5804700921bac312893f11e226249fe87a327061fec429867d14c201c452e860905d6122a33ed6590a9118962e285490c4a23c446b88e30cfa23fc3b3d3fd26fa49e233ec36b11ae0c5402380490d0e152c2b7854d0a921b2c14385930f19189637585c504ce15241b5867d1bfe0c3c3b4860905d6122c411928d0df61d9c9fe83990db20a440c4887e89170dac6ff8661070e1a1c24586248ed30dac2a485c50ee64ff49c188530e061b6233ec5490b8a1da4411876f0ee60efc9fe938310a64c0c334867d14c11dce4c485f3131d1dbe1b58687003a01f403d807f01021824175880114d51da62a4928d0df64ff4981866913251c0e2818e8c8dd715241b580470092177449f8da28cfb011c024836b0d0e152c2b7893f0be61524325866930ba2fd43d185932702263c4988a6e8a9b3a541b540218ed60082038ce9900e1152674c801d1531100e338981e86d715341b58e99003a0a1c03e807b00fe020449e8a991512286c30486cb0ce21784528849513e6116c9b9884f0ff6619c313854905d6100c549890713a2260c13397b314d5152600e8287127a011c024856f0afa29a42a489f30bf64d6417589068beb19c4c094403803a0a1c49e82e505d6241c0218047080516ce1df971e8a73565c0fa91070f010dae29c8e9900e217dc02493d70a9a0074143807d00f6007c03f80810456447449e8a99120e29ac4f9836b14fd14e62a6853900fa01fc2d983ab071e3ab400e807d00f6010c023807f01022a4c4cf8907119229ac1b781f5166e27ca2d9c5b30a9a17d475689888beb3a641438ead14ce24b44dc93fd114e27849c18853318116ce00e82870b6624f22e2c01d050e24f22d9c54d1d32007454c89d10bce4decb8f4539803a14e42d9896e86d71b2c131860f06d516ce021804710520074483807f00924f5c00e807d00f60204535804725f514e600e8a930a72153600e896e8a73010c0238829003a241c00e8287127a01f403d801f008e01fc040822b133e0e3c1b7919b239607d410c8a6b1d2229fa251c26718bd0ee633994ac851707d4420419784326322022c1f50e06565a01cc3150ea100763b7828b008a155c00e83b70bfa58cc13889c9078619f4530803917ea177c2e982612eca0b940cb89650c261e3c41a86890d261e8cbb48a72808b0a2c01c876f0c2601141dc83ad0ee50ee603d804300920204800923111c611b4257923a808b1dbc01c8197008a128c14583b904c617ac0fa87688947258c17588d2808b00e4145819700f60a1c03f830d008a234c8fc83ad1096252a022c07b00720a1c03f830d0516011402384a3233242ac19391f123f20f441d691c323f9128e3b780390516065c1dc807b050e01fc1868047244d0ee603d828700fe0c3433e80450086011c52e88f112b20bac8cc90ab1fea0c9c8fc91f107be229c0c5915c803b065c145867d00721dbc143807d00f601fc35184a3071e007418683b9075a14e452e88f112b20bac1b791e88a7300e43b7866b0a721534175972511a5153603f807d0d460e3c023896311f607d41b7919a8a7301ec01c828700fe0c343b7934910b61fa403e86a3071e0f14345957112c623ec1b785f4803b128c0fc876f078a065c145801d0bfa0edcbb2963305ca09c429c95711cc1128e14584a3075a15342fe89768a9b128c145801d00fe00e4040867d0d4616cc1d6854d00f60a1c18685c51c3215f48fb45c58072263a2a6c039131e0a2c17285c50ede0bac46b44a385161a2c0cb876f0a72128c17282eb0b8a23743c788d28a731a2c01c876f138a1e3c4b144a3851619f434581970ede00742a683b7094639843c78958894701fc01c8081051619f435185b30d161dbc30980450cd6177c2be95710c4a569c1e18825128e1eac25185388a9b00e43b7801d050e01ec03f830d0a9a2814c5888dc8a9b01fc01c8081051619f435185b30ede00742a68e6112b20f0cbea454d808e15f4ab89197078607d44a34197851600e43b78613003a011402383b530123a541a48369032e1a2c1dc898f1c32235c33585df0afa0bacad343b980721dbc00e83c503f2271446e97dd1cc1065e1458e953012065c3b7861311fe264cc0189c885171dbc00e828b1d2a273413383b8851700744b5854d051600e4143807b008e01fc375830d23311bae00e86eb151a19b401c8a850ede011c024886914ce17ec43685488dd7007403d8039050e01fc375830d1306299c3398a850bbe1534145876f0c26010c02389990d2e4d243c7885d139a4f4c3fd83ab0a7a189c7f0846d13d91bae2a6828b008e)))) (q (q (ReplayFast.packedGroup 6 0x64e480819315062a5c197885d0f8e278c4f5432f938228aa0c9c03b007e167c2f98a971fd6265c49b8263052662d43b240638be227aa001c03f007a24bc00185ef11a219c446a83111c9d000e1c887ff113e00fc01e88e50ce2000c36d884d0f0a21f4188832e800719c4001800100c6019401d803f007a524442688510f0a1d14197833111c2064a472c9610b3e17cc4b68feb12862424ae186d891c30c441bf87930e7605ba44fc03b007e00f447788a512ae5294338884f109a21443b587850e8a0a4c197819304c623823ffc61f0ffe227a470c92b02ca0c3cba4489f8db221443a2884f0ed600ec01f803d11c2252444582930ee619c4727819304c2246c18781652e8d21de3388e4e8f1317843b6d4e313811d0e1d7853b007600fc3a183b30eda27ac47089a50bde1e223b6c03b007e01043b685ed0db2213c3e3876b141211ec2e1829311c91db601d803f1396240413285f105261db43e48a0914211ffe01d803f008217b436c884f0f8e1dac23d85c3052623a44f188f88f1309944a386d88e870ebc29d83bb007601043a187890ffe21dc23a848f142121de3e187cb14564cfc50847ff8bda1b6401d8041109e21349e987c70f0a21dc23a89e30ffe12346b789c312c22276338889e8f1329244aa89b10f1222723ffc8a50ffe26da43bc9890bd21eac4b447ff94ca255c3c4c67131821e2444f4743807e00f44f589491436269229dc03b007e00f42ab83b5075a14344d9988b285e172c2ee88770e8614ec13282930eda1d14ad181928a7726944d889c3136e14ec3ff89e3807601045024989807e01042f38a0092bb167c0a94947ae420a4a497c5e712ba517a29dc5df0a7523ce01d804108b6178c248847691b720fc99794029163178c2489786915b0f144c4489f807e00f4bf44877807e00f446888ef11b619cc18997e30f551d0e01e88b1110621dc45285710626251a29dc03f008215c429d43af947a22b41d7850713c50ebe4f18a7d075e29c4501803b0082123c73892fd08e90ebe1d78743113d0ebe1d78a77007601043e384750932284a44fc8ad075e29dc01d803f007a064c0b2855711e6227c944876d0f924dbc501489f875e29dc1328263137a227c4974a13ab5e29b2371c6750a1a1b8a502c49908e91eae01f80410ce614f21d7c7ab11e622b42f78a03144a29f4a0188590df61b6428589e2874b17ec13883af074a082cbab495da79e28123d5ca130f5626f41d583c926ae1e040cc941c8f5700fc01e87ab12ba19c4189832f0f0a2134ab585ed13c51eae509980b14ae179c3378a050f5621349814a1b8ce20c4c7274a13940600ec01f8041125e278c2f68a3d0a0a58a495d8a570f861f1c427936128ee191c3388a7103ee25741c3940f1379282601d8041214d281601f8041140319bc29e49f382820d644b295d325a927b6084816a93d3038c11c90c1261910961188233011a00d4212401d803a4e5a2bac01d0ae905ee00e817a93cf00749e549a9803a26a24f2c01d2f15278600e8d8c8a8b00742a24643803a190a4edc01d2535275600e96dc93a300749ca40ab803a02aa3fac01d0fe9273600e95c6939300749d449c5803a4fda4dcc01d24dd0bfe00e82fe935f00749d5481f803a207a4d3c01d2725267e00e9330933b00749964999803a4b624c9c01d25b9263e00e92d0806f007401b408f803a023a4c4c21912ed260e80082892361260660e83c5078633da4bdd507000d25dec64932f306d25ce118947104a21b1a4b7d89f260925ae00e8451270925960a0813091c717bc47148dd86be23722d7c1090b5d258e2f7897a808b099402244038626100a4acc6cb2669253e3389816929717dcc1749478bd65f92420c49110811a9602586a4928b099452f493f8ce263fa3d2c3c10f4924f617d89ae8c9f184c327493982ea5e623f1c3bf2895047e09e811e822710bc089467d862e19f203ec44700f90b4e16987e2926b08dcb57492d81b65912493c6051b09248e06c988e92431a1ca35434b8d0e0d2a1a8c68706a10d36343834c923b0c141d59734922f1a1ca14482f84da20ba1cdc6cd0735243e338970e921719acabe49078bc65de2481c01d08aa096c9d542cf848a0b3a08fc105023d0016236800b0e2a02f40028011003d1506343854091ff11b443948fb8df64a34189956b0b720e4a47ad5c326c123c600e817b26e923ae0a6814b0d59238e13295bf2605237615f82392a710d3e343834e813b0274b4948d7803a4b02469c01d160d233e06d9642883b1c7c3dc80cb00221072464c5df0bc234ea460c147064e0de245cc3f3085e101a453c15b2869223601d80e50e0d221621b804101d2052c382487fae0e030415280a090f319e4264487381c2335a436c03d00763eb2434c5df0d1e139cad2486389ce2b12425c6070ff61f44248941a9083116c3038484904f574c09b480185860b048ef47f7a0ae413415f90648f1b1e34728850716d11e36282850b16951e0617a94af05b24bd4b7147738bca098c175828e8edf099418981f50ce617ac427884d108e4f4c3b58785220e4a1414798af052663fc1978399087609140c2814714e91da626b93408e070c441b783b88dd742e40c590008cfb1a1c1d7834a8c4b10e420245c5a9de4e6cacd454d807e535a021c18100851526343831b06a104ce0a181328917) (q (ReplayFast.packedGroup 6 0x2f4a504c6cf16d62e345c093fd04ce08642f1869b0dfa2e12502c6e3076a29a2488c9110aae00cc34f8bca9223210c3b28b072b5e5db2421c6e3075a155c421890d940a2822421c6e3076a0eb4ad78557121a14345628033285e210c2538a4b2e8a067434f89bd1222295c528918124ca40442b8818f1519244637183ad2b5e28946c385711555243637183b5075a56bc351850d26022b14a1785c70b9205cc537890d151230441e08c3c921b09943678a7d122224341e08c6f18e6315c2038c4c94fb1b3c1e183bf1a86351c69384071a3123be045812b11dd00ce98085c90a1a50bc37183b5075a19d43fe8033166e29f41a9840c966f131426684f72cd529be34f87ab0ffa00cc190842303ce15b23b2c6e3075a206c3b28b371b811d9658386e3076a0eb4ad7855714de2b14c08974516da1d946058c4f318631025b6c4a71606354452580b920051d9656281650aae56bc37183ad14de0e5c9c18861262e194434b86950eca33fa537cb9b16ee2e9c53786970f4f1e9c9fe476584ca0e4c9c188610eca2b0c5778697113d1d96371826507264e0c43087a30ed60ed4ad7855725124bfca6787650ea207d460547658eca1d4462c4b378dc60ed41d6855725fe38f46658d83169601145f34b07836a2b1628693010b961402560c03102552aae37183b5075a56bc2ab8c951762361c61a97ed14492a6634b86930d2a347a549c515227d29ce1898a7294fb1b8c1da83ad0cea4bfc54986b314f92a4e37192ff089e562c1da83ad2b5e19d428685012d7a06d41f692870d3e29f252ec49914b92a3655d8b0915425fb45824a89877e0f0c6854a0994122ec2542c1850302423a541c35b2a7929fe8b092210a2a487a53ec3ff2b3e001ca004a7980560c8253bc7eb0a3529d63e3932294e70c446774a7180ae094404742cf82960b3a537c6050c262dea536d2b72d2114e6189853894d71d8464b4a698aae1d845c14a678c12181c3018c4494cb31742488c4094c712642478b2a94c32d1458a84911649297e1e28aba94bb12445e34a5987724fbc9424a579b1e30aa421c84318f5294661783c519e9292e24594c91af9122e2458d51092a3532524d127227e18848a24a41a35a0a247fe490d921a30846008c191836305471c89c0947b343c1e08df2947334ac1e08e44944b250c6ca41a18b9a171c0d04a0996de0f145c94a05940a282250dc041007e00ec7f2481b9036360c69983bf18c5206e40d8c29078a33ba40dc3c30782305a3b0c5571436216494687612b2e56bc5de8bb7062661745b883cd1766129c9954761943621743b0830f0622289467493d32b5e19d41d694170dc24b0c6838c110b8e340c40d89691a0928962ab8b948ec3155c5128a1b147a1d8442e93d3128626f44b492ff1aa51d86ad78d57075a28e4330876094734b0c51c8dc2947b28f434f852b287e1ff251eca3d1286354a51ec69f143628e69398675145b17aca0a4a1b943628b451c8dab2b5e3694302980319f928e650d95af145a28e4ad78dd30bca565c3d1876b220e0c4c2ab86751b6a29046e6869f147a505461e8dc70ee6164cc4c4a41a7025a2c97f8dc6947b0c8c33a861b0d3e50546e3859330f528b65168a3d1286357251ed5af14731844b4893170d2e341a516c9431a9928964a18ba29437155cad78bbd2d222f0a019c033006a0c82509c611262e60dc9a186971a3d28265d083bf16fd28161e183c116d9270e46b83ec934b270c5d483cb1349280e42f86ff256128060bc899e93cb1264a7549cb8ce253fa4e1cbed134a2e741e68b7904ce184cb7f49b783a607544d449b388c2118c01b49b18632083a4d2c9a515562ee42838bde934b2e744d28ba9062a2fb41e0869724a214345f58bb917be2fb42f68aab2f7e55ca4d2cbdf134a2fac5f68b9d0d2e05e46978b8b17723cf49b9884724e61ba43088bc8934b0eb428692a8872f099c1e18396932f11844f2479f8a3a1e7c36c496d8cca13141ff800692d315c4a5f45538d1e4c443f494b70aa6133c3544171863e05c41d049618c1e5e6a49bd53f00f224da4abcb4b16c612645904937926e02aca9f840b278125561b786910d5918a62f184990c5125264a4822a90371a7c9e98775297e520c40d8949849e0944360481b842e08ac40d83bd073d20b6131882c928f4cf41154943875a4db249bc08b28d924be12b825d069d24ae2f1849930c9100e1df8402923728e44e049098c162112480c3131d3923e62c897c491df5c2426448e98c161814a4c48e5867e1f7a421c84307820f1460145af81c206042d748dd91ba55d2424c0f92eb11ed601d80e326c914ee026970108664fca203c5230836212200bc607092a14ea004c009002e01bc3da840691c35a3c236954291ab04240b648d186d20ee23b0c675255502962fd96f8801f091c3b0400d847254e438e80c9001a003c052413786b204da44fc3c329b521f634f85930cee1b023ffc4452db11d9663287651a6d1eae34f859b06a51d963098ac08e8b053cb29474388a612ba339c55d258900862f6850b00424a221b9c0b90f8e1dac1b984748a77145cbc88622875f07540e9808e866317c43b587c701724ae2197c2eb2ea9064e2048127006d018e09580310419000e1d7853b007e00f43a183ab0752000c52489691202018c4cb8311032629943d586732fc5) (ReplayFast.packedGroup 6 0x198418792f902a65aec4de8aa103d2148c10c89312f7217bc13181dd24fe0d9c1b082c9059610d41fb940d02820ba404d94f30df21bcc334810a86e3184c2f083710ade054c57e92e315410ce618b80b715ce2c3c3f988590df60bee537945e816f0c5c05b8ae705f62aec1e28b0e85f70c5c05b833916160bec334866b161a618458242fb816e0c5c58180b7062e2c04573833916161a4417d8b090cc2139c58789c110b611f43ec87e90aaa15bc35689bd06b251e4a20447d90ba1fec1b8d59915f90ce618b80b705f62c240198b0d0bc22c3c302838711120ef418c86610cba1b0433d8455067242f44e4433995ce2c3c34b8033161a22241f681d30b623dbc58242fb862e02dc5738889077a198432e8b0f078a2aec17e82fb16160e1c36089b707d90bee05b831715ce2c3cc3c8b0d16062c04537866909ce1a5c441888728a6146c28b80e915fe39c4249885b06e251f2067cf8b24f502de1de830f0eda0efc1e08acf016e0cec19c83b3076a2ad45b482650bde033c2ab8b670cd24c0c23e884f109a05949e993bb0fb21fa42b380d305f615bc31442fb919a0c6418d803716ce1a44330865d0d560bec26584e30d5a1aa41ac98e12882103c26f8b3e85f72d541ff83f905f614da355c4090a95159e5b3865d0c5215bc2b398e12d7663722b3c56f037e04b43488661061e186c2b39441042e103c1b28b3f0d4e137a314cb690cd22d2c93b8b3e8aaf033c3b683c1016e0ccc1df8acf077a155a2d8c5a10b26168c16897b1011d155e46686610cba0fb436086c308aa13dc4e440cf8eda0f0405b83b3156a0ccc46686610cba074c0ea855716c6033c4d486c08aaf1db41e080b707662ad41da8b690bde2d2c19981d303aa16c498188510dfe187c0e083170aae255c3c6851c85f3198432e82f88b632334330865d0cde19a45aa8b6705f31b04a1385a3011d02de3b683c1077e2b3c1de80b705f22ad40d3878085f302dc3b683c1062e19742ab82f90a061e342d886e685f30be43b683c112ae2d8c2f280b703822d2c3cf8b692b5a14342d8c5cb2d790be605b876d07820efc56783bd05fa1f6c55a80cf070e0f9a067c76d07822d9cc3c8b690cd207042f7930310a21bfc18b85570f1a2d2c28e848f166102de3b683c1077e2b3c1de80b729262ad205bc3170aae1db41e082f916ce1a441df8acf0be202dc5b480cf050261e44ab8b6316ce231c46586630cc216c42b785850afa63743148b550c36159c1a1893705a6458c35580db20bd1aae8b18371242516c691d84c32489033ec3c8b6316ce0ef446686630cc219741f2952d06d20cdc1a183850c5229e441287e90d561abc33584e316aa132c2fc93150b6210249b5861b019e275253cd87916c62d2cc338b308dc704e40df46298ade15f4c4240b784ca0c5c2ab876d07820be45b38691077a0efc5678b4b0cd251dc427884d0ed61fec3f480b707d50beea2098e0816f17c45b38b4b118e232c17282fd05222d8c05b862922d216142c388eb26cd0be61de876d07820efc5678b4b062e198432e86e3070e2da41f282e505f60be417e82f516c62ad42f082650aae255c28286d9109e1dac3fd828f0c52189c0f4856f0c060d243628b5d02ba2784a204863870e0fa23b6caef0eda2bd44318af915f60f0c55c83bd14f22ba45758a7d153e2a362fb83b3300929f630885ed04ca211436c864d0736213a53cc31714f11db6431876d15f529e628285568edb2bbc57c85e115d214143b68aec90c72bbcc3c83b5062e2bd457d803315ee1a2cbf9885b0fd22bb4273886315e212ec2818d550aad29be2828afc94d70cdc9694a69a30a061c8494a6784ca17bcc6b83929407280c73845458cee151252bc41b107e61642444a518a5217ec2ed46d584ca1b52512d10724e60c541e095a894131a1cbcf4a058bde36f249ed48b26910076029801c83c307841064911887a1f72477c4812d52555c20f45438a865b6cb31484380b21124970476581f2112c0ac95052e0e587c047802f040e57b23b0c0f90ab7112c254429783be156c227854322f2562c14b475989aa04149e347518c365d4a387d0832226062c7e446dd805a29e233ac1e7045d155e5748b2107822bf20fbc3bf15f5011627b84f525ae5cca01cc48f179900ce01c8b072b5e129c37183b52b5e155c33a850d26022b14019942f03425d140b981b30d3e24f4477805d11ae4a1ca0589c880732c1c37183ad2b5e210c25380391496493201ccb070eca210c50495af094e1b8c1da8675122207dc36e8a6b008a2b5463f8039195d0116acb87a30eea01145948b2b2efe2baa022c313008a1d443ac46dd84ca30dc55f8c07188e141c02295970932492c62187a30dba0dca0fbd5af094e1b8c1da81f7140a1c3c3b08c048e1f183429182650d9e17c422d97f50e1e1e8c9c49597267e3022502d5af094e07dc13286cf140a2b1c63585f108b6123c9b78a671ee24aca504c69f006507de13286cf0dc60ed430a8a050be2116c2478f71102207dc3d187c32b2e4ff49b78ad0940b1b8c1da95af0ec231f46509833194d244636795af094e210c3b28b070dc60ed42ab8a0512222824512845b14a2099c41a87a30fa25dd499f85e317ad29462478a9d0a0e14349254a258aae2dcc2ab8b970dc6210c2ab95af076a28144888a09106a4e0c430869b113e))) (q (ReplayFast.packedGroup 6 0x3ba4871800d22a93bcec4683ec9ddf4604808818b21993ba68b090e306b64552534cee914d2433c0c190889d5b05fc89a4147827a051c87d4b6d96da483a73cce9b149239e40bf8eac9ddb0d9c340499dabc62672536c0e714d93a665348e9924853ba6534817f031a450a534ca69222d3b8e0c290009dbb062c7e84621a21e43cc310910896db47242a8920695572db45554edba412478c90f910920e603740a0800c9db30d7c1ad92189daf4414877835721f53b561c3834a9da7042404c8eb5038d3b3eb0f82ff22513b2670c9166897f12fc2694ec59fea405c31090109d8701e403a84f89d8342ac868862121990ab606082ad01413af6343833f0d813aee12293669d734994906862124d53ade15191289d6b4da40b64eb38c3e14ac29498e91eb53ac62e8850081e303c41434837aeee20da756d0ab0c424342752d181219a05fc89f4e9f9d3a457241bc837230939e65248e9b02fe43323f2c7e5215520062ce808e8fef20043fb8e7923f53a76855817f224d3a6e967915c9d3306340c190809d2f05047344e199c323ffc0c091329d2b4b1433a834e9d23063c7fe4e8d82fe062c7e5434986920d324d8c27d006d0d264d883489cf7265c2804e79858e47124cec663133939ae4ea834c8d231a3c348868d1a3d39a61ad800c94df01345374c0d86320d3a5f5cbeb181a464c12191ee906f20dc84381811f7139860b1838e9cb3306c2114e4f811a550271ad3e11cfe64a473c817f1cf938660c781831f8d134e269833b1b4506467ec819122f9200640087f69bff3edc0c790c8856f17242eb82b69bdf172ca3a4dc38b8e5f225d4cba92ec206340c78fb097533f54bae908c96b3187c5ac4b7b96f62ea26dec61f14c2298c24a8b1096b358545ac42a9888e10a214cc299055136960c28fd89b470574a094da18a42148c72b4d8f8c0a64026c6c683319e00da6c2c6832a9d35fe18f80369af734c424a8d1692ff43d4908835f23950aae4c2849512fd0a6e155829a9a7f172cbc04d058a6e2f8a67ec3fd006d33de90e91b7064e432a1fac5e10bca0fd266bc5e12b565b1263dcd7b1cd239523f2c1450fc931ae028804f0096412a632c03d008200ec7da4c01ad2a548c6004a6f80a229ba5d4cba920f6050484546af846a08c43574beb981a2faa005c4710015317e027804d21b5310e22384f892f7196c4bd4c37986e485c881835b23b930de61b90f706ae43aa61bc35906be473a60ec65d099906de04c81b6933b045c4ce4c1b8a5a500260ad5c530a64bb25e6c04d17992f7e0268bde96db039c5b64aab95562db25bdc14516f5304609f97cb038d301e11f824522952aae0758aaa8017002c6038010981b091c11f824517da469a008c0410e121c542389673002250ca603c7152a99300e6019201085e4812601c43b086a47fa5f5cbed17d53006297866497db08d4aed86ae97d70904124919697bf014402790e8979b013c02590269797015c126808e93af126424a89d69793173413a826d294d2ee612489828aef15dc5f148e1886e23825d4c147028a04f486e4b9d9e8a199247fd1271fea23fc9014b9380ae023a3bac1090ee92e36102838306910df61ad837c97172e2c933843524bd2e2e21f843124c12e0e129825906912dae5b5903901b23f4a5c0cb811706039406f8f9c97073f6406c903c9703038407480db1f4d0dc60fe834e86730dc419c4b7b829604fc83e4b7980a603b40474b73a4a2144c9264b6da2b253e482945778aee38d25b5c0e101b63e8259bc45509f12c1e2899208958f2a6498b472b848a1caa55fc61b2f051cae0a3872b0701299630f95bb14ca30e2555c0dd20792a760158138950705140e348dd827e237253cc289134929be025902894db03740718f9c826b041409a4a2782aa59fa0dbc0cb0e3206da4f9c52f0b92198ca53834e802b014400a4983888258c24abc2bf0586406a442c7251109086e08489f28027004c10d45fb8bf6251e33b929e928b3fac17e805c926f05140bf92eb2a89231e4198887a9be5492441c44702ae13e23edc4d5144d1dd61ac96b682271204b549557022502f607286f90e121c6438a9685091e02f23b6c04f009640da396c72d23da08fc8d2472d848209148ca46af8d5e1cb4123823923a11cb635791bf047a47ba357c23b049209148e34681a3a608e48f84629838e4edc06445b18e5a22e2250c4a11619159e4f084552881155e12083592c9e1e4c3ca872f0eaa58ec0984555827a0d6403d95d306f114de5fa8499092a369a249c313128a5f9c9f8447da1a639aa006c2c10019119e233847d202a11ac805447d88da11bc92c4467a4ae4044238926487ef4164240920686e3408c24090c686cf09041229198800b10dc0024361930647e219cd0af2046422483f90a502822a0a17dc4671fe90b260fc8b6282170c5c0858b0d0a1a1a02085c31716060c5c5878ae7016e198432e87f310ba21643fd86fb02162c2457e94770a0a566424c8b0b0ade0e1c36284e314d9042e0858317016e2b9c58787f310b21bec16482fb16090b262f98feb0b3e2c2ca3b8afc82170c5c05b8ae7161e1fcc42e87fb15760ce458283711612042c2b7859103bb24f44de410b862e0ce4582865d06322c3c05b8ae70fe621743fd8abb06e22c242f989470c26216c9dd93810eea1a5c3658883110e) (q (ReplayFast.packedGroup 6 0x2a64376508d89da13a47184a5185ea09b41578a512f55064e5008192a0f709dc1e496c8a02b19ec330929883fb07f41a54def8bde4052622d5891cf518d654c821e898f08a416e421f8dd24ddc30886131889080e94083c1255a2ae20c9d0951bde5f640c982fd0c6a18bc31b82030a02018cc5e844b27b6087a101c6370c5e18d484e98bd08965a720c9cdef1b1a140403193330325018e0318878832736342808463213a172c6f797d9043e1a0c26284c9098e265c0c986a104065cba263d64d07dd087e2808463257e118405195ed098a131c33386870fbe06fc1de90ed20f63b24b88821f0db6564c42398db24e62b449c68ae4a0f714247e890912e2241ec84650eda0ae3b2487a90eca1ef3ffc4919060a1eb415c28390ef9ab6629c6ea5057961a415c5b250a58cd2530a111c275044537be18283471b1a14021a3c5f70ba21184a978def1b22212404196f32cc6131426386590d0e0d1c0954e479c8e429401b50ed8f1a3762875cdb309ce3752874d59f2bda18f2872c7e912aa352a852c68308121312849c6950d2e346a480c6cf12011d0e84990a48b5b16b43a150d39fbe392a867c5071b65425684a9268a19b2ccc5928b410d2a1844865c5e72ac9432633c84c4a18f43042f786d50c22367c2858b24a1832edc2858aa8a16f2d042858db6a14f17b4b2e50a5a47a459c28a9238a14326a435f509d81165722031c46108c619e426295ed0896020425480850106018c1018192a127424c2888513246d09be1378036a12b53648c1850f230106de06d81b6a12745942879162a06340c46c050918f1a2c82847c0f3102542367e88b1d1f422b848038b0aa117172c844c5d10c7d05ee2eb866302f64ca2843cc792762366a164c2c917e90dc618c837085932c241648af4a0bf38f46bc81f91a51415ec518b68a06f360c6658d331c8a417c6314f9d860a0f3481b83cd1f3940c682b8e5094c7298c58d502d9b8202e45f3501f9c9635f40fc8d2c9f4b2d2c7cfcaef03f22c0a7c3cdd3091e38224abc9571f0e0afc1618f9e9f0f3e1c7d2495792ae061480f82bf058640b280fd0310582447a4abc95721420b0480f5085987a2a246ae50839a620dbc66449b1822e0c744d883a6a103001c238846b1d1541bebca8cc89ef33de421d842f20dd3e76136983d0c323e7283fcd81174e5f046b0507b8c225972533c6ed10b24a3437d907b20fe23ec5338b88a0ff3324acb8be4a0f760546c0506b88aa114431e506997ca3944c158d81300634c2832c45508a21902111c22305b93e06003843b085e3e0282fc36f0fc5415e0fc8d3081e303c400e863ea0a70c54696504da23a128c51f4307a7065b42180c301060e023a825c50928fd410e2f68505091e1e7a81ec3ff27ad40e62f69442a06f1864814c0d1295d409e28486d2a037337480a98189013202463050158bce2692807c80d1a8d14e62f58538a017213c3b79508a00f18442f882652b2e543c9c1864d2809400e1c583ec8e375ac438d892281e3014c0784fdf9fbe3ebc24a8daa9fef17842344fe98bc24c84ac24fe78bc24c7cac24fe5864e46627efc4991f5d26fe4df82bf0586413a7eed1f121e642ac2aa91fc91df10c44774fd9a17e40240c2913a85f70bec8554fd383f2343a7e8cb31165a2bfc0fc8aea9f970fcc21784209dd310c49b34e699dd242aa524c1e712910ce619c817f21b244ac81a8e69224120ce0c28a48883b20cc20e87349f8f04fc0e34fbb8212581a5d8c2eb176120267288d81199220247214fb99b9e0eea002c0e5000925be302896e80930f4c02444d38cba134a4eac18313a9000e3518002826f04fc09b432f8bca0cba453c111114d3ede2f09866918309044604fb5846e545a5c6c13d293504d609e81348d570ecc5c645a38d061aaa2a1c2570a8502962d180a49f63178cbc346858be21a120f1c45103c5334e3388cd29b9f09b46e7401f81ca007a007c0eb001d39be3388e6e9f5f37cc2488dc09f5b3f44144911a9d1f060c0c08e8e9f4f0edc0624cf78ae233da7d0cab1154207e454f4f9d94e20b6a7cac1b507d92fb68fe90f306b247c2212c55f08492fae5f68bea9f23457482080dd0019235604c88d49f1f0d641ab90ec9f0f0b047f64f79a0d610d48344f738a263dca7b7d5191e41134e33184d29ecb2f9c1758c629ebf4334926921f30c644226a4d7db0a01301e60391490482455a4c0c9811ebe36641df8d489ebf260463b4f51b0ee23327a7d319263a27fa2cac7d70b2a4bba7a5c5c70b9a0b6a748cb490bc23d0a6ffd2391d22458a6bfd6ef175126ce4d9850093ab06240c38fac832327540c8909093ab37fc0c5818d2019081e4ea83bb063a35fa052c20701493d16ab486269e872d2c5618b4908d22c0a7a0c5070a1230ec5448d5a9e7f62548c290150302450a79ec38707dd3cc685c818d22d13b6e06f80eb20b13a6e74d8eda9e435ddcbcb4edd81c6039490446eb8dd645a2514d37f14523b748444389925e0e24104825e96d7090411d919094db29b45b54f1f887610d492a4f1da286433c0c290149b4b36948428e8d222936966d28e8d03023eda6d2cda521213a6e88491e306b6487a6c6c1b507d536165558e9b1d82592c31042019b0a08046c64f0381b603847d54ef39de60fa2780cb9f16fa08645f84ee983163fd2006d15d2082) (ReplayFast.packedGroup 6 0x54d47278b3709721584330856724ea0a622b0d74905310ab60ea83e1034e0b6402e819d02c200cc25c8f630cc21a7c9629749069e3ee212fcbe30aee582a052c07109f602941f0819d034e068c0b081d5158a097c5f19535096a393c7618b3720ca215425b85c5018a030495e83b3054e519c15685608c3b3b04310814721861cdc39a879b26ca3b6c90f88c12371158680f86dd1d661992156c5030cbe0ab430e85611d36407c818881b1f5e5d8c85245c58b8a271414c92bd175a081a2e2c66113620a6225fd8112cb90a6680f83891f49097e0ce81d500e213ec05283e1034e068c0b0829904be12fc9ff845514e203140608281257a0ecc153881b0dba1adc78c8ea11e763b9c7958ebf0b8912fe32f869f0c3a0ab615680c4853319042cb8fd3136d097e12f816105320c745d693ff133a1adc25a831f097e26144518a5512520f147ec44bf88aa023c67e859d05510a661f0816127fe1154538881b05322d147b38c5c85333f646de8f5e84bf2b141f081610cc2197c34f86b105523f4c32084b509ea0ff404789b11036097c1d9834f093a092c7f8838912ae317212fc6410c3a0eec748829904be085c1c48e4b1bda384c4bb956087133b044198ec4814b12e4038c07107c2069c0ce8eb11a9101c674c80a5097a0f840ce816109c64dd425f86610a02172c22c85d921160e9c0388be3166e4f6c2338dc11b7653c46db40718cb21b7c34480710d62251c8a5881b30224c5c42e8f43216e19bc4b78b450a1636ea038c6b10c821ac475c8e4b18ba36ec69683c500e10be6928910d2446483410d9142814b3a641f0819d02c2075428080a50bb22f8ca9a844d08ce30741d38a50814b2b14280867909ea172c2ec84cd2b1621f47e9808f05f24cf40528389074e0eea7e9ca3f1442261452a89fd115a24a27b3c9571fe13d8ea138a7127fd3a660ce80f526ea5af470cc5cb0ba25d626e1d0652a69362606c953c87cb442c8c19141249e48841ac83e4988b08ec12291c897df3c0c06c904097c30c14c0d4bad84fa02b2549c255041929e65d684e7174929765499116933f3f6c28a9010919f46748d58a791ff521e604a80991f551f7e04c962283c357140f04149828605240a7907c84ff0794166827e8e271784a5146b98d721acc33246678b9a174c31e40a789f6029c2ed45af91aa52e4a7d43e5a21616bc80943d7ab6a129a0e8c35912c9064e05f806380c6250c031911b032607440314347a0be407c335857d0c0a5fcc6c4885d06d21fecac783e483a300ccbec86e517c65d142538fa5203e29446ff8a4b1fbe12447e9416fb0221ba2031c19300c621e40b7899f226648f48b3814d068e53747648fff01c202540e887470e7644cc0dc816d021243fa1a3d167247a0534899906101b6073c3a38719125a0aec1a381bb07ad0d1e899916720c2036c0a681cf0e8e1cec87f88d501463b220b7c879133e05bc0dc819300c621e44cf816f050244cc8b390ff0e2659f47ff416f8326018c43c816f03760d1c3ef8e99216a44cc91e916720c248ac5a58b0302920f0c46743478326573c3c08e9910360d1a0b7c87900c6064c899923d22ce3d8c7b390ff20c2053406d81cf021202643a387190e5e1cec49681312cae581c0b793fd062a48cc34e84d10f4250e4418866709890d1e5a48b4b16662c945778fa5158622b45f18b43070e5b346228b45041617841a34879836621e40318193140206d491e916720c248ac0a680db039e1d1c38c881b05765d1487b4879836628040c98063036a1e041ebc81b24550d1e5a48b4b15de2d0434b866f295103565db8a5d17c1027e2f38bee80c7027c0c980d5133e14040518dc317c6018c24e82b59c323f540c4911080c7432423085d10b96018c31c859f2b3d03560c9809f133e14042e585d908c6370c1a3958d17c621e486495cf01aa0a7c86e81ff2231035628084630bb2172cac684612192598c15a82f506061b1c06a83d7037d4376ae785d90b9656348a598111b862f8c2e884592cfa03040df808701060ef41e6958b2cd65484ba98689262e21648a590dd1d22142c6a888fb1935437670a8df11c9236fcb1f8e42868f0c141a34f439b0236fc63095631c75027e500809e9c8f063c8b4449d96962aa45818b4530662bba04fc193013e12740da8e4721ba2ea45a58b3315522c0c5928aef15b20f04c614e479b86218c5f14dc39f4a40c42858a519aa237040fc8d00901f3e945f1449d94021274343809f0326132440782f5036a206c917480f855e0d040da83e4893b280404f8193093a0bd40bb817302ca391c40790b70bce3d0c2858d511b8211a461c480f9b0239449568c60893b13fc6e1849d0366294224ec2af03d2064c0da83e506d2203c5d48b0316922d2c56c8ac3078612728a6c68f1c2d452e3c68dc0813f027c0da83eb01ee030286ed2d307d13a467488b44a0ab050c0a790dca07f41548ad903f22be438474b9152a1f3052c09f90f8a29307e455c51478786473288dd35b0a01064e0c9909494c736f4531511990f2445609389b28327064c253510f99aa2cea550caa107822a7a881c6950d2e2bb287dc5e10bca2aca87aca05154d43b64d58b1aa13b2a6437442dd9fbe3e1a0f0c1e105b9415684e80e701b6415284ed15b01ba40fa5dcc14f17713de60a090e09807300c1608f78a123)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60440b984cd0dde60341e28658899b217442c876b0df608047248dbf304a2f92100c2010d6e36ea100d6c52b0a142c64d41e780661b34c0881e7077a0f340b986ef10ba21643e887fb040235f46c08d610916354467785e10a16116c47a82bd0c8e49ea101c859251a61720f3c1e70066080c23fcd7d1ada36046a889c10a161332101c071003e603cc0880330406384c70a8ddb1b5a178428584830922116c234884f02e61f440bb92a1090d080e038801f301e129cc0880330d2a080c0b98561140205dc0df967d08fe36944ea86e92f5a133642c86fb090511fe27b84b926ea097a0bbc1b902ed080e34a80330786227c100c859251a080cc2e41e780e2129c019820103ce0f340b9820321262992101c64b0ca60c546878d01260e34c2100cd7d091644fa0f3c03303ce11fc70a41e780e2007cc0784a7302200cc34a81e7037e59f410081730ac2280437488590df6080c1e08d2d1a0234c42f08c2c89071c4c36c420389ee3b9c12f870e84030f0c44f8a65222644dc7e488590c965eb40c794b083cf1a5401984e3025a06e40bb81730c9e4d1c44f417789ee1584500861d0bae173c16f417382e63172038c07102ee05e45814177836a01c40bb8b4b16661a540d98165003e13d427b88a3134e0fb435e8aef128a0c545328ac282ef01c45a2817900e22ccc0d981b502ca2c0c5a58033169227042f08859251a1bec471956b15522b641d98781040505ce63089fd189d01c6019817909fa079c0da801f00e205ccadc83bb1afe0faa0b9c38707da0bf4494407183ce06cc0da93910bee05dc0b9817909fa19e427b801f2f9e0c141d983ed245a56e440d86bd071601c41008483099a5b8432041e78066079a26dd0011c8e490a0f3c17902ca079c6b68e151c2e11fe94083c11a35079e0b9817909ea13dc0d981b502ca007c23f8a431c9635f44e6869503ce272462e89a1113d079e6be8a010ffa0c3c53281e718b911fe0bc84f509ee138c3fb82e50ca226d46c18d811ac2272417f86cd30221a544e085e113fa2e9c42e885b2aca098c3fd87d90c92191c313847f09b519463fb816511da19447288c610d2a4eb453248ed85ea15844768a5504ca604441e89848ca305e40b2881b2502452c32847f782f206d400f87f71b0636044e088590df65b145248c8e8fef007c0da8a0102e605e40d981650fee39445268695139a1ff41878a6518c2079e0f382d894cb227c94791468fef007c0da8a0102e605e427e81af03661fdc16c8057139a1ff40f3c1e7064229261c383ec8fef28040bc89fd0fee13d41f583ed10361af4b3284832a7636124fecc6318826004ac347f782ca1fdc1338057139a27f2500c6b507d927f63fe830f07324e0c42995848e1f1c3c5428fd702fe3eca4efc6b1317926c6290866f260e318a4d0d28f072d2676358983092df3cc4921492986160b9427b84f5134e2f2c4c28929209a26d24abc5a72a45251e33c84f7223a1a7c5249526919f027ca2f94911981215689a91691d5a060c85c84b9248520cea9091b08cb31a5468d46518bc2196436c864b0ca2211c939931918c64c6c6c146598db2211c9399107072a360c6be971919dd15ae5618b43115a2bba2b0c4f709ea27220a3ca4b1f5e11a4532401f82c215ac59b801f2e2e54d42268e4f02c20f641ef819d1066069c1f1864117c6051c32c856127b6172c28091352476400425c8a61030a42e232cc64100ba0b64b6993db22f219620a3c3e30c820f64a7098530f02051a419cd2f071d15ae0b081d5003e0e2c4f083e307b21af435a84f51332235c2b58053147e0b645b689bf1251007e0d4801e8d6f63046624659a4760d8406a4299a01247f407182988c43037474b461d8cf255622e2c69f00f915de2e585d10c7115860a38be28a971a1c1a684b78cc21b02038c05705b23f4a00fc16100e2007cb8b80fd08a212dc1f38bcb05fa269c88e8fd2896f007c22896de855b233c8f94299a3fa441483392191d2e4782143c05d26b9097e25c8e7b2cd505c6286911a814b3864280401f834e068c0b080a5188629bca9a844d166e3b0c7278be300e20f9c0ea819d003e097c18294e1050e28040b8839f290a13ec67e428794a2206c914425f97c60f9c18692af30a6051e80f905f103615f4929401f85ea538491d9231248a4854880923520020fcc1248141003d029603881d5033a068c0b083e709ea19e47678bcb014a097c330869f0d62051c9c38fd3097a206c04782530a9646749148db684bf13d45e5867927fe0a1c12d898f004e277c4c289fd1fa630dcbfb84911485051e330869f270e3f4c40d82ff134e42c48968ffb030a1272052c2fd1392277c521898513fa124461b4071acde0f840d380a505b2017415d8071034605840ea97e105320ab4a9a84b51c9e310c59b842d2bf612e425b8a6f27b65d64062861b05020ecc153825f17d6426c8689267241e051c76d877e855b06740d383e103aa029414c805d2fc20b6402b8217057601c428181a302c22684bac861b0552000c25a84b909ea3d8c538808f0cc2031496293db046a5d241d982ad1c96384c6f68d2d2ac235f41e08976855b0ab47228e3d1f5e33dc66542ad9d82188409e8a6f055a2e2c30e83c106b2292c90f42ada3fa4934007925285330f840d380a500ba5f840ea82d900e206740b082ad17c6) (ReplayFast.packedGroup 6 0x36044e088590df65b14647856b1af2079ca2f4203803e080c7248d2d29fe19c43378cc50ad638da101d0930d3e007c30286e910ba11f42b5861d1a6238ec1e083150bbe37c415a820318c10ad630d82b48c3b424c30286e910b21becac284bf8a1612fa2b5c6870d3e515a25fc8590df64fec6db447da126181437488590df64a3442e869f040234c464283c12e1641bc30d8df1056b212c6df4177a12605dc6be864b18b905de0bb909310364c5c42c86fb0c3a561a038d4390bf50126338866f1981007e00f8049056a2f8c038957f1f490ad600f804917c62d245a58b25162a184485341918c2e1a8200fc4bf00e20124170801f0ad6064418280c508fa12e415a8ec8832301242b5801f097e01c417088130d2211f4038804905c2031400f81908ad712fc024856b1d6e0b844098071003e28a40ae84b9166e15dc280456b809201c425f82e110261a4400f856b018a28a2348c4b921161402328c68b229912fe03895af02f212fa2b5c3b7075601c418284bf0092007c2b5906509f20574534456b80922f8c0388305003e419427c816307da40c433483cd0a060ecc1708a510bda204c36d9741108e185c93990370d221ada25fc04905c212fcb6384fd00e2007c79095e9097a057423384f91b8235446df8bb720ca281417e8c38897f13f4038804905c2007c0c883b32b723dba0c8c30520ca508c1f7407180922f8c271807103222d2c25f83ad00922f8c0c88fa4897f2d1428684bb29e22d020c8c191009201c4727801f07960eb456483fb9cc20fa20c8c04900e219fc170801f03220fec42a84b914520b847d343fb9e7e1b7c2fe80c4868f0574621419180920b8403898e70a1a2f8c00f92a72d8e05940da81912b7254ac1da85dd0bf237fc1a390d283232ea40c883b51496434c06a97a70d1609941898b4680e301245f1807116962d145a48605028f1784b2e407180e20124761801f17c60b840bc98e7028e140c25c8ea52f5a434c33487130d161b6c423927302dd051e478814684bf4ff4699407180e20124170801f04be0fec02482e131ce2f8c00f856b1e4212f42338dbb1b8236fc2f084be8ad70b84a8c425f80920b84c738be3003e13f425c88551d4a5eb4389825f097e202212fc3cd018a59f475b83b3037e0fb4aa582d880e3206c02482e131ce2f8c00f807104be0f3c0da83fba6ea051a1e7d16d245e060c0c6818f227642fc80496651de5097e7cb9251036a051e0528f3e80e3140c27e84b91d4a5eb438990a5028e392a024c03307f601c4024825f0ad60f3c451801f0c850fee038804904be15ac1e78b49155217bc581826509ea01245a586cd166601c42808b2508b20fec4ec8b432eea632a1e7caa916922d2c5998b451382216437d9291079d15ae00f804916962ccc12f850300e215ac5a28b49096a4f5c5a0866f0ca2228c321c17b0c8519465548b491606258c577456b96921e245a54301879634ba12fc04900e2097c2b58049060115ae5a58b3316922d144e088590df65b141e7cad9114614045928a6108b2265ca86869f1685097e02484b51666140c12f8b4506032c9427a84f700922d2c5998f9d128e15aa12fcb491696270442c86fb0bea517c56c946916810126019804881a71a7418a8830809301240a88a5500e2007c06983cf060220dc27a84f70a02097c2e585d113bd0c0618080d301450c061e780d30092054452a8071003e194441b84f509ee0c04280899d04bd194627a83cf09ee012452a830101a601c42fb84f50a02578484443cf80e2034c00f8049079e392c8a58fdf094e45f489e818120190f3e72584f514aa452ca9d8a6909ee0544280825f1fbe172c2e886b12472634c75c40d38092007c28184b50ca2034c9eb83cf02a201c400f8642879f39446c1902d0fed034e03884b9003e034c024880881a701247288651096a140c27b8071003e02bc06993d71c7a1484a2f884f0fee360ca6e8e5117ce17bc3658dc1018600ac6f9813908b606fc71183cf18c51fde71e945f109e1dac3378be70bde0994149829103ea0b946658d33062a406c1de8a4881a702bc069465180e24abc25c84b5009239440a88071003e360c3fb8dc109f637cc40493d70ca1202672584a71fbe36923fbc0491ca2360c25a8151015e370406984fb27ae37cc328c17d136238f2069c0491ca2392c2f085031b8237cc7ef845b08f21f1c4278482809301243fb8071003e1942024c7f70092034c03884b909ee007c4048e350c8719e427a84f70796603c4d383ed14021af4aac8643211e06fa404c01f29ba030c0158139079606fa3fbc04900e24aba387d6271dfd1adeabb881b262d196630c82f72e7d194e85c8ead22d10ce634a86931c2101260388ac501a601c400f8049067219460518f3e867314042e884f52e82578479f404981a6140c25a84b927ae0ce427a84f701a601c400f885507760e1c32889a70092603a328c4f507da0ef41e68947212241a442c809f2b290ce606985f7096a4f5c28184f509ee01c400f83051f3a48b4abb8855213a0ecc42c88090df6233a006c3390019193e364915c8c97414ca85461d8e26120c23481e78a163542069c071003e034c0f341778c0a5342069c3cb301e34bc18e92af006613d427b817304ee15840bb87bd037e26cc06880d309f612d40478cfd05521336113955282e7)) (q (ReplayFast.packedGroup 6 0x631a100d80d10ba216437d82e304010cae0bc85030a0217642318461074e0c7c9a9812b00ea081c99242e3a9d237c46df8d3118c2098c1cd83c51ee908065f28b89218251fa0b7c063128605ba0b9c46308c20b8c01b416f80c6362c849806302f2097c1e5831d02f205cc0b787bd10ba21643e386fb040229347248be51b7e37c44d985032645097e95e8062813f178c425406380c6360c04f867f003e143426283ff1ac2143433f80332f464a9c5f18d7d174e5fcc2f2885d0f8e3544245845b017211da031c0632b5e027a031c09f0cfe007c28684c507fe001c264811904be4a9c1958a551a660c541968ccb076a018c88d432d9a66392c6f9860717ce2f8c33f866d06de29641968e3d0f0e17e43e387fb14a2434c816845b1f610cae04f92a70cfe007c28684c507fe097c5f181f930222f8c33f901f1a36343c5cd940310ba4f4c3e387fb2af6417c2fc8a510172116c458425f8066027a031c19d00c5080e30782190f461e843c593810ed25daa0f6c2fd319220fc10b856f1e963faa0a3c9b71385027e0f6809f028e080c6b68d83003e0f3419c8be304be602c83f425f9b02360c1b1905e8407027c6478a731b0219c46778d6d1b06051c1018be306de0d8c6bc85f30d06097c42687850fd25d441954363a7f6211c93994031ac1080e0f6814705fa027c6c08c8f0ce218646c18d6d0d2a007c30e9683137a35e430590ca83db027c6148147003e07b46c18cef2692216437d8d8127f635e4101825f97c649e452842038b3e50aa0f6c09f1852360c6b686951b02323c40d86710c26510c2f68d5082ef11fc79e409f813e38540a381770c3240c45f186791a620c5472883c11c2a1a5400f89670f4a170472193892622182cc018be505ee37c452b8977018e085cc1a41779a620c5472886952a16318204fc177013e0f346998c6327fa4e0c429820283cf186417e968282ef027c69983151c2e1b3c0a3825f17c619a420582fd03da38f43418177109e213442387c70ed61e143f4910706c6332cc058be704ca452c6e083930d0a079c51c436386de0d8c49f856f03d25aea0f6c6690d3a0c5436785210bce4fec427884d108e1f1c3b5878527761fa44189107096212cc1b28ccb1be60aec5298a4f0c3e452c6e0845b151a2f9c816826522460a4c23c880d047e07b407581690ef60bc21b2c69d06de255438184d117ce12fc1b2440b9a66318c3b38a5084bf027c69981470406213c423910727fa318c30c825f01024f5c0f483ff229637041988be705ee5a0a12fcd330406211c88393fd18c619e400f825f0673120c33c89d90b2e1a7c23e86c484bf385c71e801f1996259c722884f2702097c41f8df284bf294c2b7876f307a2f9a101d14b299637020f3c1e71be505de0bb8be283cf183434185f30c32213c42693810aa663242b782172f8a18f416c840b308105de93c8dc0813f080c19c809f077a051c0bb8be303f219a4695860b207229420bbc01f067205dc1e681e682ef0ef41e681768407027c1de8147003e424c30e8be303f219a452885ed28861844687409f813e080c849825f028e007c2418be303f219a4695860b0ad65592241c2fd0c320e1c36383ed034e5ff223ec69f0a561a1c3fe83372872132a04fc2032126097c00f949717c607e43348d0f0c2255942f7809f30162e6a101c25f028e080c849861905fa11f4b418be3090607e43348a391a3615ac325447da126012404f94ff08fa192c68d4203a126051c00f861d17c607e43348d1b19060c4cb8682030c974c0c4239273280628f230ec5970d3e19e435f456b8bda17bc6d68bb73086085c6cf841b2f5112fe10b984289072f8c334970d08fa0c4c2f68c9a88ff26dc363447dae1a510c189860b1985097e0a3801f2126206c0bb81e717c607e460b8469040717b452841e7a92e079c60b8c5b29fe182c337980318b225745bb41e788d2542c2f683151a0105de0bb8313062a320a0bbd50b2e1a19c46054147803e051c0bb8d8303ce39141e68e4b1ca217841de8c632e3e080c6658e3d1a66318c9fe84a30f465d9c7b241e7879a394472585e11b060ef4631971f1996080c71e856b17c619a40f3930484074fec0f3c847220e097a0bbc147077a05dc6be8d6d1b02181434a931710b21bec0f34177828e0ef40bb8e491c2a1a5498c8859251a0f3463093fd1a6105de0a383cd02ed051e0a38e511b06080c5f186691c961784981884d109e1f443678e170ca2007c69983151be6392c6e090d3094e21047c59263099e20c20a3c20317c6407c1018be320621814101814717c5080e1018e171c9611f47228e511be6452c6e0841b2b0a4de4420447d8406360c7288e4b0bc2007c34f847f0ad638f49fd884f108e441c69993fd18c6186c23e447f8406392c6658e510bc2360c69985b318c6186cb62884f0d3e11f66f9884b1b81080e101847e856b15bc49e41e783ce5612101c203056a3924ab0937710b21bec6dd850b09050ad610183390c0a1ba442c928d056a3854721847d1a624fd45f28df111b615bc2b8985088fb080c15a8e431c2a0ce430286e910ba4e0423e8e3b0cee12fc2b78d310782299cae58df12872106c92444bf91b637c223ed68b1be10ad619c86050dd2216437d95850a16080425f8dad1b72367c68088db078215bc0a990c68407007c1018d7d1ada) (q (ReplayFast.packedGroup 6 0x69c80192748c87111425445a38b46184495e869f0a560d4c00783cb2806217442f92730f8e1f443fd86ff0c86185c4ec9783081e1514ad08dc5178217ac33c87fd061e5052321c179063a1a7c295800f0cf21ff42538083063e17fc2d585030a0e27c44d945ff97ee4dbc6e845ab8c2212541fa983b0c461474271856f03821b14a0c8da48b470d4c95e8bd1142e1a7c1e5845d0c2e4474ae285451b52020c1458dfa88bb4af45e8800f0796381c2538da9010612643c34353801e1a541e585090ce2246c825884724e64ddca0186e90c02184c113821f2ac209dcbce82fd20f60b6c0d390030ce9089e34f978307964af40bc82270b2e19e41a993ff12ce0e2c1d78642844f05e418e869f0a56311c3fe82770f7a089c0b980830bb650f449c85ff0b46282a103c00f040e38cc176cde7257a2f743388509293e213c3e3936f1b69081e103800f05da39b470792bd17fe16ac6ec42ed801e412c42787c70fa24e04176845d07964af423a8d0b1b9a065c0f68c3c88eb4cfc9b78bf288bb0f2c95e817917a60c746d5808301721174bce82fd20f6069c51488a707d9117668c8e03189a08cc10c8fee85db0f2c176904b10a21bfc42787fb0fa21f1c42386710a124af40bc84a7010652343b78769092a62747db979d0a3a138c2b7830f2f0a3a341b48e6e85db380c7048d8f0bc21a64825884d1432287442886ff109e1fec3e393d30ce2142436592bd17a625a46d58fdf1a3224ac05c8c670a2e0c44a4485790af611d423c82ed09d2007c259845d0df2002437947a1909e1f1c9b74207840e2a6c34f83cb257a2ffc3d08617223a1514ae280831bb20a2c73147a1a57a2ffc707800f079639cc24a84a7010637643c3c0b920211dbe5fc936f1ba5081e007904b109e211c42887c70fa21fec37f876f040d1dcec3394c731391dbe34f800f0796054495e8179063a19e43fe831f01061dbc13b861b044e2afc0b989390bb650f401b85a30bfe0bf42cb907b12ce423c320476f8cf21a7c3b4894922391da636584a7291a1da45e18dd3187a181c9894769891e4dbc2938bf916fe3bac15e97d0840f287c007904b109e1dac34f815107964af40bc87fd17a60c7418f8dab010626cc05c84fb0ed2313430d822726ae24e4a1e82070b46288c6fe45a38b26168a3b4ca1f0d3e098cc1280211c1207d430b85451bf91d9e284847a8bf317e499f4713877e099c18a98a48e1b139c381c66d12a91bde345866914890b461688d9681075d14a7080828dd72f5c6288e2b140a35c2371c5090f111b7e27186c48d6f3f948f846b1add21baa348c9bd2f6a31ba342cd951ce6338463984031a8d15d605c8cfe8ad715ac37441eb8186620c062409784c6180c291884f109a1dac408801f2ed61dcc2ba9825012e1c3425981eb0ded15ae34a856a8ca339b40cb8d4a8c9759f49768d3e8c3b5294c608bc28bf31f3437d98c08bbb30fc5e297c71bc50c0e1d597ce82eb0f2c1d592af28c60fac1f4817514d60c0c06086ea892353a4a6a94cb177d0e6e0f485e10c0e12441cd890719ae389c29a967b1c41170634b8d248107030c06294dd0056020c3714493877a124a2cecf212b723cfa2bac5e505d6098c14840c9a81203222b5c68b0d2e348a2a9c267078654421e7c3cf24a1149615f94da8a17062489644c7a2d240040c0913484eb09d426344bf98f65d6a258d3a7210d089e113859d12bd127633486a889170554aac4483925e63a223fce3917b511f6c5b8de288f739c493e94d48817313462481f918250e6e24889070c460ffc2b78571071f614c71040718b2601c4a24436d9b6207e467f4365a9fe34321b1d8ab1c1508a630d82290ad90ce6105967a865b178498c84690657216437d958685af1784285845b09224d649918479016a1dfa168cce30f1e31d212fccb52f6e31320bbc61b2051012617b9391308605f4b3e92c51a7d007e29284b11061003e00f8943001e007c019880e803f007c6c58048803f003c581817715522d245a5801f140a2b0a00fc25f001e012400f83cd1f4a0ce45f1425f801e12740bbc00f0092007c12f88a307660c14407838702ed097e0078b4504be2c0a141c3cd0f01097e0078b49169617842348ac30092003c5a48b4b30162d0433790cc84031984361406385ae610a024c00f16962ccc5a48ad90ce21a5458a85ed318e2c92007c0631286012412f82d100c6007c1e58e5117ce40b46e085ed0d96452c5298a4f02f2362c18e8df31996116cc60884f109a4f4c3e3876b0f0a11e423d83ff065608046998e3d062207d44a794bf0506003a195c179063a05445f1832b18c61ef40b98d3326aa1c0c2f98e3c8657116c13186152e624a2471e81e91d510b4602480631286392c6e08e5122960b446f942e3a6461f1c427958485a3532c95e884f14ea2f9a146c3cb28ba247418283ab29760fac1f3866103a657acb3493d9071d003e146836d001d08062cf808115261b1a024c0631b1601220b7c67f288901260b780632afe05bc03192bd0092385465b8bd51bb617bc338861121265592024c01f0d2a0f2c0bc831d257a0cac100857504ee1ef430c82fd2f3a05cc16d85db0cba0c3c33085dd0be601241718be312ce0b4435f42e385c61844a01965d10b633248418e3b0f0a0ee2171cdf11956343c6f4836f129d01265f28bc70092) (ReplayFast.packedGroup 6 0x1bfc05989bd2aa2356a059c679001e356c34f87fb0a0e5664a639282812f003c103804900e21a546b4878f1896025c703861905fa5a0c6fd83cd1b52018c1dd8bd107ce0fac05c81f5042a53847f04063879a018c1b940978d2a1e3c6d485071382217c37f8859251a21743fd86051422285424c959918ce147428b8247038a070c272877f27ea345a038c5090ce2246c825884724e64ddca01867100e253fc68983531a2101c66b283531379012600780491c66379c1038d77012e389c291860d00e238b433881511b6a6304983884f18ae5fd41b98bdc812f142451b8a350d3e025c71686170b2e15145f08e2105162f7204bcde700e336d4303849519ae15bcb62884f0ff61f1c2848fe7048e178418986cb146628d422d96d725764dbc1ff843b016a02cc5ee85fb0736388443b97b30802046c08e826910ad01761e681ec8093081c00780491c1e01740388e6d02a2376499f87cf0f9a4c443e2936f1a962ffc0cb837318f101c654d869f0c2e44742cb854525da2f8473183bb25f62ffa02ec0491c1e081c6cd800f1ce601746ec8e6d0d9e141c99f88070bc6101c3e6856f2e9a09943e28bff2dae0ffc2fd405d840e0124707800f1ce612543038d9b0d9e3764253850708b6178c02e83bb17fe3d7413292b3264501760a8869f0ffa19e4707800f092a2a6c6cd805d18f20f3430d82f502ee09b416f8c1b0dba0304aaa89db04be00da02ece0f0626099c0388e630bc6116c30386cf0a425ecc9ee96170fe21f242934049840e003c024805d06a6025c18986710a120c8430e884f0f8e1f449c084751b9a2f0c66e83bd03da4212190c3130ce214240a8830506e60c84c60949128be373461e85b50b6e371c20d8d6f091a2a2424297ff0f990dce18283cd0c324e44c21817d2d06192a190c84f0f8e0c4c33883730bf20c8461e43738a12373463785ed2dae4c1c1ff93d71b41025e04b800e86a719e434f89d90f563962190c60d0836213c42387d12702441c41f98c930ba15bc163981d0c810176024800f040e017419083bb06a61254b894321812e0c841a9d5610bf2374a190c2812d8a21343c2889d10a21bfc4239107109e1f443e384950a1217843cf81c50c0e335c7f382470ce2627427484e506420aec3bf8051108227d2190c3130a120c8499f85270d210c86842890f1879025e4de85f91ab901760248671001e142434f809700ba2fe4a4f884f0f8e1dba02ec67900b9025e0248207012d098e33c8772812f1a7c0a887fd0cf2003c28484a700ba2a2c7c38dd30bda630442787c7257602bc04b83cd0c360bd41369555295e306c19089db04bf4b940d38da4812f17b4284868480bb19c43038495313a531c66b40498ce2003c28482071ad6287402e835300922f4c2f7949f2016025c0f38dfc809335ac0a88dab0bda6304423910707ea012404bcd6b189a100c68c405d840e35ac1898a19143a19c400785090d961a8c70485e12d8a098c42787fb0cf216ac7018d8f0d32097c1dd8bd304ca402c04b8dfd189a129c6d58fdf0172319c1b9805d1ff9097e14096c5109e1fec2f08a19143a14246d58fdf1256319c3cf85790af607140e1825f05761dfa2d5c00f1c12081c6b596c50cf2213c3b5850904c628742d583bb17a609948058dfd1b563f7c25380b9304a448c1b98ffd189a017617294dd00b916ae0078e09040e35acb6281510d3e1ff433c88510dfe142413185e10d463f7c253879f0a2e07040e281c309ca097c30d82f502ee09b4a5795550dba030419092e50366369212fd6c5108e441c42787fb0bc20c4c50c8a1d189a249c12f85b30c4e168e9658cd287eb0ef41e6883518990d4e50f8a1d0a121a7c30b85970a8a2f846fe8bd30517402ca2f4263877a0f344878c4c840f081c1a9828b1bca184400786cd257a2f6c1fa85a31c4a36cc22d936f0be21f0c3e597732b4245ac13185fe8b4727642078db329ce56821fad2bd17b63794308800f07ea3f3c374885d0f8e4dbc6d943f5a57a0f2c0bc869f1bca003c715849517b636cc04184a70a0e4dbc41687c70f9231543f8882b0f7a19e42d5428b840e0d4c007850928fe211c939828b0c224274007850928fe211c939828b0c221ba434b92bd109e1f441e583f513b2103cad08cfe87eb14ac007850928fe211c93986110dd21a5c344817910a21bfc42787fb0106129c33c87fd1a420c7c2d5428b8a1251fc423927326ee4af41e589f9178a377c34f83f51bc2185c88e85452b8a3674041828b1bb90fd69a68d0c860709c41d5830329ca5fac648439d891e6152146c3cb04e20eac1818305051a32441f381d320ca0e2cb2d43538b460d4c00783cb257a0e741fa92bd001e1a541e586790ed21e1c4f88bc11a120c444568c3b2f3a18640f686610a8a200c5168dc48f0f4cfc3e787cd26221f14c6481ed26de3c023b4c6111b9611746a087c324e61f2c98b95a122d60f142ffc0c720f661d21fac611280621743e387d127021fec2ff849507ea189c172845d08364cfcc6484891a12085c10c80c705b230ea22ecbf126de372a1cec5a306a6117495e83cb1b52020c95e8bd101720f2c0bc831d1a2e1da43de979d0c3205cc330839c8ed3345c7008c4b04660f14c68439da57a2f4405c8a1702f60f2c0bc831d0a8a37ec10981f51fc65c9c1e2839d1896176c17e907b1e96)))) (q (q (ReplayFast.packedGroup 6 0x20e3d094e880bb329c2f6804908b6003c24789710a12338425386070cf2410c36c8fe70382213c42882e50f8e1f443fd86ff25765b5c99f95a1090e3edc28b80af07fe336c20780c70ade138c080869f08ae235c3624049801e32d464b85ed0092322cab98847144a31fa024c00f0092187c34a89530a120a345c288450c02184c3058227195901262848789195d0086024802100ba003c6f28e331c5e39c442e87c71b66141c501936f03822f6c0ba98b880bb0124010805d0172003c825884724e6020c23e8d5e8173003c8258de71aee38c44268785109e1fec3e385091b6a123c22d85ed26de11e42398bdd015e0ffc05c85f70192315c6e781e9127e0dbc69340c98626412c4239107109e1424365861504ce5ed44ac9775030a388471388770b2207a42a340b99bce38c47168fb72ee215bc1c740838c2215aa02ec00f05da412c4239273109e1f1c02e8e711b624af49b78bd880bb003c176904b108e49cc9bb884f0ed61f1c2848de31b3a01746ef868b0bda04743748bc50bba16fc2de80b905fa4a2423c81f5091a5e4c6ee405d9bc65fcc6f04021801e0174010804901060d8ca01885d0fa21f1c08d84e7019243ba08dc6110d2a365c1688dd50f1e0f349b7916b016a2fec063939117e9020e007805d00420124041940310b61fa442e87c70236375495e936f17f5046e33684e712aa3424064c5071d01020e0078e0b0192381c08d856f0796003c6d48507023a020c0a38179063a05a20a3cbd10be6051c2a393db1c0207a41ff9377066221720b4cbd1017237ec1098a22828f17cc34188f90a8e50e4ae29828823b0f2c181411b8192381c3368a1702f60f2c34a9277107620e43c1927326ee1ba4700982b05fa09dc3de95551a2e0c441b792bd02e62f449aa83b90be637ea064c4e71b52141c6aa4097892659d202ec0490042003c02e8e751c1e003c6ec84e70cda123c28b90e50fdd01762838dd88043012400786cb0a1219c402e86951236514c825884d108e1e143f49273220e500c9bb86e90dda16fc3098021012e139c93b86ad12aa146c28b837506ee071421f8ceb062622741cc801f02ce05a40bf887712fa01bc38287e70dea07bc2c440979ace53fc68a40218ce2412c42687e9012e0ef442793d30a120e4401084e724ee1ab44aa851b0a2e0dd41bb83c7038a10fc3d487b30b1226244be87088043283c624817b257a05e43de8bcf063a05cc6d3802103ea4d542f98df8812f2fd427389551a250176007904b109a1fa4024805d012e0324338811b2096214437f8847220e213c3e887c71b320c4c08e97b5072a0e6463b83bd04c216fc17e938f1bae031c8b5411d9bae17b42934097801e0124064904b109a1fa442787c70ce24af404b811b89ce25549878d0a812f2ff49b78dd680bb19c40078049019201745fa84e7261e374a02ec00f00921424338904b109e1f1c3fd884d10a21bfc02e80970192046c3c2889d0c0e178424a8fb7313a61343cf8fe70882423454a8c770382071417282470efe0f3473b83ea8237412c423884d0f0a227418988510dfe441c284861527fa5ed408d8bf509ce3e1c28b411ba096214437f884f0ff619c428485e1092a3edcc4e984d0f3e3f9c220908d152a07142d140c98ce2412c42687e91c1a139c4aa8d18812f36646ca8d6b09ce627202ec50900ba032430384951f6e627404b984d1fce11048468a951522091c16b8dd681934af43b740978c2a1254c268fe705d64af45fe405d9c1a38247ef984c8093081c024805d012e37946ba80c902363f3c3c78c550c320bf4b418e1f079a28c45158a2f0d4634940e683c100e2284c5f0847e823735d4518869f0b2e185c5f0854517b60eec70f811b18aa34941e683c12e35046e2e0878e81930c4c6f28a2b145e003c715849502363f3c712935f10ba21643e887fb251a349430880b307825bfcb8583950b8609ac134862702ce1214243841701ba032208dc611062602cc62a8e2b0d3e349430d97f110ba027c6d940b387860c1cc2e409780ba0124103800f2096211c93980970c221ba434486970166427488e859713b2185c02b8be1287215141dd95c5246246c492285351a3902ce00780492096081c02e884724e6025c30886e90d2e1a2442786710a1234843fd85e104c5025e33883651abd01c62d2814680bb003c103804900e2025c059811b06a6003c34a878f062601c408e8dcb187601741e682fd0c32018c402968307762f043c18dc511a20f9a08ec61108b604741e682fd0c32018cb41878708ba2fc46638e54823b31b499f87d110ba12c49a1411b801e047408d8e651ba205de24795508237003c34a80b30f1e31c46e885070236396c24786110d2a1ba442e885b10be1f4448086ff2b42133c28b411d801e1a54059878f1382125442e87d127021fec05a811d0c22372c61d841b2a1a63241e684890b6e085c06398d90c4d047600789c10d2a02cc3c7869f10ba1fec3e884950c221a8c4f589ef18760f3430d811b1b8a5d8c71c98670c4e2f042b782e5288252bc20780c70911046e2c994490ea250e460a9704816b270442f86ff10ba1fec3e887c70c22141c4f19599120e21048b5935925064dbc21d8051048e0374274877e8167003c0598d9306a626f46ad933f0f9e1f44988885d00ba62b49a140b3801e270424a885d10be) (ReplayFast.packedGroup 6 0x573c350857b0ac6133c5b5837907ca1e6c20b828a844b01940808eb71e7d0796316863282030194010800d068a0cec19f80a70b560fb4010868706460f340dd81bd068e12e427d8665024e04a426086a1001e07942538a7f0af6040406280c3010a00b41158402820302b4080830300ae15742b18cfd08ae089404741e58d4207943208a7f0aba15ec20143478a02172c2e8978d1e7d0796b83862b08ba29b43278a1b048a15ec02d849313060dca0aaced706b211ea032c1b5001a00841d481b3068a0cfc05385ab2e8a05541f6805b09fa06bc010832309fe003c1eb90951702167425e815d09f205a429b8a4b14362cdc21681f900c9055601083b5001a0ea40d98345067e029c2d59745036a0fb417e84fd035e008419184ff07ae003c5c0855b097a057427c834714362cdc2168a6f00ca0f3cc22835306b24432032d84508fe594c0a0814b21c500360328eb700ca16ac0f294dd09fa00340df83ed02aa168e54e80c2801b079427e85ab00ca0f340dd83d12e0e537406280c3010e0214017802d084608ac00641e58b56019453496c72e9e168c00740a9aa423034a1b40a78b5617342e9978d015207941e984fd1452573c2e985cd014e06fa2dad02f207606047d141e5804207942de85b501510796054802106460f340dd81bd036a0f442e08345097229b4007805b08ba0c0c0f294370926130450d8bb906e70dcc8c145c1836a28a2261c06304ff139c68240a99e7e0084790833b067e174c2e683a90b561a1c054800f0cca3e5413f86a10b82425407f84c30c8615a22e0c15d18862cdc2b445bd867e0fb22bdc14b0af516de3cc877d05e116d627e8a288b570ecc01040a585c202922d1c2e1212916769329181031e40422cdcc450d01134e33084d286eb3a4c78781811de90c0e327845d06ea0c0c7c844cf899e0d641ab8fbf21aa060486d44cf899e0d6c7f691510302447a2c9c5f32b7915ee0a0814f21c1133e86f8fc10302435a1bac375099e188489081811fdd15e6b108efe8ad73b1c05f455b87da56d484a4553a3c23b648824545a48648fc287923a87eb13f44b7406587ea28a2000c0650001148e2ad84ca89bf10bc21c8f7c83df10f4a08418583de137c0c28523048a08fc8d14523ac461f7c0498fcc830b44e480281852175137e8198fa9030a4082145c28b2302317c7ed90e302822232267d03503023eaa130c26121f23de48af4497810a0224b014493a02e461c0c0914483df42a489281851fe5028601594190141051e0f78146891308f400a447f848209248de447d807a0104862447b86be474a22ed16108ba44aa23ad16108bb06047fc441f847e46a20c3d1352172061c921436386c625fc87e835b23a9105e4cf818114b90b5e8b090e3222e45b4145918122ee3f6c8aa81090082039411d814105ad0f1e1e3920888172fd4a6a811b1b2607e47394407976230d2119c23104660224560418da15645740c6920c88073e4474d851520ea482c885862123c910062058c2487eb13f479043c7a40e41649018113224d0ee64df82fa873717349ef40b1873602c4144962320490e6e7cd87df1f790e668eb862123f10e5684597f930610a661718298871f3f7435b90aa86ef0c0c7c88e9b0a2a0dca1bad0d903023f0a1b9d1410302404a006caab16f63a7c0068ea486cb03dcbac436392fe0d641ab90e686ab157cc8c43539e82206a198c24f0e410bb61ac86a72d110b8e40d82e30a3907be15f81ee85c71fac176898124e619a417140a180ce0282190c23f048a08e48c44307829e050c878430384c2070c81f42d1848a0b42000c03d007e000484b90992c464062176c7ed0fd61bec93986d705c74e942589087269230ca16ec5fd2e890b5e1ac88e685a308e484f428b851645ec21c9170851710f421b917284c73e8c80e818b207509860a6905484bf0aac4c8422792be08562cd8800842758d477f4207a222145489841ef8586411a0e6d12f216606147fe4175849e4bda0b9c515122105a616e90d2828f4704828411da15e44ac0c28ff8823735ec6a240b98a12433a05ac9e51381020e0418ea529c2428a041c19d2e8a3bba031c0631b3a12646f04063892a36ba02ed83f11b5012627389548043008433f800f256a56bc01084a70a1a2b14051819d0b3a4252010c00f004201246548cbf197a142464c85ed00ba32e404192bd191a11a423d8c0900c632ea041ccbd0a12020c5c3405d8092008465e800f197e32a42f6850900ba4af46469573108e2894640405d997a0b8c5c34049804201246598ce7001e01746498cb3194a116c24785070c22500caa8885f19b21bfc94184e719c60d4c66f85e30aa602d202ecca519ce500c42e87c7257a4dbc5c74049801e1424010804900ba046ca0188590df602e423d8ca28237329c67280c98cd2620202ec5090d9632d44a68951192e32c434a85ed28ee19a427390a5109a211ca2985170a361f643f492730936125c0e192770d5a4ddc12496530df20d541ac87b7003e107c26f4049801e1424024805d2806216437d945f0172327406485f327ae167ca1c8c7d1fd6276460288ad193d0326007804900ba500c42c86fb017214243c48ca081731424a65405d994e17b4024845b12e2054400785090d96017405c828d06e60c142fb8c95181e48b436c82672f42336a05cc5091722)) (q (ReplayFast.packedGroup 6 0x587432f865b0d7e084409c8193050e064cb0e865f0bae172432d86bf04220acc019833f0bae198c13f4287800e01047b08ee505ba3a1c78b8f391e5210e4144804f13d1064ea82802b070e5062050c2d702720284af7819303e7001c1ff8f591629064eaf7800707fe028414380672c3a04e4294833f11ca2b6458a8b411142006c1458f1b03e60ae2050c0671ed6196c32f86bf0b9e172419f80a103250cf600383ff0cbe14a432d8255067a30021bac06d1df6038c73f437389be001a15cc00700821c149e193af1e0e3b8415c8e7e860f3c8c11b8f34856f0adc00383ff0a523d6478b8b1715a607d455142dd9dfe05347b0429985323c4c11f8f14851763bc145414f829e62fc784429b80a2012c7514287800e10dc21c8f8484ff09fc1dd4185a85a10b409c86a31f263e0c76587591dbd04e614d81390042198c0c292990baa07ba0c2c5d5030a0a6c09c81ef89725af20c2c13905360f8432f86630a5214ac32d83df00421b040f7848282730a6c143813905ba12e426d413985360a1c0ae82dd060e049c09c818486a71c143d888b8830b0a1c14d82dd060e0cfc035852b0a5a33ccb02801b000e061425c8353085e0d1419186a30cbe14a475e82110b5a187c1798c070e5a3c4c0c78e8486a73c14744818f1efd0bce00380410e0e1e6c1c08f3732260bca170c2110d810a1e4bd828705bb0a6c0c284512bc1061601081850cbe196ca2a41858536172416e800f05c212e40c2988b139a3e5c84083478a1227c2170c02105360b8416e430789723b1a181c25731d10b862ea84b9024e1aec28042dd85361af42e786630a5217242958021125e0d3cc748f570c7d0b5e27e80be8227135408942d3a74a12c49df419382b60b4cc91819285a703e4b0f88d28537197c33d8020829f053c0a68efc85333c4c79b428b9e12050c766428789fa38d213fc3d1074d07ee2e785c90c7e064eba580c0830b061473f8f0b03123b820c8c07900e612ba052c2dd0dcd002613f80a5001e0004004802109f60fbc0c89707018a0b849f54191a8e60d0c0c8829a814b00240fd80012c3e02940c9427f80120c1489441fb801207ec18296ee8437419427c41fb80023632004c0010012131a0f2cbe3147615cc51f400989fa136c000c00903460024010821b0002002401081fb068a0794294852b0b52001c1ff83b307c2089678898fd134907ee00085290a5607942d4800907aa198c010832303f60f7c1a798f5054e45e47928edf1eaa3b2c2aa8f7683f7197c331868703f6001c1ff83b307be27ca0fdc077033a07ea0f2c0090042079410dc3b329c1079601083b50002175c2e480210012067410d81e507c20f5419f85030cc60e9c0e085cf19f618fc16d848d034e0a6210dc3e103dd07ee0d389c483df173c33185c907be0d3c94b863a83cb00046f58008814f173c2e480a70c75065603c8077304505fe7878ecb02fe062c77a988d1d2506167478ef1031e39f2041cef91d9a006c00380412c0a1c1c3b18e671f6901ae0358efd02823b32035c13f02963b42004c001000e01041ff86630a5214ac0108323076a0ecc04185a900d60f74c7a834f02a23c3cbf78f551e463c440368e3f097e10ec23f814b00121424a5586d903f63e5c423875b097249cc3f3960126ee162a08cc4fd06e901ae041802107660ed4000806b0a5214ac2d481511eb63c3cbf78f8d17ea558471f84bf17d2144c345890880d70004294852b010600841d483b3076a14bca9993e9041e08bc9a885290a5616a400383ff02a25fbc78895b300d612fc6fa87671ca501ae5f1957720be01ac83440838002046404186630042061405898f52b9e0d3a0c2c001010600841d98185037e53741ba41858cbe198c297852d00421a1c4ed84fd1d8625b208cd923324e4e7a058c5cf0b9218ec1f680a7b24e18fa041c0010b9e172401083b32f4a06d41ba400dae0e0a62000c00d034e029c00683df07c20f5401083a9076a16ac34383230346003c000833b068a020c25c86650162046408041498dd638b208cc1c129c2129c08c84c32e5104660c284e7176a2f6c8218bc481631a2430f84b90a0604640ea800f034607040108687064653842608a1b1d4e016c0808149050e0654b948edb087a07940588bed23e20c1c0f740b181620d9c20f40b19f5a02c43ef821b20b907be1b3965283cb40248d9828923f9065653c89a50a420614273866b176a2f6c5ba9307178906165fd8bcf20862efa0a4c48d2ff214744a287ed0fd61bec3a09273092205240ca90ea829329e45be889f17fd020e0ea800f03460084191808305f2142428384a7014637446d48bc1092a5ca2041c3950a01000600680a707be0f841ea802107520ed42d581e50002075400781a300421a1c19181490202148c26180828293140c0e9800f0382138cb8b8b370a361fb4a7080830df60e242054001801a0f8405381d503a60f7c1ea85ab1b86187c0d180210d0e132c29194e1287219045378543089e29c400081850292020c17d8eed07723b6c0f741e5801a00843439465099104068a0910b249e488410d920a814f067400640658e4e2e32006c065004200341a2833b067e029c2d5868702020f4c75b8225097213ec332812909820f5c00781e52b9e06fc1f282d3082e460413f82d683cb003c53f980f00420c8c0f289a708ae) (q (ReplayFast.packedGroup 6 0x3c1c235992b000a175c33185c9014e646c1598aa30ad600041a54011800a001c00887f51f1211ac2898b148023046412b82350a52011429584552cce16a430f800512f605740338a71325601b400380a70162144c7978f4d1d1657cc027814b031e017c00840b18bae1724159908100da001c02089dd162a2edc0c799131d16052c21b87d50161029e022852b0a52029c2d44119808a645a078d55f008a2c72058c46b0949029e00293750b9e028ca8c80f700ce5bca050c323177101ae0028f96801b02fc002c045000a01e4006953500d50036286800c80d70014022819500b2015c02a852b1f263b7cad987db1f050036035800500460034a82811880d7001428180450a5214ac46288bd115622bc035866928be1a342b984e3284901ae022819500b20154294852b113622f445588af0ae63d22006c045000a065409c800100d612e4006828a80d701140ca805900aa14a429595ef144207947a44067808a6452002c0051ed5006e07f8066801b198c294852f004215e4a768350800b00341f0800d008a0004002801b07ba12e4c7a8045000e0ffc29496011e222d42033c45113a1006e00280a127d23e04006819331ea01140008007008205fc1ee830905fa33ec99d806712d604ec0ab801b26ce01aa050c045000203c4002c00d008a198c294852b325616a4108800501420f8c18298f30696008403381eb056d02862958529001a01140028211325616a4af784fd060a44a410981f2800b003402282110a5264ac00383ff00020f84c7a95ef168200149528eb715522c5478d81f5076a2b62002c00d008a0f84c958001042214a4af783dd029e2d042b782e50a06001c5a485e728be213c9e9876b2e72028455481f1014e0a440028f8c814f14a45a085e7008a2f8c2df965d02a1028602298f5042214ac29485a905466414050400d801a172432d80a7050e1b82053c00d030a0114294852b0cb616a49b892a50a5e14a452380450a5616a42e785d70cc61724000863f09725c1c05383d5033a0e9c16e8150814f05441ba80450a5614a42d480a7029e173c2e4863f27d20dcc6438f2d254a14bc52382990002001c02083ad1f424d9cc8d400d9ed6011400081fb030a02c41ea80450382140c2e785d70cc614a42e4852b0b5257dc0ce83a70c7e029c24698e5190e0b5c16d81a3034e0032058c0b1030a12e42eb85c902f60fbcb0e82b104fe5c1c112427f8b92173c31d85291eb657bc13f8e3682f70114294852b0b52029c1f740b1830a0a6c02280010b9e17240fd863f2bee639427e82d72e0e05ec02280b1037a049c4dc42ddb1fa3e8216bc5d70b920ecc24b82b285370114000829a830b06147b5429b8a5214ac2d481fa851707ec27e870e830b0614143c045000207ee02285cf0b9218ecafe4185808a019c22a8e4f304505ee0bd83ba82ff01140bf95fc82730114078c5cf0b923e62050c0071f1a3a4c1838004808b01146f58287030a028425c81390cc614a4078929903f50a1e02280a100ae04e42e785d707c24f8c1ea98f110e907ee3ce962a830b196c32f86c301e34f4402240a1814201140fd8161030a03c432f865b03c65aca0fdd90d030b011405080fd030a114446b4185808a057c05080fd11a64f92050c29b030a011432f865b03f6028448186c0814303c40c281fb0272197c2e786630b9214ac32d86c1014218fc2b7834b31d612e49a8963d15a22b7455b893d02a107ee02283e30d7a173c2e486390272001c1ff85291eb62d3c1c3948f1e21061632d865f0d8601141f1865f0cb61afc02289e701e204e41c3948f056e197c02283870cb61afc0fd802b2b82068c0c240f1808a1754b5e80f105160b5c228804502c203f4047865f0cb60f843608257050d0b5e32f865b05ae03c436042d78516011435e890301420a1c14dcdeb00890a1e25c82868517595402240f187be0112041c07507b501ae7c080f100d63bf40418ef684ff001c78b85351ed103c60788249047a3c9a078cf5304763cca022c0451ed5028632f85cf0a521724295865b0c7e0c0c3604045808a028432f865b01e2114410880ff095e4e7c36040f1808a197c32d93990a56028413f804505ae3adc0ae81390a5211549438f972102223c4d3405f800e10bc21b8f7a808b09fc32f865b05160b5cafb80a102ba1af42e4805f08a214ac2968cf3000e197c2e785290cb616b430f85a701e20a6c7c1842f04fe58341ba829901421a8c294852d0cb64dd402281af064601ac17942d784fe25ea02fc05f04fe197c32d828b8d8225ecb32937480bf09fc29580a10b9e14a42e4863f31d2578c12b897b1f2e0a24840828b00be3c3a145c5d70b920accc7e8bb685131c2c9ba427f814212e432f865b04fe0a24170865f0cb609fc360929704fe0fb40198663069e028414484510bae1724af082b307960eea144c27f0cbe196c36080a104fe0a2c27e82888517173c29485c90a563d5c12b863f31d10a2609c827f01420a24295852d19e6064c14542b9927629ec251899a8517001c7878f8d1e463b2c77a8f5504822214667428984fe0a1e09c86a30cbe198c32d8b9d1d963d54c7d872a844b175c2e482b3000e0ffc294822484ff14ac29680a119e61af419e8139000e0ffc29495d12b663c445a640a1814264320c9c29b273a3cb2050c06702b6516403380a12ba2) (ReplayFast.packedGroup 6 0x47f41ea91f885f704240b282ed03a2482c39884bd0e4a42ac17d952480170da411a808d034643cc901839b241e10ec005802106460ee4893839523f20f548fe81890eea483425c93f8877300ec0d190f302820da40268199033641645f680d92ca5002e21d803b034643cc0a08369046a013400583cf224e06640cd905917da0ee406c8cd12ca6040c85583232b810f3e0d190f3028208d408480950772069482c87bb0e7d0ee61b490f323fa2fb41768cd1241612e4855400b834643cc0a0920d001603640d390588737022404680fd14e247240d190f3073604240829127215606640cd988920b247f419180128737068c8798089011a03f453891c906b6095c8cc8141046a04c439b87630f3624d44608379057642ac191812b23f200ac1ea91fd058e4afc82c4395abc20bea091c12102460e26191802086fb05b48934367867e47e20e7c11f22b9072e2298a7083930d0460a412dacfa416208fc0bf031a04b40d781b321e6416406d811f25a642ac0829566823f48340078b07023e06340b180bf0d0e06d48fe80b72cee06ae35a8274823f06bc879920d241614440a6812d031a02fc0e081b50366416406d81c90e921c9408f90ab2cca0faa096c18d017e483419192d3215606ac905851103961d243929525025906ae0c68a2721e606ac1e891f8835706340b1832325a642ac8fe81ab21860d7c8e481cf01ae03a44cc84512411073e8558145017e06c60e3818f831e1d220d5d0ab017e221a0c7c7252a4906360da92f283073e8455a40bfa41a060c89380bf025b06bc87940bf838206349068183224e47e4b3291f100420d141b391990646063c7fa81ab20b2036c0da812d23e2052c5f691fd06f202fc3cb82810e965d3c58381ce83573d1ca6e8021035606c48cc8281064643cc05f91fc86f710c421b8375a40e50e49014373820a54a4193988686db09744c7436595f22da459e8b2f115a2d6a1b1d2c503be4bdc2b2435182120d7c09840a78126012c070803b014e4f0a1a5c2c300d904961af81252cc10d2622a959d011d0d1e827835b20550ade9fe817e8233046415b43438ade4ffa19ed0bd284e269a147c5ef060e5c8414742098412020219bc6cf26150cd625d8e41134902e66da8b131b5a00846c580b8862f15f43458ac9062e0ef448b8426817302e46a743318002043a05cccff06da1a5c1e08315006636cc58980b905c75c2c512877685334a9c5574295a5862d42102c5210afa20520ffc36f15f505fe5678abb02fe2b3c55d943b00662b34a7f8ab882ff4524565401386b2050414a82c70f261cbc3ae801312c905c60a096b506f5043e010810f0bee0c140ff817f028e06a419e81a70d0e0814198947302e20cd43508274840b043c18296b302fd05c618281d50bee008430b8299105208141d785990c7a1114c144147821e01e4039961f19220c14254839a821f0cf40bf810f028e0f8c7618348828f00840bf810f30f2015c19e81a9033a521c0d381c105b2003c0b88147245d0ab6283834682e3247c49d90430801043e0bf834b07c60d0ca70833d034e06740d4802102e2057ca4381c10d0e07541c183af06a2140c0878641128a1234291844b06825f1417182ac821f1a1c087859909961a8419b827486a31314280844b21150d2e1a1834982fe06a41f382fd02fe538419e802103520674a4381a3001e48bc8809001242a48fc4c0890d06b2139c2ba434382fe058419e802106922cdc1a1434987060f8c83283ae86870cf472780210d0e05fc1d7844d2f8a0d2425c84510aee5af219ec02102fe06a40ce948703461a1c1c383e703a60c24182833d0d821b1c2a59589097a4f5c107802709ea269a19ec021070e0f9c17e830506120b940ea81d32b6216944db85970b3e29c4013820f069604e43a783630572244c46c8a0513450b6e1c382da82ff0024010833d070e06d41f782db02fd0cf64318008860f17bc981430382a22cfc3478b6684df09cc13741f786062b3c0fb8b0e860707ac57383c3157107c60f88afc85e74cdc58b42e1b0f2008216ec6b10ca50b6e182990a85af2cfc57d8b31032e2d72002c005109100260028008856f00141b242b3800a122a158c0050d710a960028da2854700145044297800a0a5a14dc00510fd0a660028d9082fb00140be428b800a0d0a08ac00502290a2600287fc850f0014972427f800a176a13ac0050cc908962f0975e842718147f4421187e61082100c6050c1639920fdc5e103e717b458d41f195d207e458e41eb8782297a0f2c61930b506561c386c70cf60e1c80a86610766150c1a74193875224820c2d45f0db619c456d417fa252131a0bdcb0b07822bda0a8c68b3141053e3028611165504e632e820082330a9489440b38c2602ca078c391096102fe09f8556811702bc5f7405f8116017a003c141000d02f607388dc8163186c13a40a7809602f2036c0db0c5101ae0a1853a80cf3d2c417405f811a159a022c50514f900462f786d4800f08ec1be4005800e00146f5400d9f3e2f8a003c007008a001476180be800f0014035800d12f60114003801100be39fc23880f100023bfa02fc00500d600344bd8011000e017c07884711d25017e022818f00023a1a008c00505110036022800d000a25ecaf4800d00d60044786800d0232095c29480450a561154b33800700d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc3278021064647e4a77833f050247c4b83814b24121c2421e81b081631c643a3816500264574050d0ab1d3e2a0a03ec01322ba24b438c874701b6006403e8a83215501f600c801322ba24b438c874701b6004c8ae95cf00d73f1c879401982ca004c8ae80211d3a0d148fc4013834643cc0ce81a70352449c82c91fd0212004c8e482d9058e0d7c00c871d0e661d7c0e890c3126a47c48559199068201a6010817e8033068c87981a7033a449c0d491fd0032004c8e480692416058482c82c705b2026400596451246033406b8edb1fea2784904920708a212b4b3b841b2d364474499406986be4164163814309aa0d4490387370e6a1d8c38f964500d23b6c11092090a9e5c0a009c019034643cc0ce91270212069c82c804d0016015c009807d006a075c05881df233210ac01f920709aa482c03583ae80fb015c00583af00260aec00c81a321e6067489381a720b206a4026800b085a01f490584d5240e111422484432412483c9018edb0082591438e96c32dfa47c4121817523322f2416f407d834e002c0ce912720b2114422684472412480c90383f32d3223ba035c09908a2113490492032d520fcca0440138026482c0b08057034e41640ce9127001608c42a781d5075e2784228844d240e482490183f311dd004e0ce9127034643cc08481a923fa01ac39a81d1002647c2035c019034643cc26a9207084a483c0d3800b00fa11149048edb00d501f602b83ae8033067489381a720b202640d190f3021206a48fe807d241604cc39a871f0032482476d96a92cc2591490391c9057610940ce9127034643cc084807d241604cc39a871f034e416400c92091db606a48fe80992cc24724b2282bb0141029e0108b628143483c035d6512a42466200cc1a923fa069c82c801900ae01aa00cc01900160eba00cc1a321e60674893810900fa482c09987350f72069c82c8099009a002c216845308961114901920700820fcc10880190a9e2db40eb822e80fb068c879819d035247f40d3905900160584053807d01fa028203ec19d034e029c005807d00b20eba03ec1a724123b6c0d190f3033a416490383c700fa10c420e80c4814f11442268447078d02865c9808f23920b6416396d48113077cb4b406ba3920b641638924809f209c1bc400b8016449c0ce800b224e013c1b4818d22b9002e035804f010a02340449059001612a48ae814b02ca08d4042808d2412028409b915d1fea193c053400b8112416402d806b010a02340d190f30212002c7fa8137818200bc211400b809e002c06c803b009e068c879814100d608d405086f90e5e06b2050c43f086e483c2ca920281130594035804f046a59f43ff8ff5241200ec76e80a122ba068c0d290f323fa01340a0810903a21cc439a873d2d5a4d940449203087a483425a920a814301ac3ff92092cfa3fd411a81b921e60decb53406b811a481c09b91270142457402781a321e604240e787350e3e01ac7fa809d2bc24164b54920880d700ec02792070142457409b9127034643cc08481cf0e6a1c7c1b48235034e06a482c8bed01b25aa403592092cde482a0e7c1a321e606b60e88394814304dc9038051009e08d40a581ad1fea1b2401d80e101423ba490440a1811a021411a804f240e04dc0d68ff50d920284b6c90588143052c0508431014d06b60d6804f0296070409b9127240e014411a808d2bc259f490490591556003c21896a90a2a1c749058709097212d423e41ad817e4834027814b026e449c9038051046a0234af09209160e10c407482fb27861d1c39d96ec826f04dc0ce81ce826f06b490380852a3204dc0ce915c826f3fd4879804f06d203840da8bed026e135490584b9215639a46684137809e43cc0a08369046a47f45f6813718221cdc010879b2d4506c625c920a835b068c0278369035a4bcc8ae40c5897a42aa005c00b241102268938189012a0df203ec1a707ed013e8f8801322ba087490480e904ba01f40d88255233200fc042808d011226648e4804f046a095c9b287050e9a1d5417d9519224e031426087e4818b483c8cc92032df60a0406242fba41a02fc7b94257827e05340a290f3241659e4855421d80fa0234af041b1a41e10fc21d92090ec2480a03ed1f10026457412e920f1fea01f40dd81b521e6449c0d8843b086a0dd20ecd439240d06c611a8085011a5a9c050c4a9241101f6009915d1fea09548cc803f010a023404489992392076412e823523fa01f482c80a1037243ca050c235010a0234044899904ba09548cc91c903b200fc009915d1fea47f403e905901c2483c09f80a12416594439a835102db06cc89340a1827e47f47fa80e104ba483c042808d011226648e48255046a02848558e69036102868cc803f009e12f4901843b26ca1c1439a875506a25bec893966506c101f607091c9009e483c04982c72cc21c743af955d043a0d7c2a78b6d21e601f4905814d3095004e1ef91f88017023400595e11fe9002e00581a321e6050411a8089011a03f4050920f04ae29c48e4835b0026449c084809502621cdc398879b0e7a0de4191802102d9004e1b481a321e606640cd905923fa0e3c00983233111028601d8369046a068c87982fb224e06640cd905917da036405090ab1fba0e2466840a1834643cc02684bd3112028490542fb815e068c87982fb072b) (ReplayFast.packedGroup 6 0x244ec816d1502263451f87f30a12216437d945f14b62574a7488f682db04ac0a38009301e0ef4010801500e601e4254800f0a120f2c1e983b31ac637bc0b686930c161b4c42289a482db0ef400a89a3143e06340b689d2802b00540bac12b01e3362c010401580b2083410e86a30066276443389cf127629ec1338221120a0844191899b02ea4ef407882b915364fd40d8878b05d20b9c3d1814107024e043cc8961002a1f4a110c21d02560c1401083b3070e5acc16d421d843a073e0e78a9a843b61e4108c021025508361e6812c83b318147a241d18bbe57d20e7c99b139e07e454741c7a56e1ba20d8c9cf0fc629ea0d6d1d706b648520c7c2c1001505d60ba893a831b0f344a0418b932a00cc4cd417594f608644cd4173a49a1204924416d84ce1b2c34d82190dfa4ff209bc41b091e497209ac05900ae014c4e989411346507c50f83bf2092476c24091dc825b015c02997cc825704ac462812d00663d42096c12b12862312095c12d025605e4444412b826a04b40b288cd025622d430280531102272cc0196bf10f621c443a83b30f0104d60968165026a2332096c8cd025622d430285e100ea01cc03b807911021a5c09683012d9e57c2096c88111462224466812b116a5fc47a8885d10b21f4437d8137115e226c0968894826f016402b94490d3e22ac2b6945f0ba24a4a09ac3cb079a22240bf96bf110104ae4518895119a04ac457937710ba1f4444d812da67e223a095c8cd00b2015cc1489d90c2e15b42b78f51117a19843348881113649dc41c979d24e64d240bf411f84f21b62086c6071bed03b634d8960819b008457a408b811651a2062d8692ae502fe343827304de0a1c73540bd8bda1844365850526e6213c42387c70fa249cc95d916b269e1ba466682c50c9a5f42059c02115c1022e204826e80d702cc0bf400d80662d2c0068033162a19fc95a8aa90be22d2c5f183ad2afe4b0c5778b45168201ac18b8ad8810700049b6407d8d0600dc204859280d700ccabc8be2809f16c4090400780e6008c060804f20823eac03a802500d604ac811818b20c6001c82e8057209e015481583d107ba419c05e800a80d73eac027808b2082001c82e805520560c8c831833f204604140c59566809f001caec905c800f01ac003805700aa0d1c827823b20560504027406b804e01dc191806b208a083403e82a720c501f603b8323004e01ac822820d000e015c02a8347209e08ec815814100b241c402d8fab007601f481181350e6a418c14e800b01c61ed400a842f20f25bdc836406b864601aa003c075004a001c191895b00ea020c02a902b00b241c426a90752cee1a8c02b8347130a123443280070646135c26c814106d2009c03b8eab1d5e016c1938329064a411483188310f3a08343f7887d053a0a9c28f898d00163c0c20992ca810702fc394805920e241cc218800700aa40ac02b904f0476050403980230106408c193904520c64b347d586312a3641040ce90348107001c03ec3230105001e02a902b00b241c426a907500ae413c03a807900fa02fc3cc80070d4613e205fc05920e241cc218805700aa0d1c432902b209e08ec0a0805b26ca261424d897880fb015c02a83472056016483884d520ea413c03a9677130a1a8c00387950e4a1ec45c69023097a12e48369077110210bc1f98507080901ae03a80252bb900660c78a8280271564a9b400b80fa41640b6807d20b20064904801322ba01ac7fa80e10016482c06290f3027e04240c087ff240e02862789656803301ac00c93af0016482c06290f30026457405f912711fe05cc26a81d880d701f40964019818a43cc03e905900264574398801901da01ac7dd9519224d01ae06290f30016482c009915d00fa416426a92070ffe028200cc7490026457403e90591fea038400c81b30c9d0066009915d018a01aa005c01322ba0314879813f00fa41640d9810d0e92002c7fa864f25cd002e03e9059002645740669209037a031487981b3224e042409f810d0e6204c45f6816323fa0d448e4874906f603a4026800b01da2de44c9844d241e480c02087050486466400c81c6821b003c009915d019a2c1c90684b90e4a01f482c801322ba06cc893954521550336009915d018a43cc03e9059001600740ae8163215647c406691fd17da01ec39b872f0f361d1c460989b233247e47a38ff4819b01f40de9058818b01f40dc905880fb01f489380bf8026457427e811e8143482428a800e80fb004c8ae800b00fa0aec05080c521e6042408683230d0e04dc05f8019019a47e48cc91f10002090435196b706b64724118869f09721b0a09bc0c521e6004c8ae813f01b604dc39e96e4826f031446a90f2821b004c8ae80c521e604fc06d80211da503160dd80a102ca031c00981bf018a004c1f640b18e4a1d2454140a18026457485581651d3e036c54190ab0026059474f810701323ad203ec1650026457406d892d0e321d1c050801322ba24b438e8733016243cc084807d23f204dc05f8021001e000425c8687021904de009915d125a1c643a380b121e604fcaad410d802645749059657240e145490495cd2e0503361b380208163573c05840c5821a5fea058c01322ba24b438c874702ca036c050407d818e5b9c8e4801322ba24b438e875702ca036c025807d233200fc11b80b102fe)) (q (ReplayFast.packedGroup 6 0x217442c8b5b0fa21fec34f809f090e174430d850102fe0af416181b51ee249ea025c50316d2097c45f88c308b6181c2f1804b0f9a1f443e587c50fe2208448384790a3a60ecacc98930c4d012e45f88c308b6181c242848715f2178c34b934d03b2071c42e885f01ba10cc3fd86ff2b32624428e400d801a00cc1368dbd0c3e012c2538b670da2097c14a92a70cfe1484298850d24e2171c2e58501014a024c42e815126bd024e55886cd08b6181c2f187d10ff65fd47118487021a5664585817f018e0b945208b59290208440f0404b801a4b0c6de826d0066003430f84a700961b4412f809304da1b4412f85e31b7a181cac083ff0afa005c271816e8127116c30385e316aa2294454868b1ce23a04501885d03b213ac27680e70f8e1f443fd8907090a566445c85872861012e368825f08b6181c2f185030cfe1b9493885c700960cd45aa868b1ce2028c42e81d90fa21fec52084852b3245e4207856f0ad22d62025c45b0c0e178cb9b885d1ce2250c55a8b0f04ca1b3c102400d8a1a0ed41db83ad006609b40068b0b156202cc5b3817b200d003630f84a704da36f400683ad076e499422d86070bc6012c5878ab50d9e0994102986c8097116c30385e30d9a1a2c73881d910ba216c42c885f0f8e1f443fd97370fb21fa437f88f3090e1214baf804b01ba161c2c282572a621c1438a87b1117211dc04980bb050a033a12bc68b09da147c475813f0c92137412b426f857a05fa136c26f165e09b43518fd116621a2c1378b2f1b7a178c95e8aa504ee05fca408ad5266e2bacabc8b2684ef0bac0ec42738df649e2137cb230bc62cc46de869503b2270442e87fb044a091c42f86ff112622445928505016a145c073814d09ca4d9a136c0331659097e0068b4884bb2c840648b3084632cfc1188b3d160202e412e8b350cde53fc576425d8bda095c59c8b0104ba167c887425d8be611a47f5817e84af095c56b8b0104ba05fc12f8b3d0f1e00cc0a8425f84ba05fc7fb8b0084af09740bf8b010462095c87a8b3c84bb1814580825d04ae2a9cc018aec84bb2b5c12e8b3b160200cc59e89cb15d9097666a8b33290208da12bd47b01720ecc1188b3d0bc22c043028aed19aa5fc459d885d10b20e1c3fd86fb017e2cd44d58b32817f51a410595910812562405f423784aa217456b8257046e2cf212bcaed04aa216437d89cb25222c0495e8aa684ab4d3457642378ff602e4acc8033167615f466a9337166908c666a8033167508be28286f70932178c30287eb1042145c28e86270c4611040a680e7048e5332110c2f704da5f0a10ec10d166108569ab982d074508461e4827709990716247933f0956145a034c17f00d2309c1088c2909ce07146199879076a30bc61a94f1185612ec2818d55184507161108c290a1208443348c2709ce1a8c28d81c1042a21343f49277038a30ac2be8009185d071648c8c290a1208441108c2709ce145c334851b042a21343f49277087e070c0e289150d1e1ab412487070f7e211c9398531186a08749bb8588842b30a410a8210844330a428482110cd201a461387ef0fda1fa437d927728be527c2b782211855089e284945a8443054c5b74215a8ee308a108cc27186208440bf8021186230d46148509043a30bc10a884724e6500c6124215a9d2517c10a421d8656270210acc2b12ba2dba108c03318650836132828e83c71a7c36041cf861601ca045c3150725001e003808a817f001c05f41b1800e0d220d0c007067901f6003807c8037001c00d4191800e44520c6c007044d062e003821482eb001c1d7416d800e0a32038c00700e1051e0038560826b001c850412d800e26ca095c0071cd502ae0038cfc811f001c4db4079800e25aa03bc00703c501d600388d280e7001c4d44059800e265a02bc00713b5015600380aa80a7001c9b54037800e0bfa014c007135d009e003881e804b001c01b4023800e023a00ac8d7000f01d40d4812b00e60084007812d002a008c0138077000e0ed4c049861296a030491d820f0342275c186836111f9001e029800700ea06a40ba812d002a01640128023004e00a402a8a8b1322271c1e08173141501560ba8055039e015403c80750382003c2f08135092a1e7a02ac079025601d40e08021001e0e1c0a385e100aa55cc3cf8847092a0aac93997f1143d015603a81a902ea003c096805700aa25d40b689ac828f04ac0108075070e06a40c5800e80f304ac156800e80eb04ac010800f025a005403a805700aa01e40a381b509fa425427c8387031a062cc228ef30a123e3c12f859c828f015402981bf0256003c096807300ae008c06081471e7e131c25c83d107a60dda0c6cb7322d9062e096801500ae0154351803303162a1c50b816d892a30da0a3ca29025504de2409234826b00540128023004e00a450b8a0b143e1bdc507412d83220056007812b028e04ac0398137035204b4010819d06020054284805900f200041d983e113b212a409a8d630c6a37bca714137802a04ac09b8509001d04de02c812b001227640b6813702ca003c0108179036221640c641b1802a04ac37d94e928be06c44dd895d11bd06c637d928d2ae652cc36b418da13a4ddc3088a06826f27dc095801514aa14240b6807300b201e427e800913b228dc50f84a9026e2a020b6c01502560164010980f077a) (q (ReplayFast.packedGroup 6 0x153c8eb81d7045901e602d910102861c7c0218075247603f40ac804d2b36475c0e592450882091cb2896470f7646c49188765200101d603a913500f2035c02180fb001603bc83180f5200200ec03f923f087a02540438481246a108c01a8085013a5914acd82bb0456475a04ec04300f203d48008075226a035c07d800b01de418c01d807f247e10f404a8481246a50e4918846d010e108c1f8871d0f5a189204ac05b22020424a7d871d0e665bf4b2b8247047248d492292df23ad01fe03a9135008601e407780f510f24004831848d097a12e49188467248654540c4848111c248d41f8968080f301fc25c9243013a418c06f8075226a026403f805b220212f4918807920020624b39871111a901fe04a804300fe48fc21e805b2202050c03a9135021201347b684c12462010404e90630132037c08986a50df21c1c91a87350e321efc09981310196134405e800f248a06a424a84e7245e163c2c6835d0a66138205ec04302b2016c8808449131e210c538825b0732485204ec1a70085025603f923f0086056411a8023012a027480040a1834e418a04ec043098248c403a913500b6440404e9063022648d422492450142092490a409580fe025423684c12461025611a804300b6440491f814300ea44d408481590352069c9179063012a48541768359248a36244c78136812b010c1f1800b058608fc38d91b10682008203fd23f087a016c880814300ea44d4246804302b20134921854500f2400401d818908de0394b4687150e2e1f8438487c1046a129401184ef09e613542c392350892491203cc04302b2580c03a8127018201de016812c80eb0674021c075247e45a425c9243001e144c91d84512bc2010a03ac075246245a42608077248501d6271916900da010c02d910107fe10e403c91f901ee01fc04a921502b602841b68075246a4fac26a87dd2a3244d2050d245048608f48d881c923ad0256021824123620a7c8944079a2d2039c03f824500f2485203fc4e30086016c8809169027e0134b238735001e4facb7491352bc204242229657246901e6123823f047246c48eb8341017a5062021c05b220245a409f900101c201e425c84c1247e48c421c800f27d601fc89a84c70212025402180a12469010e00597030086091c11c92450abe475a021c05b0086440204ac0790972003c9f5923f00b6440407f809509aa033e3219234812b400403f9135012a45a402d91010212131c7dd87310e7a05ac1c8823080ff13f403cd169248601e425e923122d2490c800847109b6016c880807f226a042404a951310e501fe8b480e100b6440409f81b320c64ba4b584079a47e01de288800e80db038406d81c52001016e0d19169019e041c02d923f27d601dc0d781bb226a48bc0dc814d20c602641a591f904b203fc03f806d05760b1caeb91d680ef06ec1f4405b837206bc89a9169019e418c04c805b246a573c85c814500ee06ec917834b23f2006c91d8481036d01de02d9235035e44d48318157019e01e409d405b910619e40a5921500b647e42e28679035e44d40ab810722d2050403b923b0a26490c49b84b92171052e35a82b2820f06bc89a95cf2172041c8b48141019e592203cc09922d248540a581b700da0d2c24082c723f248ec03c91d682df4854120816f2361050606d81b920c5033eae783f50ca5016e8b4906301b6016c0a58141247e033cae790b9007a3aec16782dd27d505068b4814b035e44d404c8855069604ee0dd922e819f10f406797152475045609d81410046045490a41c5acfa418a0b7d2150476091412491d723f20a5c9224115849e475c046802700160f641c18021245e0afc0bf810b834e0b62081c2a10a7e291a067c433087248d41fc9230817b491433981df0a8209440818115220202f413a86752a3a5a5c2a7923f013e48d205ec673051502ee161817e816f2bcc57d8a9f0c160042052c61f2a65027eb2b873909aa3f2a014c24d005101e6126807881271a7c2cb93fe809700340498b69009609b45b2868b0c0e128457c86e91b16097c42d8ae30fd21c3459e40938126012c13680a5013e02dc0598671017a2f8a05bc0a50096027c558947b01260294025809f04da36f45858ab1117622dc365845b0c0e178c1818b3b0dd2076442e885b0fa21fec2428487044a2bdc20a80dd0ade091c0a98b510a4219bcbd9956301a609ac13482ef09661dea04fc04b014a22ec45b809304da181c6de80bb0d0e02dc13a868917c6181c04f956d045d02ee0528093009609b40599291108e49cca018b3a816f02dc008810a814b024c052827310b10296738826c8127012c5b38b3f04ba2d2a025c00d04da181c6de804b0126138c052800f0a0a071c322930e814b1b2c22d86070bc62d2c3c68b3f038a02ec9878517002e2d7420786470fe215bc34f944110221f443fd826e8127012c006826d1b7a024c3c680bb014a2cfa05dc45b0c0e178c24295950f9902965a5840f08362d74052884f135651245aa40a58d3e19e430385e30ff651343114093809609b46de8093001e027e2f1869503b2500c42e87fb044a091c22d86070fa2121c06e8485082201443e388f310b21bec28281c71356241c27483528127012c44c889716660954939822e809736f4136800d0c3e129c0258b690d9a116c30385e3167a1a544e0955103b2) (ReplayFast.packedGroup 6 0xd4af68e830a06010c8ec931710ba21649c0928d00a2099c9fe8d091a76345c2f4950e80a326f467c8d75032e35a2021cdef0cae1b62018c2bb2a4213dc34f86af0d46016c00e820f01ae03e43b6836b006a00c4214886d2bda57548b78b7b25e100f615d83870752013c02386410d0e1b1c00786c10d3e1abc344906509c6123403c9831076600cc35181c107aa05d4104803d008607bc1a740438c260aec320848d064654841a280510762010a028c61300de0f0c02880b715f101be67c8ced19e237bc33798c480a30f0c0288d1d1a3e409c69240518786184c98b885b10b2217c3ec928d0dfe0e5cc2e851902ca059c32a90ad02e2137201ec1c1001e00f457d8d4b00f6142442886ff0a3100f615d8051007a08c45878b6916aa2d74367826727fa0c54337820280a336840e0800f057602243b887ed100a01fc307821901da24c40288435010e2a5c5ff8d9b1cc638cc02a82650bd6128c3c58337032e106416582e9025e146404d806f0a0e117a043c1c10a12146203fce57137a39b42f3866f0e2501ee6a58d33010e34f2023c5970ade0ecc1d48387009e00cc04783ed077a01ec023807f15ce2be45028a9e80ff15bc2cb804700fe184c9fe938310c22b1a023cb0f15f6011c5ae407b8b2e0ea404a804f070e023c1f683bd075202642cb8a990c2602743d3807a813b184c988885b158d02662cb800f0c260e1c02780992622216c04783ed077a2b1a04cc5970b3e15bc1d983a9009e026401985970ade3504692883f1a2d02662848def001611a436c89bd108e1a4c3e992730a4902562cf856f006602546a58d431a7a349c007850928be213c9c0883f1a3102562cf856f01122014498807b1cae39b413383bf062a53140074089a51a1bec9fe8d9b1b0e003c043c50928bd01fe0ee8b0e80f715bc2cb8e0480f3197425b405585a6421a027c07900aa140c1858309009e0c1417e80330126016c0d086c70d12167c010817f06ca37bc0c2884f108e4e04939821f05ad01e6185830900b6013c36381cf0d0e04a40ca84ca80eb1b3c069406d876e601a032c24b06c5017e043805e80c30f9c00a83e880ab0c2c184805500b713d427b802280ab005402786c70c6e4254007404f87ba004a00ac3e100290136c2f8b668087397c4de404182aa154a01ec17f03d60efc58740298cba132a013c04b03e1006eb3e91431e7e069478e8f3f00360084191833f033e0f8417c401988aa29c2009c013002a01b48b440158026069c83180df01b2037491d900123f2046431784a68027016c88080272172041409e8123002a48fc02d91010082135491a8029247610f401390b9027a00f4026872926ca006490a83730476091412491b123ae47e492281df0abe0d54009810324da0b3413f401980b644040268027217200f409e8015247e00a491d843d0e524d9402084d5246a003c00c93ea8083005491f805b00c100a602d9101004e42e4082813d008245a416e80288083010491a84452cd9010600a923f00b6440401390b9020a04f4026843309aa010402180fd00aa48c4027810f094d013e00a923f00b6440426a8433004e42e4082813d278e013c2c197f92489018688080272172041409e81330e621c94a4a838902410156225823502de057c0114043804e42e402d910105ba231a00cc3e3001608e4123823f23ae491404491b0802b015400a923b004e42e489a801922d203a449b4019a26a010c00a923b00b6440401390b9027a01340b08061030e3b8c07a84b5003248c40d381a9004210dc831922f064606c404c8125171a49148eb87290a9a20ca030d13500b6440401390b9020a04f40908cd10e461c6439d81a70352418c917809900ca0efc4f640438086067402d9101004e42e4082813d00c20484391871900860aec00a923b226a0284032c0df2c89018602182bb002a48ec01390b900b6440402a91350032069c010906306460194b224055833a010e00a923b00b6440401390b9020a04f48b480e9126e44d41fa8028808300f4b1b936500421ca4b4f401981d2037c0509168802b00548b48019004e01b489a8937217100560b0845109f200540d4922e802b1a8c22880fd02c2008c00a823500b6440401390b9027a485403d83592d0d0066013801908a20b740b0953501fa008c00a819b00422e0c1f34019833a45a4036805b2202009c00c90b8805302c409040278086006c0ce91348037016c8808109008601d491d80fd004e00a4b8b8451022a0054098801b2d6500a60218075247603f402d9101247e595c067401b80ea48ec021805b2202114400d80290359009e39b879b004e48fc0218075247603f40ac8451004608d402d9101022a5c5c33c86a3002a48541bf838106b60d6419191d7245e0a941e6869f0465009e02180a100b64404084804300ea48ec07e81590132010403080d901ba40048fc8055004e48c422595050046538424b802f02a61032013c0752476010c0ac8055248a1cdc3cd873100b6440403c91d700fe48d42228027242a0d6cb7a407f8aa2027a03cc04300ea48ec07e815900b644040268bcb049a111491a83f3013e1bd42a781d7045a0b5414d40418132016c88081430e6a1c7c3988109008601d491d80fd02b20134b2282bb00f247e402a92452ca246c4129802308961114918923500820fcc04f84890dea)))) (q (q (ReplayFast.packedGroup 6 0x357403483c50d2e353430881151aa24c5c42c86fb004e16442cb8d5328be142407c40279aba01a41e286971a9a184408a8d51262e216437d802b1aa6009ca2f402b8c2e17cc34197c50a8e5484c1340278a122bf200dc1d50035008e0b1825d16cd006e0d4801b02b212e440980150046069c0ce801500165af42e8846101d60374b408d4900fe02ec839401b802a006cbf580c1005612e403b401b8352006a011c0a10435006e03d8021001e12f425c81272d7a172c2e8846108c60094011906b09ea11549ed80b90036009a05cc5090a0e065405c8119020621a40904027897201ec01080610682032c01384511d7247d40ce80d320c244cc8d7924104861f7a03dc4b900f505263448a7701cf49cc401814900aa039c0db931681cf053407381348293200c939821f02925184ac241499b9205247048d47032e31ca03dc19d038a068c1ea8021002a0c8c17c84d3034e0004010800f02b200542848507024e13d402d8501025a549c2e8822300f5071619f802080db517cc098e1a801b0034036407b801a01ea04fc00d013d00f6006803c8087003402141c3801a0d920dcc00d20ad06de0068200829300340a441b3801a0e7208dc00d023501560068054835f0034bd641ad801a43ea0d2c00d0f1906860068e62833f0034692419b801a35a20ccc00d16c906560068dd4831f00347174189801a39220c3c00d156506160068af882ef003459e4173801a2c320b8c00d16b505be0068b2e82d7003458f4167801a2d820b1c00d16d1057e0068c1e82bb00346a5415b801a38020aac00d18f105360068e32829700346cd4145801a39b20a0c00d1c5504fe0068d44827b003472d413b801a381a09bc00d18e104d60068e0e826700346ec4131801a39ca097c00d17fd04ae0068d92824b00347324123801a339a090c00d1b5104660068dd0822b00346ad4113801a2df2088c00d17a1041e0068bae820b00345fb4103801a371207fc00d16a503f69b1831d0a020e9c2308463063e009207dc4fd0e8503ce0068b6916aa22cc55a401d81e6007409a40f9801a003c82b85050109006e0cc801a81ef2e6c077ca9f001a2e7c284800d173e2e64076884724e62e84a018b9681db53a4a658b9481d72c440258b2a81d303a45538ab5155a05dc55240e981722ecc5b88bbb172a22b45e140e7801a194463c40e5840e44ba01fc76b0ff64d142df8c66807700fc01d829310d5038e962894a81ab38a45fc403981aa00e45d98495177903862db838081bf17b46e940d98bc21b6c42886ff109e1fec24a810d30ce627428e8083848e11042749848804700b401180cb02ba04aa036d8a91ce5008e01180cb01b1013622980fd004500ce2b7857d02a6033a013c1630d7a2cda006c08300da05fc00680df009a1a2c0139879008e00cc3c78afc806755fc013c027001a2c6c01980df0afa0bca019c0df009a003458d806d02fe184c3458033154655a41974033801a2c6c2fe83b700da003402680df006602145748271266e07aca608b1680db0034026803303e2037c0708047009a003434583ad266e505c1e48b170cba2ba4036937106de2a8c58d81f512150386a408026801b003499b8027806656bc013400d928656bc026800d01be053c5958b4f161239c4290885d2fea0a62026d2ff1286020c58780df01c2011c0718033009a4a9c55a404d96aa013418981ff27e1038ead7808316c50386041987916c6020c00680831641037e06f80838066020a06fc0332b5e2fd40258b1c8073126401c40dd94c6003a013c027016e0b2206dc68926bd036618c81fc81a748ac2858ffa819f347404ec0d31a7634a469e8af10a121a544c3898b019e34e433484e7013a514c28b82270fd223ac07486a90d5a10fc12480210646594a067c0d31a7634a469e8af10a121a540678d37002600843438031070e0ecc60c89a5079a2114043860b011e078c69a40d395e2033c1708d36819f34f45788d1d019e34e400789c110b200cc37d8d3b119255ca067cd1d1a0634a406784e71aa9033e2838d0281970e141c18022817b176413e827b0155009e01382c8816f012c59040b187be004a050c0730c81027e559850515450276426885b28a1026e0108046813300540054095a5a6506408883a08113013c00a8008810f013c1f6408583e22c8203dc07b017101fe0b9906680f736a46ec8d09187622b46e5406f81d6038c808405187820c5434b82e2808f2b4c0258adf008e56bc571404795ae011c56a8ae5001e500c42e88590f8e1bec56980c90bda14144d596d7016640f456d404795be012c5694043963e012c5b0403d8776004a018c031070e018402781a907dd00c61c3804f008e1b1cc18803d07da01bc02883b3009e011c32086a300660c8c343838707521b1c360869f057600f41f6804300f20d3c9eb97072a420ef400786af0d1241942148813211e01ec0428c6b0062070c5368c6500fe300c383879b0702063c131407fa3a60e043cc93651e3e479a028c03d008e014203dcb0f16d22bec55a8b5d16621b3c13393fd0bde61c2028c04f070e0fb4363983100a1010e0278387007a0fb402386c73062010c9eb8051896a0142021c04f070e00f41f683a9008e1a1c36386c10d3e419403c9831076600cc021806f897201460da850080870ef4320834f0c261a242548085041e) (q (ReplayFast.packedGroup 6 0x6401b80650496278201bc079069d00cea9a8e4f0042006c05880331d2a017c3308001069900ce1e680150215007e1c38020800f070428d8503183900161188005000e072a002c007013e045401d8007003e001401986b3307a05fa00fc00f003e2d8c019817f307a0f34047808680672bec0b98162803f2bec00f8b5d0d3e21f45aa8033108e441c33c87ab217a054c01b81d507da0f3415b40338392058a00fc1630bc22bec301801f100a4c4437d88252d8a011c1d980bf00c22d541e685711f6e01ea00fc1630bc2007c0bf85b312625c74bc48046803f0bd41e683ed1662068cc6482170081001e00f8043003e001c01d818f02e2070c0b7805d02fd007e0038695022a007c0198047062619c4a85817f15d61844ab285e10bce2bd40f3809c8067001c00f8ae90066012c57a401f800e04544e58047070e0f0434a803b006607ec01e83390d3e003c37688590df6007c8768b4e803f0f0418a86950dda216c9dd984f10b21bec42e87fb27a6272c02380590d0e1b3c302806711162c5c290866f28be007c03a8503096614040b2883d04d609a437987530f5e020c7a781db2e71020e2bf8581080a207429e40678c0a566424c85050ade1b7c0e3403d800e04544e58047006600f40bf934910b21bec08a83c101a603ac02588ad163100f608a89cb008e00ec1d982f5007a0abcb3e8282807b00ec08a89cb008e0bd41d992c5079a019a019c03b076600c40c7947301c605fa003c03b000e045401e817f07861a54309931710b206e447d804707660c1437d85bb006603e4a2f4033819e07e45a84007801e1a5408a803d02fe0f0c309931710b21bec42d87e910ba1fec133803b0d9e020c1d981b9059217840198af72d7e05940428b510416001c0938548810b5ecc22c8084800f001cac84085a526517a019c69503f2139c019849c810705f408a403d837200ec08a803d0206011c1d98283079a069ca5e403d8372003c08a83c102f62bac0648084807700f402180a1022a020c132803d0bde0c1c427876b007602d40d28115016a2d8c465800f01b22cc205ac307108e49cca7f89c115e902860508163007a059c08a808330660612050c647022a020c132803d001e1b3c2f780a1308e02d42818505163618144e0885d10b2204494686fb08b2568c47140b58f122bd2050c03d013f02dc5b14083807a003c0c38aaf10de21ac55a86050bc2270434a8aa310ba027c24c87fb016a071c0ec80830c4500f60c180a1007a061c55881b70cde05fc0f389a4807b02840c18115032e00f40ca80ff0cde058cc238184832f2bdcc238b66832b00c40f3817e81ff2d54c2380ce8143060c08a80a102fe06dc07f81950bde2d9c0cb8afa836f003c08a818702e603ba050c183001e02840c380ef15622ad4550869703ce37bc04f94a8814304541328183032a058c0d28b6715f6079c18a803d20360e1c0504195b08e06140ca927d060d060e08a86a30372060c2f781b70397008c00741b78cd21a3c0fc98c715d506960d28b208143013c1de808703a6075404780a110261b1a0c7c69f000902e633880b882e74ff49c1885310c24d2459081a5299503fe0b18187030a184cc014005822a05cc0c7823102c606141e08005008e28342b7859702e24d0c42e9381107e05ba002c1e701fe058c0c283c106460a2433c8539030e60f44ab8004831f058c0c28697022a05fc018817d8f1e011a0b9c23102fa063c5aa85e715f6003c08a819702fe05cc50681b7039326ac59041b78b2e2d742b7884f270220fc59841738bce011c01e956b279e05ca0cbc0310b66011a0c7cafb009e045433b81e70b3e5f4c0bf86c116ba0da43f1417d801e04540be819510b24a3437d818f013a079c2cf817f03ee283441a8046832b500c575418f93562ba20bec00f009e4e344e58859008e4a3437d8031070e19ec50693f502fe41942cf90bd1f3a26944d58aa282e70014b9d983c82a71a7c0c586c0822b003c5878173022a2c2c57f89fb15f9045657f817315fa17b408a850500ee1844374885d10b21f1c37d96d713560ffc9eb8b04822b1a5411840779612012c03b40d396122d8c0b3811501a62abc0a78010822b059c02381f32ad5034e57a8b6302ce0b2408a8b4f0cde034a08ad80b0672054c0bf82b516ad040e47d885929fa4df494540d382ce003c9b98b1a818b031407b40cb87a6002a060c001002502ee59d800f031e142471880bb1ae6014469140bb8042063c28480bb10b21beca2f94e91c3a0e945ec40bb9c625ef4a408c5281734dcc9488aa2800b18642fb8659000a088203fc031157901ee2b8860315f60e1c1d981630cde05fc3fc8931043207a4402880b262219f476a928d0e02209458781f7061e074413388190f220b2c24f85ae80ef009c674402b86366352013cafd1aba1a5c6a68027137a00ac6ab8d511aba184408a85090ece4ddc4228d5910b22e8c37d947f28be32244ae8d528057357434b802b108e49cc9af402b80560452013cd5d022a2bf40138d571aa24d342848464804f35746a686110d2e045401385912bfe354a013cd5d15fa353408a80270d2e01dc6ac87671aa101de6ae8afd1a9a045430889d9081e354428486e9108a21745d187d102fa079422c9420804f357403483c5004e355c57e8d5d022a5c6442c86fb00571784ab98d50804f) (ReplayFast.packedGroup 6 0x1f42849585108e441c03f80c516fd01fe17582650116308203ec12f05d60552006c331001901ee03f800c803b00740064077810e0032018c0310019010e30f804280eb043c006403980720032014c02900190026004800c80c7187c031407382da0032022c045001901c60f6800c80db41ec006406ba1d20032033c61f035d0196047800c804f009c006405f8102003202ec0730019016e4ec800c80b3187caf240578b3e003202ac597001901462d2800c809f1904006404b8cd219c40594045805201c201cc0291e79009e01498de801b009c02280390d3a362c010800d257a0f2c01b8b63155e2cac281804a8073362c01c4027800a003c0138045001a142402880df001a55cc42787c70a12374c70484a702d24aec06a802b2ae6214437f884f0f8e14248218527023e070427180fb01c9009e002800f001a14240228d711b2a009c423927328063592013c00d2996009a022c0cd1b1633d46968013076603bc6898d07001a01146a3404b8c222112012c04b07dd003609f800d1b1600840b3400d82821a740958131001a0f045fa818902ce04ec08c8507004260dc30881b308b61bc442e80c70f8e1f449b7933f090a0414092840f06721a7c09e85e92ac611cc23c813705120ffc057822900b20c6c1fe802500ae5b02014c0010051012e01f8060805302240028179005200fc025804f061200541fd4029807e0224002839f07420c7c1d1827d00960c1403e866100aa013c18182fd02fe011c9a980290a06003c1ff87d701e6085430986e910b21bec0bf81c3252203a202ac089007e012c002809500c1012e6c58089000900fe1e980128073008459c403380c200041f6402387da006409c4001807200cc011800105fa0c14027808902fe0f0c3098fa1002206e201cc0330002022408a40338046000417e8305009e02246c5800f008e05fc30981510dd2216c42c87e90df602e40cc817709ce1c0c0c240238002013c0448017801e008c59f4001802e000401981630066005c01c8001009600fc70b8669260a213c3fd803d05ca0872025c00116cd00fe007801700660004011403980022d8a019c017006600ac000816717ea19a40008b39155e053c2f798c48067005c00082e50c0a003c0158005060606b41d480470dd2076442c84950df65b140b74017802e00e4019403b8932125409040398c0a00e42f0803b0042026c33891032ac900ee2f082e50752003c00285092ae6084c423856f24e6036c506403985ca00e41d483b3007603dc0cf85e50d2a046c0ec403ba69a2164946803b0b72179498481068077003c9a6885d0ff604344ff856f141a1a7c0ad8111102e066a01cc2e50042026c007818506224d3442e87fb007206b4086816e80730eac17a806b00ed00ce00b83dd05ca00cc01c83a90756003c010809b155e2bd433880b90bde1a5c42795650ed616fc30593452ac221f45a74039800a00cc01083b3001e142401c80ed1a42211c93994031a2500e634b8051175621143088d64806704fc0b3802107520ecc08298470255005e00783dd007621f434f804b002e00fc01583dd002a00cc0d0812f02460d0c04b4033807a0b9401c8823021a01546fe810d006632d202ac10d17a500ce3378032807f005c010804b07ba00ec43e82e500ee2d54023816307564fec55a884f007e2c8200bc04b007a00ec34f83a90766525c506800509c615bc02a8509002e28342b782e50a123fa43048147189901560a5812f0d3e28342b79497028e0554197882330e60572025c13107ba00ec43e8e5d18d20b949fd884f108e21443b591070dfe029c1d483b3292e2d8c6ca8bf909c61424132851b05220604807403b8076029c01d81311b920f7400a82e507520ecc5b18d951c5a2fe428482650bde53a442788470ed64e048838e091a8e0a44c64880d011602bc1ab8474807700ec01ec5e10bca04bc1d9802102c500ee172803b1b1e3f7c313403b904620843e58039028a04cc0a6933f026900e637d95852ae60692019c1f5041900ae1d585ab0009006600380050056068c1e5801b0162006403c8033006f05e407e4033800a12d414481790d3e0aa408b80bd074d0066003800501620f2c0ea81a30056006c04798e7003100ae058801b000e001400a81612a6a59dc0d183cb20ca006606e8f5e800f02c400381a900020182003c1d50042006c0158019000e016a015c0b102c20f540d8854a800f069c058801b001e068c0ea8813006602340108371007612d428186ab29c2064c0b084e30382067427d802b000e02b405580250552024c0c5818d0d3e549c01b85c70c020a8ca23851b0fda1fac37d927300ba1bbc99386e900aa191403640078162005400d800f03460754409803300420dc401d85030d56058427181c10ba6063401c80070cce146c3f59273009605a461b8d18800f006c01086ab0162003c0d181d5102600cc1b8803b0a0605842e9818d033a12d4a70819309c60704047892f214605a454c80e70fd6001a01cc16103aa174c0c6819d29c200cc409800f003600f404790a302d200e40d988e91532211201ec19d0042538401981d5102602c400d8193001e005427181c1006e199c01e851b0fd649cc025805d82d20732025c8e9213900f60e08149054500ee010819d005604b2019c1d50042006c00a83cd0066042c00cc0b102c2))) (q (ReplayFast.packedGroup 5 0x1d40e284b900290046008800100ea00ac051401180223cfa00ac0650d8d00460108001002a006c0068075032214048648345006a172c2e8805f00d500060608001002200740108687004a0cfc00d86c30d3e1b1cae7800f2a6e05640128021067e1b1c00f80370d46008c00a802500420cfc1918037004e06a408040278a1e06a417c401d80421a1c012801100020cfc00d86c30d3e1b1c0ac95cf001e00dc3519537003e0074011d25f221244fc931810900f900762818063003a1e247ef401f814a0132008c001004a008419f8011001d00060118001006e28a2008c02b002200ca000c019003e00940158023007a00540ea800100421b1c4978175085a074c02681a3069e1a1c3618673064600dc726805317be319404c81010082166c08e806f0e89008e0008021004a008c00c80f507be0d3c15392cd005a1b1c4978026804700040108687004600ec0d5834e807700dc01282a71e8e00f40df81570b45008e0108687004601642654023806e009401186c707ba39e2011c00100420094158834f054e00f40194001804200941998001005600f40114037804a00ac01e8021070e0094000819d07d9009601281a9003e0182013c20f0b4205d2012c01f0049007601d8066802f032c168807f2c225044218905a800b00140218017004e06640b181850d2e0f2c0b78611006e4c5c0f5806d01a2011400e4037802e058c007816f0c22010c0138199079621743e89381006e016c20795a102d500de00b817102de010c0bb81c300e205fa013c01702ee005c0c2800f09ce009c42d87e90e0601a2013c01702c639c40b74017800a00dc95e8047154e17bc05d8669002e05440134047800a00dc95e8017001e015c99394030c2605fca40804700962cb45529291109a2bac3f4804880af00dc02b80051b16012a02bc8590df6001402b929100d3362c0234057801e216437d9373000a4af45514037800a010c03d8047006e216437d8068806f010c0028017006e4ddca018b2900aa007201bc043000a01ec0238671002e440c0398aa70bde009ec638b22802f010c00b800500f6011c01b8503004e15bc02b8b5516be01cc55a40278086001400ec029009e009c0bc83cb07460e9c32e866100f20e2c1c683df056600740df4037800a0f2c01b4043800a0f2c0218503006d010e0028d8b008e02dc00782371382216437d85f5008501fe12280e080fb050cb2b843309aa534a034c00f00260eac05c403f8042001201ec00f00230f2c1e6803f077a002c0028013007a181403e82eb00d260cc008815e80fb03dc34b971910b24a3403e832d27fa044a03ecba50dc6041a01ec407007a) (q (ReplayFast.packedGroup 3 0x2401f8003000206d40034009833a000a003c009070e01da001c001000600ac03a40038042030400083870006001c00a4003801628a4060801300020034001800b14d1000e010832300020304a6e86a30026002c2819707001e00a4018838700ee2aac02783cd00aa02a400180c3005e02440dd972d16f62f3400b800b1d49003e000800d87be006400a400b80421a1c19180110002003400486a300520e1c01c803100ee0d1419d95cf037a0f3413a800f0d3e04a425c82610d8e25cc005805100ba578406b80cb00420c8c000832100fe0bc43bc87190b6a248cb228fc4801729fc0058aab00fd00360088001001a) (ReplayFast.packedGroup 0 0x501e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36866 : (runProg 6 (evenMask 217) (s36866,get4 s36866 0) p36866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h64 h78 h79 h91 h96 h102 h106 h109 h111 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s36866 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R (R (R Z6847 u30 30) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z897,(R Z4530 u103 103),Z7665,Z897⟩,⟨Z1718,(R Z5193 u91 91),Z1718,Z1718⟩,⟨Z2806,(R Z5745 u103 103),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z167 68),(R (R Z3992 u78 78) u91 91),(R Z7058 u30 30),(R u68 Z167 68)⟩,⟨Z1076,(R Z4708 u127 127),Z1076,Z1076⟩,⟨Z1984,(R (R Z5318 u91 91) u107 107),Z1984,Z1984⟩,⟨(R u121 Z2979 121),Z5974,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z384,Z4181,(R (R (R Z7256 u30 30) u64 64) u128 128),Z384⟩,⟨Z1221,(R (R Z4817 u78 78) u107 107),Z1221,Z1221⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R (R Z5447 u91 91) u102 102) u112 112),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3339,Z6314,Z3339,Z3339⟩⟩,⟨⟨Z654,(R (R Z4334 u91 91) u107 107),(R (R Z7478 u64 64) u128 128),Z654⟩,⟨(R Z1420 u32 32),(R Z5073 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2679,(R Z5570 u112 112),Z2679,Z2679⟩,⟨Z3563,Z6646,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3826,Z6896,(R u65 Z23 65)⟩,⟨Z942,(R (R Z4596 u107 107) u112 112),(R (R Z7726 u64 64) u128 128),Z942⟩,⟨Z1789,(R (R Z5221 u91 91) u127 127),Z1789,Z1789⟩,⟨Z2878,(R (R Z5806 u107 107) u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4023 u78 78) u112 112),Z7098,(R u65 Z207 65)⟩,⟨Z1115,(R Z4754 u78 78),Z1115,Z1115⟩,⟨Z2052,(R Z5359 u102 102),Z2052,Z2052⟩,⟨(R (R (R Z3050 u91 91) u107 107) u127 127),Z6066,(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R (R Z3050 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4210 u103 103),(R (R Z7331 u64 64) u128 128),(R Z462 u42 42)⟩,⟨(R Z1282 u91 91),(R (R (R Z4848 u78 78) u102 102) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5477 u91 91) u107 107),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,Z6394,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4367 u91 91) u127 127),Z7516,(R u79 Z737 79)⟩,⟨(R Z1496 u125 125),(R (R Z5101 u91 91) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2706,(R (R Z5657 u102 102) u103 103),Z2706,Z2706⟩,⟨Z3593,Z6719,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3862,(R (R Z6945 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R Z4658 u112 112),(R Z7764 u30 30),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R (R Z5261 u103 103) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2910 u128 128),(R Z5844 u112 112),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4042 u78 78),Z7145,(R (R Z276 u78 78) u102 102)⟩,⟨Z1135,(R (R Z4775 u78 78) u107 107),Z1135,Z1135⟩,⟨(R u106 Z2180 106),(R Z5397 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3100 u128 128),Z6142,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4252 u127 127),(R (R Z7391 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1328,(R (R Z4883 u78 78) u112 112),Z1328,Z1328⟩,⟨Z2601,(R Z5501 u91 91),Z2601,Z2601⟩,⟨Z3452,Z6486,Z3452,Z3452⟩⟩,⟨⟨Z758,Z4403,(R Z7568 u30 30),Z758⟩,⟨Z1566,(R Z5136 u102 102),Z1566,Z1566⟩,⟨(R u53 Z2732 53),(R (R (R Z5692 u102 102) u112 112) u127 127),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3670,Z6755,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3886,(R Z6997 u30 30),(R u4 Z148 4)⟩,⟨Z1023,Z4682,(R (R Z7832 u64 64) u128 128),Z1023⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5296 u112 112),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u121 Z2938 121),(R Z5861 u127 127),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4141 u102 102),Z7197,(R u4 Z345 4)⟩,⟨Z1180,(R Z4796 u78 78),Z1180,Z1180⟩,⟨(R Z2215 u47 47),(R Z5414 u127 127),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3206 u125 125) u128 128),Z6234,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4297,(R (R Z7443 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1363,(R Z4899 u78 78),Z1363,Z1363⟩,⟨Z2657,(R (R Z5535 u103 103) u112 112),Z2657,Z2657⟩,⟨Z3503,(R Z6550 u30 30),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z843 65),(R Z4490 u102 102),(R (R Z7604 u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R u96 Z1646 96),(R Z5174 u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 Z2755 53),(R (R Z5721 u103 103) u107 107),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3727,(R Z6796 u30 30),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3789,(R (R Z6855 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z905,(R Z4538 u103 103),(R (R Z7677 u64 64) u128 128),Z905⟩,⟨(R u106 Z1746 106),(R Z5199 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2810 53),(R (R Z5749 u103 103) u127 127),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3996 u78 78),(R (R Z7067 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1088,(R Z4718 u127 127),Z1088,Z1088⟩,⟨(R Z2002 u47 47),(R Z5328 u102 102),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2999,Z6002,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z398 1),Z4189,(R (R Z7282 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u96 Z1226 96),(R Z4822 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2364,(R (R Z5452 u91 91) u102 102),Z2364,Z2364⟩,⟨Z3353,Z6330,Z3353,Z3353⟩⟩,⟨⟨Z661,(R Z4346 u91 91),Z7490,Z661⟩,⟨Z1435,(R Z5081 u112 112),Z1435,Z1435⟩,⟨Z2689,Z5577,Z2689,Z2689⟩,⟨Z3570,Z6666,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,Z6910,(R u65 Z27 65)⟩,⟨Z956,(R Z4606 u107 107),(R Z7735 u30 30),Z956⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5228 u112 112),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R Z2885 u64 64),(R Z5811 u107 107),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4027 u78 78),Z7113,(R u65 Z218 65)⟩,⟨Z1120,(R (R Z4761 u78 78) u112 112),Z1120,Z1120⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R Z5364 u103 103) u107 107),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R Z3073 u64 64),Z6094,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4228 u112 112),Z7344,(R u106 Z482 106)⟩,⟨Z1304,(R (R Z4854 u78 78) u103 103),Z1304,Z1304⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5488 u91 91) u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,(R Z6410 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4376 u102 102),(R (R Z7521 u64 64) u128 128),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u96 Z1527 96),Z5109,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2713,(R (R Z5661 u102 102) u103 103),Z2713,Z2713⟩,⟨Z3609,Z6726,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,Z6962,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z4665 u112 112),(R (R Z7781 u64 64) u128 128),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R Z5265 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2917 57),(R Z5848 u112 112),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4046 u78 78) u127 127),Z7159,(R Z302 u15 15)⟩,⟨Z1151,(R Z4780 u78 78),Z1151,Z1151⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z5401 u112 112),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R Z3104 u128 128),Z6162,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4265 u102 102),Z7399,(R u4 Z561 4)⟩,⟨Z1335,(R (R Z4887 u78 78) u112 112),Z1335,Z1335⟩,⟨Z2609,(R (R Z5507 u91 91) u127 127),Z2609,Z2609⟩,⟨Z3470,Z6498,Z3470,Z3470⟩⟩,⟨⟨(R Z780 u15 15),Z4410,(R (R Z7577 u64 64) u128 128),(R Z780 u15 15)⟩,⟨(R u96 Z1581 96),(R Z5142 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u117 Z2738 117),(R Z5698 u102 102),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3677,Z6770,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3967,Z7009,(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),(R Z4690 u127 127),(R (R Z7845 u64 64) u128 128),(R u53 Z1041 53)⟩,⟨Z1933,(R Z5302 u127 127),Z1933,Z1933⟩,⟨(R u57 Z2947 57),Z5866,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4161 u112 112),Z7220,(R u4 Z352 4)⟩,⟨Z1185,(R (R (R Z4801 u78 78) u91 91) u102 102),Z1185,Z1185⟩,⟨Z2249,(R (R Z5419 u91 91) u102 102),Z2249,Z2249⟩,⟨(R (R Z3232 u47 47) u64 64),Z6266,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z607,Z4305,(R (R (R Z7452 u30 30) u64 64) u128 128),Z607⟩,⟨Z1394,(R (R Z4903 u78 78) u127 127),Z1394,Z1394⟩,⟨Z2662,(R Z5540 u103 103),Z2662,Z2662⟩,⟨Z3530,(R Z6562 u30 30),Z3530,Z3530⟩⟩,⟨⟨Z864,(R Z4502 u102 102),(R Z7633 u30 30),Z864⟩,⟨(R (R u96 Z1655 96) u128 128),Z5179,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u53 Z2759 53),(R (R Z5732 u103 103) u112 112),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3756,Z6806,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R (R Z6873 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z914,(R Z4545 u103 103),(R Z7688 u30 30),Z914⟩,⟨Z1770,(R (R Z5210 u91 91) u102 102),Z1770,Z1770⟩,⟨(R u53 Z2820 53),(R (R Z5797 u107 107) u112 112),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z175,(R (R Z4005 u78 78) u103 103),Z7076,Z175⟩,⟨(R Z1100 u30 30),(R Z4725 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2033,Z5335,Z2033,Z2033⟩,⟨(R u57 Z3003 57),Z6022,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4195 u91 91),(R Z7297 u30 30),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z4838 u78 78) u102 102) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2467,(R (R Z5459 u91 91) u103 103),Z2467,Z2467⟩,⟨Z3372,Z6350,Z3372,Z3372⟩⟩,⟨⟨Z670,(R Z4356 u91 91),(R (R Z7500 u64 64) u128 128),Z670⟩,⟨Z1447,(R Z5087 u127 127),Z1447,Z1447⟩,⟨Z2693,Z5581,Z2693,Z2693⟩,⟨Z3579,Z6682,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,Z6923,(R u65 Z31 65)⟩,⟨(R Z968 u91 91),(R Z4616 u107 107),(R (R (R Z7747 u30 30) u64 64) u128 128),(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),Z5232,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2897,(R (R Z5815 u107 107) u127 127),Z2897,Z2897⟩⟩,⟨⟨Z236,(R Z4033 u78 78),(R Z7128 u30 30),Z236⟩,⟨Z1124,(R Z4765 u78 78),Z1124,Z1124⟩,⟨(R u57 Z2097 57),(R Z5370 u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3086,Z6102,Z3086,Z3086⟩⟩,⟨⟨(R Z514 u15 15),Z4234,(R Z7357 u30 30),(R Z514 u15 15)⟩,⟨(R Z1314 u30 30),(R (R (R Z4858 u78 78) u103 103) u127 127),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2560,(R (R Z5492 u91 91) u112 112),Z2560,Z2560⟩,⟨Z3424,Z6430,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z745 79),(R Z4393 u112 112),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u79 Z745 79)⟩,⟨Z1533,(R Z5114 u127 127),Z1533,Z1533⟩,⟨Z2717,(R (R Z5677 u102 102) u107 107),Z2717,Z2717⟩,⟨Z3633,(R Z6738 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3878,(R Z6972 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4670 u112 112) u127 127),(R (R Z7793 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R Z5281 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2922 57),(R (R Z5852 u112 112) u127 127),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z315 79),Z4125,(R (R Z7172 u64 64) u128 128),(R u79 Z315 79)⟩,⟨Z1160,(R (R Z4784 u78 78) u91 91),Z1160,Z1160⟩,⟨Z2193,Z5405,Z2193,Z2193⟩,⟨Z3158,Z6190,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z574 68),(R Z4271 u103 103),Z7414,(R u68 Z574 68)⟩,⟨Z1339,(R Z4891 u78 78),Z1339,Z1339⟩,⟨Z2623,(R (R Z5525 u102 102) u112 112),Z2623,Z2623⟩,⟨Z3481,Z6518,Z3481,Z3481⟩⟩,⟨⟨(R Z784 u32 32),(R Z4418 u127 127),Z7586,(R Z784 u32 32)⟩,⟨(R u96 Z1633 96),(R Z5146 u103 103),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u117 Z2744 117),(R Z5703 u102 102),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3684,(R (R Z6778 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3980 u78 78),(R (R Z7021 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u117 Z1058 117),Z4697,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,Z5308,Z1942,Z1942⟩,⟨(R u57 Z2953 57),(R Z5870 u127 127),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4166,Z7227,(R u68 Z366 68)⟩,⟨(R Z1207 u32 32),(R (R Z4807 u78 78) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2266 u42 42),(R Z5425 u91 91),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3237 u47 47),Z6278,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4312 u127 127),Z7462,(R u79 Z637 79)⟩,⟨Z1403,(R Z5061 u102 102),Z1403,Z1403⟩,⟨Z2667,(R Z5555 u107 107),Z2667,Z2667⟩,⟨Z3538,Z6577,Z3538,Z3538⟩⟩,⟨⟨Z877,(R Z4508 u102 102),(R (R Z7642 u64 64) u128 128),Z877⟩,⟨Z1659,Z5185,Z1659,Z1659⟩,⟨(R u53 Z2763 53),(R (R Z5736 u103 103) u112 112),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3761,Z6820,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,Z6887,(R u1 Z18 1)⟩,⟨Z935,(R (R Z4549 u103 103) u127 127),(R (R Z7704 u64 64) u128 128),Z935⟩,⟨Z1779,(R Z5216 u91 91),Z1779,Z1779⟩,⟨(R u117 Z2836 117),(R Z5802 u107 107),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4015 u78 78) u107 107),Z7086,(R u1 Z186 1)⟩,⟨Z1107,(R Z4730 u127 127),Z1107,Z1107⟩,⟨Z2044,(R (R Z5354 u102 102) u107 107),Z2044,Z2044⟩,⟨(R u57 Z3013 57),Z6038,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z440,Z4199,Z7307,Z440⟩,⟨(R u121 Z1270 121),(R (R Z4844 u78 78) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2476 u47 47),(R (R (R Z5463 u91 91) u103 103) u127 127),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3382,Z6366,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z733 79),(R Z4362 u91 91),(R (R Z7511 u64 64) u128 128),(R u79 Z733 79)⟩,⟨(R Z1472 u30 30),(R (R Z5093 u91 91) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2698,(R Z5585 u127 127),Z2698,Z2698⟩,⟨Z3585,(R (R Z6710 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z6934,Z35⟩,⟨(R u4 Z976 4),(R Z4650 u112 112),(R Z7755 u30 30),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R (R Z5251 u102 102) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2906 u128 128),(R Z5840 u112 112),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z248,(R Z4038 u78 78),(R (R (R Z7136 u30 30) u64 64) u128 128),Z248⟩,⟨Z1128,(R (R Z4769 u78 78) u91 91),Z1128,Z1128⟩,⟨(R u106 Z2175 106),(R Z5386 u107 107),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3093,Z6118,Z3093,Z3093⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4246,Z7365,(R (R Z543 u91 91) u107 107)⟩,⟨Z1319,(R (R Z4872 u78 78) u107 107),Z1319,Z1319⟩,⟨Z2582,(R Z5496 u91 91),Z2582,Z2582⟩,⟨Z3430,(R Z6454 u30 30),Z3430,Z3430⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4398,(R (R Z7556 u64 64) u128 128),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1544,(R Z5132 u102 102),Z1544,Z1544⟩,⟨(R u53 Z2725 53),(R (R Z5688 u102 102) u112 112),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3647,Z6744,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3882,(R (R Z6981 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),Z4674,(R (R Z7814 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1871,(R Z5292 u112 112),Z1871,Z1871⟩,⟨(R u121 Z2930 121),Z5857,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4132 u91 91),(R (R Z7187 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1176,(R (R Z4792 u78 78) u112 112),Z1176,Z1176⟩,⟨Z2209,Z5410,Z2209,Z2209⟩,⟨(R (R Z3182 u30 30) u64 64),Z6214,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4290,Z7428,(R u68 Z583 68)⟩,⟨Z1347,(R Z4895 u78 78),Z1347,Z1347⟩,⟨Z2645,(R Z5529 u102 102),Z2645,Z2645⟩,⟨Z3495,(R Z6538 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4478 u102 102) u107 107),Z7597,(R u1 Z814 1)⟩,⟨(R u96 Z1638 96),(R Z5162 u107 107),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u117 Z2751 117),(R (R Z5707 u102 102) u127 127),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3719,Z6787,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3986 u78 78),(R (R Z7036 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),Z4702,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1948,(R Z5312 u127 127),Z1948,Z1948⟩,⟨(R u121 (R u106 Z2975 106) 121),Z5958,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4173,Z7243,(R u68 Z373 68)⟩,⟨(R u96 Z1213 96),(R (R Z4811 u78 78) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2293 u107 107) u112 112),(R Z5429 u91 91),(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨Z3323,Z6298,Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R (R Z4324 u91 91) u102 102),Z7472,(R u109 (R u79 Z641 79) 109)⟩,⟨(R Z1415 u32 32),Z5067,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2672,(R Z5566 u112 112),Z2672,Z2672⟩,⟨Z3545,(R (R Z6626 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z887,(R (R Z4520 u103 103) u107 107),(R (R (R Z7651 u30 30) u64 64) u128 128),Z887⟩,⟨(R u65 Z1689 65),(R Z5189 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2784 117),(R Z5740 u103 103),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3776,(R (R Z6838 u64 64) u128 128),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,Z6850,(R u1 Z5 1)⟩,⟨Z899,(R Z4533 u103 103),(R (R Z7666 u64 64) u128 128),Z899⟩,⟨Z1724,Z5194,Z1724,Z1724⟩,⟨(R u53 Z2807 53),(R (R Z5746 u103 103) u127 127),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z168 68),(R Z3993 u78 78),Z7059,(R u68 Z168 68)⟩,⟨Z1077,Z4713,Z1077,Z1077⟩,⟨Z1990,(R (R Z5320 u91 91) u112 112),Z1990,Z1990⟩,⟨(R u121 (R u106 Z2980 106) 121),Z5978,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z387,Z4182,Z7259,Z387⟩,⟨(R u96 Z1222 96),(R (R Z4819 u78 78) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2348,(R (R Z5448 u91 91) u102 102),Z2348,Z2348⟩,⟨Z3341,Z6318,Z3341,Z3341⟩⟩,⟨⟨Z656,(R (R Z4342 u91 91) u112 112),(R (R Z7482 u64 64) u128 128),Z656⟩,⟨(R u96 Z1431 96),(R Z5076 u102 102),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2681,(R (R Z5571 u112 112) u127 127),Z2681,Z2681⟩,⟨Z3564,(R (R Z6650 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3827,(R (R Z6900 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z944,(R Z4598 u107 107),(R (R Z7729 u64 64) u128 128),Z944⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5223 u102 102),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R Z2880 u64 64),(R Z5807 u107 107),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4024 u78 78) u112 112),Z7099,(R u65 Z208 65)⟩,⟨Z1116,(R (R Z4756 u78 78) u102 102),Z1116,Z1116⟩,⟨Z2055,(R Z5360 u102 102),Z2055,Z2055⟩,⟨Z3052,Z6074,Z3052,Z3052⟩⟩,⟨⟨(R Z464 u42 42),(R Z4218 u107 107),Z7334,(R Z464 u42 42)⟩,⟨Z1288,(R (R (R Z4850 u78 78) u103 103) u107 107),Z1288,Z1288⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5478 u91 91) u107 107),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,(R (R Z6398 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z4368 u91 91) u127 127),Z7517,(R u111 (R u79 Z738 79) 111)⟩,⟨(R Z1497 u125 125),(R Z5103 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2707,(R (R Z5658 u102 102) u103 103),Z2707,Z2707⟩,⟨Z3594,Z6720,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3866,Z6946,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z4660 u112 112),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R Z5262 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2911 u128 128),(R Z5845 u112 112),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4043 u78 78),Z7150,(R (R Z279 u78 78) u102 102)⟩,⟨Z1137,(R (R Z4777 u78 78) u112 112),Z1137,Z1137⟩,⟨(R u106 Z2182 106),(R Z5398 u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3101 u128 128),Z6146,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4253 u91 91),(R (R Z7394 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1329,(R (R Z4884 u78 78) u112 112),Z1329,Z1329⟩,⟨Z2602,(R (R Z5502 u91 91) u127 127),Z2602,Z2602⟩,⟨Z3455,(R (R Z6489 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z771,Z4405,Z7569,Z771⟩,⟨Z1568,(R (R Z5137 u102 102) u127 127),Z1568,Z1568⟩,⟨(R u53 Z2735 53),(R Z5694 u102 102),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3671,(R (R Z6763 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3907,(R (R (R Z7000 u30 30) u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u53 Z1027 53),Z4683,(R (R Z7836 u64 64) u128 128),(R u53 Z1027 53)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5297 u112 112) u127 127),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u121 Z2943 121),(R Z5862 u127 127),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4142 u102 102),(R (R Z7201 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1181,(R Z4797 u78 78),Z1181,Z1181⟩,⟨Z2242,Z5415,Z2242,Z2242⟩,⟨(R (R Z3207 u125 125) u128 128),Z6250,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4298,(R Z7447 u30 30),(R u68 Z592 68)⟩,⟨Z1364,(R (R Z4900 u78 78) u127 127),Z1364,Z1364⟩,⟨Z2659,(R Z5537 u103 103),Z2659,Z2659⟩,⟨Z3505,(R Z6553 u30 30),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z845 65),(R Z4493 u102 102),(R (R Z7622 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u96 Z1649 96),(R Z5175 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2756 53),(R (R Z5722 u103 103) u107 107),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3729,Z6797,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3792,(R (R Z6862 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z908,(R Z4540 u103 103),(R (R Z7681 u64 64) u128 128),Z908⟩,⟨(R u106 Z1752 106),(R Z5201 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2817 53),(R Z5750 u103 103),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4001 u78 78) u102 102),Z7071,(R u68 Z172 68)⟩,⟨Z1092,(R Z4720 u127 127),Z1092,Z1092⟩,⟨(R Z2003 u47 47),(R Z5329 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3000 57),Z6006,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4190,(R (R Z7286 u64 64) u128 128),(R u1 Z402 1)⟩,⟨(R u96 Z1228 96),(R Z4823 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2368,(R (R (R Z5453 u91 91) u102 102) u127 127),Z2368,Z2368⟩,⟨Z3355,Z6334,Z3355,Z3355⟩⟩,⟨⟨Z663,(R Z4347 u91 91),(R Z7491 u30 30),Z663⟩,⟨(R u96 Z1438 96),Z5082,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2690,Z5578,Z2690,Z2690⟩,⟨Z3574,(R (R Z6669 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R (R Z6916 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z964 u91 91),(R Z4613 u107 107),(R Z7737 u30 30),(R Z964 u91 91)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5229,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2891,(R Z5812 u107 107),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z219 65),(R Z4028 u78 78),(R (R Z7117 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1121,(R Z4762 u78 78),Z1121,Z1121⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R Z5366 u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R Z3074 u64 64),(R (R Z6097 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4229,(R (R Z7352 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R Z1310 u30 30),(R (R Z4855 u78 78) u103 103),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5489 u91 91) u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,Z6414,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),(R Z4378 u103 103),(R Z7522 u30 30),(R u79 Z742 79)⟩,⟨(R u96 Z1528 96),Z5111,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2714,(R (R (R Z5662 u102 102) u103 103) u127 127),Z2714,Z2714⟩,⟨Z3613,(R (R Z6730 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3875,Z6964,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z4666 u112 112),Z7783,(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R Z5266 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2918 57),(R (R Z5849 u112 112) u127 127),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4047 u78 78) u127 127),Z7161,(R Z303 u15 15)⟩,⟨Z1155,(R Z4781 u78 78),Z1155,Z1155⟩,⟨(R u106 (R Z2186 u105 105) 106),(R (R Z5402 u112 112) u127 127),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6166 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4266 u102 102),Z7400,(R u4 Z563 4)⟩,⟨Z1336,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1336,Z1336⟩,⟨Z2610,(R (R Z5508 u91 91) u127 127),Z2610,Z2610⟩,⟨Z3471,Z6506,Z3471,Z3471⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4413,(R Z7578 u30 30),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5143 u103 103),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u117 Z2740 117),(R Z5700 u102 102),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3680,Z6773,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3977 u78 78),Z7014,(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R Z4692 u127 127),(R (R Z7851 u64 64) u128 128),(R u53 Z1043 53)⟩,⟨Z1935,Z5303,Z1935,Z1935⟩,⟨(R u57 Z2948 57),(R Z5867 u127 127),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4162 u112 112),Z7221,(R u4 Z353 4)⟩,⟨Z1186,(R (R (R Z4802 u78 78) u91 91) u103 103),Z1186,Z1186⟩,⟨Z2259,(R (R Z5420 u91 91) u103 103),Z2259,Z2259⟩,⟨(R Z3233 u64 64),Z6269,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z620 u15 15),Z4306,Z7457,(R Z620 u15 15)⟩,⟨Z1396,Z5057,Z1396,Z1396⟩,⟨Z2663,(R (R Z5541 u103 103) u127 127),Z2663,Z2663⟩,⟨Z3531,(R (R (R Z6566 u30 30) u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z869,(R Z4505 u102 102),Z7635,Z869⟩,⟨(R (R u96 Z1656 96) u128 128),Z5181,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u53 Z2760 53),(R (R Z5733 u103 103) u112 112),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3758,(R Z6808 u30 30),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,(R (R Z6877 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z915,(R Z4546 u103 103),(R Z7691 u30 30),Z915⟩,⟨Z1773,(R (R Z5211 u91 91) u103 103),Z1773,Z1773⟩,⟨(R u53 Z2821 53),(R (R Z5798 u107 107) u112 112),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4007 u78 78) u103 103),(R (R Z7081 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R Z1101 u30 30),(R Z4726 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2035,Z5338,Z2035,Z2035⟩,⟨(R u57 Z3010 57),(R (R Z6026 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4196 u91 91),Z7298,(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z4840 u78 78) u102 102) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2469,(R (R Z5460 u91 91) u103 103),Z2469,Z2469⟩,⟨Z3373,Z6354,Z3373,Z3373⟩⟩,⟨⟨(R Z677 u30 30),(R Z4358 u91 91),Z7501,(R Z677 u30 30)⟩,⟨(R Z1469 u30 30),(R Z5088 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2694,Z5582,Z2694,Z2694⟩,⟨Z3581,(R (R Z6686 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,Z6927,(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R (R Z4617 u107 107) u127 127),(R Z7750 u30 30),(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),Z5233,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2898,(R (R Z5816 u107 107) u127 127),Z2898,Z2898⟩⟩,⟨⟨Z237,(R Z4034 u78 78),(R Z7131 u30 30),Z237⟩,⟨Z1125,(R Z4766 u78 78),Z1125,Z1125⟩,⟨(R u57 Z2099 57),(R Z5371 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3087,Z6106,Z3087,Z3087⟩⟩,⟨⟨(R Z515 u15 15),Z4236,(R Z7358 u30 30),(R Z515 u15 15)⟩,⟨Z1315,(R (R (R Z4869 u78 78) u107 107) u112 112),Z1315,Z1315⟩,⟨Z2574,(R (R (R Z5493 u91 91) u112 112) u127 127),Z2574,Z2574⟩,⟨Z3425,Z6442,Z3425,Z3425⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4394 u112 112),(R (R Z7538 u64 64) u128 128),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u96 Z1537 96),(R (R Z5127 u102 102) u103 103),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2718,(R (R Z5678 u102 102) u107 107),Z2718,Z2718⟩,⟨Z3635,Z6739,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,Z6976,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4671 u112 112) u127 127),(R (R Z7796 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R Z5282 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2927 57),Z5854,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z321 79),Z4126,Z7174,(R u79 Z321 79)⟩,⟨Z1161,(R (R Z4787 u78 78) u102 102),Z1161,Z1161⟩,⟨Z2197,(R Z5407 u127 127),Z2197,Z2197⟩,⟨(R Z3179 u64 64),(R Z6194 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4272 u103 103),Z7418,(R u68 Z577 68)⟩,⟨Z1340,(R Z4892 u78 78),Z1340,Z1340⟩,⟨Z2634,(R Z5526 u102 102),Z2634,Z2634⟩,⟨Z3488,Z6526,Z3488,Z3488⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4420 u127 127),(R (R Z7587 u64 64) u128 128),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1634 96),(R (R Z5147 u103 103) u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u117 Z2745 117),(R (R Z5704 u102 102) u127 127),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3686,Z6781,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3982 u78 78),(R (R Z7026 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),Z4698,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1945,(R Z5309 u127 127),Z1945,Z1945⟩,⟨(R u57 Z2955 57),(R Z5871 u127 127),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4169,(R (R Z7237 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R Z1208 u32 32),(R (R Z4808 u78 78) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2268 u42 42),(R Z5426 u91 91),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3317,Z6286,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R Z4314 u91 91),Z7463,(R u109 (R u79 Z638 79) 109)⟩,⟨Z1404,(R Z5062 u103 103),Z1404,Z1404⟩,⟨Z2668,(R Z5556 u107 107),Z2668,Z2668⟩,⟨Z3539,Z6594,Z3539,Z3539⟩⟩,⟨⟨Z879,(R (R Z4510 u102 102) u127 127),(R Z7643 u30 30),Z879⟩,⟨(R u1 Z1663 1),(R Z5186 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2780 117),(R (R (R Z5737 u103 103) u112 112) u127 127),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3762,Z6824,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,Z6888,(R u65 Z20 65)⟩,⟨Z938,(R (R Z4550 u103 103) u127 127),(R (R Z7711 u64 64) u128 128),Z938⟩,⟨Z1782,(R Z5218 u91 91),Z1782,Z1782⟩,⟨(R u117 Z2845 117),(R Z5803 u107 107),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4016 u78 78) u107 107),Z7087,(R u1 Z188 1)⟩,⟨Z1108,(R Z4732 u127 127),Z1108,Z1108⟩,⟨Z2045,(R (R Z5356 u102 102) u112 112),Z2045,Z2045⟩,⟨(R u57 Z3014 57),Z6042,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z446,(R Z4205 u102 102),(R (R Z7319 u64 64) u128 128),Z446⟩,⟨(R u121 Z1271 121),(R (R Z4845 u78 78) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R (R Z5474 u91 91) u107 107) u112 112),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3384,Z6370,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z734 79),(R Z4364 u91 91),(R Z7512 u30 30),(R u79 Z734 79)⟩,⟨Z1473,(R (R Z5095 u91 91) u112 112),Z1473,Z1473⟩,⟨Z2700,(R Z5586 u127 127),Z2700,Z2700⟩,⟨Z3586,Z6714,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3859,Z6935,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z4652 u112 112),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),(R Z5256 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2907 u128 128),(R Z5841 u112 112),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z249,(R Z4039 u78 78),Z7140,Z249⟩,⟨Z1129,(R Z4770 u78 78),Z1129,Z1129⟩,⟨(R u106 Z2176 106),(R Z5387 u107 107),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3094,Z6126,Z3094,Z3094⟩⟩,⟨⟨Z546,Z4248,(R (R Z7369 u64 64) u128 128),Z546⟩,⟨Z1320,(R (R Z4873 u78 78) u107 107),Z1320,Z1320⟩,⟨Z2583,(R Z5497 u91 91),Z2583,Z2583⟩,⟨Z3441,Z6458,Z3441,Z3441⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4400,(R (R Z7563 u64 64) u128 128),(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1551 u78 78),(R Z5133 u102 102),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u53 Z2726 53),(R (R Z5689 u102 102) u112 112),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3649,(R (R Z6747 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3883,Z6985,(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),Z4676,(R (R Z7817 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),(R Z5293 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2932 121),Z5858,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4133,Z7189,(R u4 Z339 4)⟩,⟨Z1177,(R Z4793 u78 78),Z1177,Z1177⟩,⟨(R Z2210 u47 47),(R Z5411 u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3183 u30 30),Z6218,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u68 Z586 68),Z4291,Z7429,(R u68 Z586 68)⟩,⟨Z1349,(R Z4896 u78 78),Z1349,Z1349⟩,⟨Z2646,(R Z5530 u102 102),Z2646,Z2646⟩,⟨Z3496,(R Z6542 u30 30),Z3496,Z3496⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4486 u102 102) u112 112),Z7598,(R u1 Z817 1)⟩,⟨(R u96 Z1640 96),(R Z5163 u107 107),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R (R Z5718 u103 103) u107 107) u112 112),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3722,(R (R Z6792 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3988 u78 78),Z7038,(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),Z4704,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,(R Z5313 u91 91),Z1949,Z1949⟩,⟨(R u121 Z2976 121),Z5962,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4174,(R (R Z7247 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u96 Z1216 96),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u111 (R u109 Z2323 109) 111),(R (R Z5430 u91 91) u127 127),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3331,Z6302,Z3331,Z3331⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4326 u91 91) u103 103),Z7474,(R u109 Z644 109)⟩,⟨(R Z1417 u32 32),Z5069,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2673,(R Z5567 u112 112),Z2673,Z2673⟩,⟨Z3546,Z6630,Z3546,Z3546⟩⟩,⟨⟨Z888,(R (R Z4526 u103 103) u112 112),Z7656,Z888⟩,⟨(R u65 Z1698 65),Z5190,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2786 117),(R Z5741 u103 103),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3778,(R Z6839 u30 30),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3786,Z6851,(R u1 Z8 1)⟩,⟨Z901,(R Z4534 u103 103),Z7671,Z901⟩,⟨(R Z1734 u42 42),(R Z5196 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2808 53),(R Z5747 u103 103),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z3994 u78 78),Z7062,(R u68 Z169 68)⟩,⟨Z1079,Z4714,Z1079,Z1079⟩,⟨(R Z1998 u47 47),(R Z5325 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2981 121),Z5986,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4184,(R (R Z7264 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),(R Z4820 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2362,(R (R Z5449 u91 91) u102 102),Z2362,Z2362⟩,⟨Z3351,Z6322,Z3351,Z3351⟩⟩,⟨⟨Z657,(R (R Z4344 u91 91) u112 112),(R (R Z7485 u64 64) u128 128),Z657⟩,⟨(R u96 Z1432 96),(R Z5077 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2683,Z5572,Z2683,Z2683⟩,⟨Z3566,Z6654,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,Z6903,(R u65 Z25 65)⟩,⟨Z947,(R Z4601 u107 107),(R (R Z7732 u64 64) u128 128),Z947⟩,⟨(R Z1814 u103 103),(R Z5224 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2881 u64 64),(R Z5809 u107 107),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4025 u78 78),(R (R Z7106 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1118,(R (R Z4757 u78 78) u103 103),Z1118,Z1118⟩,⟨Z2056,(R Z5361 u102 102),Z2056,Z2056⟩,⟨Z3066,Z6078,Z3066,Z3066⟩⟩,⟨⟨(R Z466 u42 42),(R Z4220 u107 107),Z7338,(R Z466 u42 42)⟩,⟨Z1291,(R (R (R Z4852 u78 78) u103 103) u112 112),Z1291,Z1291⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5479 u91 91) u107 107),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3413,Z6402,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z739 79),(R Z4373 u102 102),Z7518,(R u79 Z739 79)⟩,⟨(R Z1498 u125 125),(R Z5106 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2709,(R (R Z5659 u102 102) u103 103),Z2709,Z2709⟩,⟨Z3595,Z6722,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R (R Z6958 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z4662 u112 112),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),(R Z5263 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2914 57),(R (R Z5846 u112 112) u127 127),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4044 u78 78),(R (R Z7151 u64 64) u128 128),(R (R Z280 u78 78) u102 102)⟩,⟨Z1143,(R Z4778 u78 78),Z1143,Z1143⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z5399 u112 112),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z3102,Z6150,Z3102,Z3102⟩⟩,⟨⟨(R u4 Z557 4),(R Z4254 u91 91),(R (R Z7397 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1331,(R (R Z4885 u78 78) u112 112),Z1331,Z1331⟩,⟨Z2607,(R Z5504 u91 91),Z2607,Z2607⟩,⟨Z3456,(R (R Z6490 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z773,Z4406,Z7574,Z773⟩,⟨Z1571,(R (R Z5139 u103 103) u107 107),Z1571,Z1571⟩,⟨(R u53 Z2736 53),(R Z5696 u102 102),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3672,Z6768,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3914 u91 91),Z7005,(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),Z4685,(R (R Z7839 u64 64) u128 128),(R u53 Z1032 53)⟩,⟨Z1929,Z5299,Z1929,Z1929⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z5864,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4145 u103 103),Z7202,(R u4 Z347 4)⟩,⟨Z1182,(R (R Z4798 u78 78) u127 127),Z1182,Z1182⟩,⟨Z2247,(R Z5416 u127 127),Z2247,Z2247⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z6254 u30 30),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4302,(R Z7448 u30 30),Z599⟩,⟨Z1365,(R Z4901 u78 78),Z1365,Z1365⟩,⟨Z2660,(R Z5538 u103 103),Z2660,Z2660⟩,⟨Z3527,(R Z6554 u30 30),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),(R Z4494 u102 102),(R (R Z7626 u64 64) u128 128),(R u65 Z849 65)⟩,⟨(R u96 Z1653 96),(R Z5176 u112 112),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u53 Z2757 53),(R (R Z5723 u103 103) u107 107),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3730,Z6798,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,Z6870,(R u1 Z12 1)⟩,⟨Z911,(R Z4542 u103 103),(R (R Z7684 u64 64) u128 128),Z911⟩,⟨(R Z1761 u102 102),Z5206,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2818 53),(R (R Z5751 u103 103) u127 127),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4002 u78 78) u102 102),(R Z7072 u30 30),(R u68 Z173 68)⟩,⟨(R Z1097 u30 30),Z4722,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,(R Z5331 u107 107),Z2030,Z2030⟩,⟨(R u57 Z3001 57),Z6010,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4193 u91 91),(R (R Z7289 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1231,(R Z4824 u78 78),Z1231,Z1231⟩,⟨(R u109 (R u106 Z2380 106) 109),(R (R (R Z5455 u91 91) u103 103) u107 107),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3357,Z6342,Z3357,Z3357⟩⟩,⟨⟨Z665,(R Z4352 u91 91),Z7492,Z665⟩,⟨(R u96 Z1439 96),Z5084,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2691,Z5579,Z2691,Z2691⟩,⟨Z3575,(R (R Z6670 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3832,Z6919,(R u65 Z29 65)⟩,⟨Z966,(R Z4614 u107 107),(R Z7739 u30 30),Z966⟩,⟨Z1818,Z5230,Z1818,Z1818⟩,⟨Z2892,(R (R Z5813 u107 107) u127 127),Z2892,Z2892⟩⟩,⟨⟨Z225,(R Z4029 u78 78),Z7119,Z225⟩,⟨Z1122,(R Z4763 u78 78),Z1122,Z1122⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5368 u103 103),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R Z3075 u64 64),(R (R Z6098 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z493,Z4230,(R Z7353 u30 30),Z493⟩,⟨(R Z1311 u30 30),(R (R Z4856 u78 78) u103 103),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5490 u91 91) u112 112),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3420,Z6422,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),(R Z4380 u103 103),(R Z7525 u30 30),(R u79 Z743 79)⟩,⟨(R u96 Z1530 96),Z5112,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2715,(R (R (R Z5673 u102 102) u107 107) u112 112),Z2715,Z2715⟩,⟨Z3620,Z6733,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3876,Z6967,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4668 u112 112),(R (R Z7786 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R (R Z5267 u103 103) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2920 57),(R Z5850 u112 112),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4048 u78 78) u127 127),(R (R Z7162 u64 64) u128 128),(R Z307 u15 15)⟩,⟨Z1156,(R Z4782 u78 78),Z1156,Z1156⟩,⟨(R u106 (R Z2187 u105 105) 106),Z5403,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6174,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4269 u103 103),(R (R Z7410 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1337,(R Z4889 u78 78),Z1337,Z1337⟩,⟨Z2611,(R (R Z5521 u102 102) u103 103),Z2611,Z2611⟩,⟨Z3472,Z6510,Z3472,Z3472⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4414,Z7579,(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5144 u103 103),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u117 Z2741 117),(R (R Z5701 u102 102) u127 127),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3682,Z6774,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3978 u78 78),(R (R Z7015 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),Z4693,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,Z5305,Z1937,Z1937⟩,⟨(R u57 Z2950 57),(R Z5868 u127 127),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4164 u112 112),Z7223,(R u68 Z361 68)⟩,⟨Z1198,(R (R (R Z4804 u78 78) u91 91) u107 107),Z1198,Z1198⟩,⟨Z2261,(R (R Z5422 u91 91) u107 107),Z2261,Z2261⟩,⟨(R (R Z3234 u47 47) u64 64),Z6270,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4309 u127 127),(R (R Z7460 u64 64) u128 128),(R (R Z621 u15 15) u45 45)⟩,⟨Z1397,(R Z5058 u91 91),Z1397,Z1397⟩,⟨Z2665,(R (R Z5552 u107 107) u112 112),Z2665,Z2665⟩,⟨Z3533,(R (R (R Z6567 u30 30) u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z871,(R Z4506 u102 102),Z7639,Z871⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5182 u127 127),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u53 Z2761 53),(R (R Z5734 u103 103) u112 112),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3759,Z6809,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R (R Z6880 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z916,(R Z4547 u103 103),(R (R (R Z7696 u30 30) u64 64) u128 128),Z916⟩,⟨Z1776,(R (R Z5213 u91 91) u107 107),Z1776,Z1776⟩,⟨(R u53 Z2822 53),(R (R Z5800 u107 107) u112 112),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4008 u78 78) u103 103),Z7082,(R u1 Z180 1)⟩,⟨(R Z1102 u30 30),(R Z4727 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2038,(R Z5339 u127 127),Z2038,Z2038⟩,⟨(R u57 Z3011 57),Z6030,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4197,Z7301,(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2472,(R (R Z5461 u91 91) u103 103),Z2472,Z2472⟩,⟨Z3375,Z6358,Z3375,Z3375⟩⟩,⟨⟨(R Z678 u30 30),(R Z4360 u91 91),Z7508,(R Z678 u30 30)⟩,⟨(R Z1470 u30 30),(R (R Z5090 u91 91) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2696,(R Z5583 u127 127),Z2696,Z2696⟩,⟨Z3582,Z6694,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R (R Z6931 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z970,(R (R Z4619 u107 107) u127 127),(R (R (R Z7753 u30 30) u64 64) u128 128),Z970⟩,⟨(R u4 Z1828 4),(R Z5234 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2901,(R Z5838 u112 112),Z2901,Z2901⟩⟩,⟨⟨Z243,(R Z4036 u78 78),(R Z7133 u30 30),Z243⟩,⟨Z1126,(R (R Z4767 u78 78) u127 127),Z1126,Z1126⟩,⟨(R u106 Z2173 106),(R (R Z5372 u103 103) u127 127),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3088,Z6110,Z3088,Z3088⟩⟩,⟨⟨Z517,Z4238,(R (R (R Z7361 u30 30) u64 64) u128 128),Z517⟩,⟨Z1316,(R (R Z4870 u78 78) u107 107),Z1316,Z1316⟩,⟨Z2576,(R Z5494 u91 91),Z2576,Z2576⟩,⟨Z3427,(R (R Z6446 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4396 u112 112),(R (R Z7545 u64 64) u128 128),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u96 Z1539 96),(R (R Z5129 u102 102) u107 107),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u53 Z2721 53),(R (R (R Z5679 u102 102) u107 107) u127 127),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3641,Z6740,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,Z6977,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4672 u112 112) u127 127),(R (R Z7802 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R Z5283 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2928 57),Z5855,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4129 u91 91),Z7175,(R Z330 u103 103)⟩,⟨Z1162,(R (R Z4788 u78 78) u103 103),Z1162,Z1162⟩,⟨Z2198,Z5408,Z2198,Z2198⟩,⟨(R (R Z3180 u30 30) u64 64),Z6206,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4285 u112 112),(R (R Z7422 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1342,(R (R Z4893 u78 78) u127 127),Z1342,Z1342⟩,⟨Z2635,(R Z5527 u102 102),Z2635,Z2635⟩,⟨Z3489,(R (R Z6530 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4470 u102 102) u103 103),(R Z7588 u30 30),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1635 96),(R (R Z5158 u107 107) u112 112),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u117 Z2747 117),(R Z5705 u102 102),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3691,(R Z6783 u30 30),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3984 u78 78),(R (R Z7030 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),Z4699,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1946,Z5310,Z1946,Z1946⟩,⟨(R u121 Z2973 121),(R Z5872 u127 127),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4170,(R Z7238 u30 30),(R u68 Z371 68)⟩,⟨(R u96 Z1210 96),(R (R Z4809 u78 78) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 Z2282 106),(R Z5427 u91 91),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3319,(R (R Z6290 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z639 79),(R Z4316 u91 91),Z7466,(R u79 Z639 79)⟩,⟨Z1409,(R Z5064 u107 107),Z1409,Z1409⟩,⟨Z2669,(R Z5557 u107 107),Z2669,Z2669⟩,⟨Z3540,(R (R Z6597 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z882,(R (R Z4511 u102 102) u127 127),(R Z7648 u30 30),Z882⟩,⟨(R u1 Z1668 1),Z5187,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2781 117),(R Z5738 u103 103),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3763,(R (R Z6828 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,Z6890,(R u65 Z21 65)⟩,⟨Z940,(R (R Z4551 u103 103) u127 127),Z7721,Z940⟩,⟨Z1787,(R Z5219 u91 91),Z1787,Z1787⟩,⟨(R (R Z2857 u103 103) u127 127),(R Z5804 u107 107),(R (R Z2857 u103 103) u127 127),(R (R Z2857 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4021 u78 78) u112 112),(R (R Z7094 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1113,(R Z4751 u78 78),Z1113,Z1113⟩,⟨Z2047,(R Z5357 u102 102),Z2047,Z2047⟩,⟨(R u57 Z3015 57),Z6054,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z452,(R Z4206 u102 102),Z7321,Z452⟩,⟨(R u121 Z1279 121),(R (R Z4846 u78 78) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z5475 u91 91) u107 107),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3385,Z6378,Z3385,Z3385⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4365 u91 91) u127 127),Z7513,(R u111 (R u79 Z735 79) 111)⟩,⟨Z1478,(R Z5096 u91 91),Z1478,Z1478⟩,⟨Z2701,(R (R (R Z5654 u102 102) u103 103) u107 107),Z2701,Z2701⟩,⟨Z3589,Z6716,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,Z6940,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z4653 u112 112),(R Z7759 u30 30),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),(R (R Z5257 u102 102) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2908,(R (R Z5842 u112 112) u127 127),Z2908,Z2908⟩⟩,⟨⟨Z250,(R Z4040 u78 78),Z7141,Z250⟩,⟨Z1132,(R (R Z4772 u78 78) u102 102),Z1132,Z1132⟩,⟨(R u106 Z2177 106),(R Z5388 u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3098,(R Z6130 u30 30),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z548 4),(R Z4250 u127 127),Z7384,(R u4 Z548 4)⟩,⟨Z1325,(R (R Z4874 u78 78) u107 107),Z1325,Z1325⟩,⟨Z2585,(R (R Z5498 u91 91) u127 127),Z2585,Z2585⟩,⟨Z3443,Z6466,Z3443,Z3443⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4401,(R (R Z7566 u64 64) u128 128),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1553,(R Z5134 u102 102),Z1553,Z1553⟩,⟨(R u53 Z2728 53),(R (R Z5690 u102 102) u112 112),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3651,Z6748,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3884,(R (R Z6991 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),Z4678,Z7819,(R u68 Z1016 68)⟩,⟨(R u53 Z1881 53),(R Z5294 u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u121 Z2934 121),(R Z5859 u127 127),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4134,Z7191,(R u4 Z340 4)⟩,⟨Z1178,(R Z4794 u78 78),Z1178,Z1178⟩,⟨(R Z2212 u47 47),Z5412,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3204,Z6226,Z3204,Z3204⟩⟩,⟨⟨(R u68 Z587 68),Z4293,(R (R Z7433 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1353,(R (R Z4897 u78 78) u127 127),Z1353,Z1353⟩,⟨Z2648,(R (R Z5531 u102 102) u127 127),Z2648,Z2648⟩,⟨Z3498,(R Z6545 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z833,(R (R Z4487 u102 102) u112 112),Z7599,Z833⟩,⟨(R u96 Z1643 96),(R (R Z5164 u107 107) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2753,(R (R Z5719 u103 103) u107 107),Z2753,Z2753⟩,⟨Z3725,Z6793,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3989 u78 78) u91 91),Z7042,(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z4705 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1950,(R (R Z5315 u91 91) u102 102),Z1950,Z1950⟩,⟨(R u121 Z2977 121),Z5966,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4176,(R Z7248 u30 30),(R u68 Z378 68)⟩,⟨(R u96 Z1217 96),(R (R Z4814 u78 78) u102 102),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u111 (R u109 Z2325 109) 111),(R (R (R Z5443 u91 91) u102 102) u103 103),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3335,Z6306,Z3335,Z3335⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4327 u91 91) u103 103),Z7475,(R u109 Z645 109)⟩,⟨Z1418,Z5071,Z1418,Z1418⟩,⟨Z2677,(R Z5568 u112 112),Z2677,Z2677⟩,⟨Z3548,Z6634,Z3548,Z3548⟩⟩,⟨⟨Z892,(R (R Z4528 u103 103) u112 112),(R (R Z7659 u64 64) u128 128),Z892⟩,⟨(R Z1706 u105 105),(R Z5191 u127 127),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u117 Z2788 117),(R (R Z5742 u103 103) u127 127),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3780,(R Z6842 u30 30),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,Z6852,(R u1 Z9 1)⟩,⟨Z903,(R Z4536 u103 103),(R (R Z7672 u64 64) u128 128),Z903⟩,⟨(R Z1736 u42 42),(R Z5197 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2809 53),(R Z5748 u103 103),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z3995 u78 78),Z7064,(R u68 Z170 68)⟩,⟨Z1082,Z4716,Z1082,Z1082⟩,⟨(R Z2001 u47 47),(R (R Z5326 u91 91) u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z5990 u30 30),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4186 u127 127),Z7279,(R u1 Z392 1)⟩,⟨Z1224,(R Z4821 u78 78),Z1224,Z1224⟩,⟨Z2363,(R (R Z5450 u91 91) u102 102),Z2363,Z2363⟩,⟨Z3352,Z6326,Z3352,Z3352⟩⟩,⟨⟨Z659,(R Z4345 u91 91),(R (R Z7488 u64 64) u128 128),Z659⟩,⟨(R u96 Z1433 96),(R Z5079 u107 107),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2684,(R Z5576 u127 127),Z2684,Z2684⟩,⟨Z3568,Z6658,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,Z6904,(R u65 Z26 65)⟩,⟨Z950,(R Z4604 u107 107),(R Z7733 u30 30),Z950⟩,⟨(R Z1815 u107 107),(R Z5226 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2883 u64 64),(R (R Z5810 u107 107) u127 127),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4026 u78 78),Z7109,(R u65 Z213 65)⟩,⟨Z1119,(R (R Z4759 u78 78) u107 107),Z1119,Z1119⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R Z5362 u102 102) u127 127),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨Z3072,Z6082,Z3072,Z3072⟩⟩,⟨⟨(R u106 Z476 106),(R Z4226 u112 112),(R (R Z7342 u64 64) u128 128),(R u106 Z476 106)⟩,⟨Z1302,(R (R Z4853 u78 78) u103 103),Z1302,Z1302⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z5480 u91 91) u107 107) u127 127),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3415,Z6406,Z3415,Z3415⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4374 u102 102),Z7520,(R u111 (R u79 Z740 79) 111)⟩,⟨(R Z1499 u125 125),(R Z5108 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2710,(R (R Z5660 u102 102) u103 103),Z2710,Z2710⟩,⟨Z3596,Z6725,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R Z6961 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R Z4664 u112 112),Z7772,(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R Z5264 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2916 57),(R Z5847 u112 112),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z281,(R (R Z4045 u78 78) u127 127),(R (R Z7157 u64 64) u128 128),Z281⟩,⟨Z1146,(R Z4779 u78 78),Z1146,Z1146⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5400 u112 112),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R Z3103 u128 128),Z6154,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4258,Z7398,(R u4 Z560 4)⟩,⟨Z1334,(R (R Z4886 u78 78) u112 112),Z1334,Z1334⟩,⟨Z2608,(R (R Z5505 u91 91) u127 127),Z2608,Z2608⟩,⟨Z3469,(R Z6494 u30 30),Z3469,Z3469⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4408,Z7576,(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5141 u103 103) u112 112),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u117 Z2737 117),(R (R Z5697 u102 102) u127 127),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3675,(R Z6769 u30 30),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3966,(R (R Z7008 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),Z4686,(R (R Z7842 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨Z1931,Z5301,Z1931,Z1931⟩,⟨Z2946,(R Z5865 u127 127),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z351 4),(R Z4146 u103 103),(R Z7217 u30 30),(R u4 Z351 4)⟩,⟨Z1183,(R (R Z4799 u78 78) u91 91),Z1183,Z1183⟩,⟨Z2248,(R Z5417 u127 127),Z2248,Z2248⟩,⟨(R Z3209 u125 125),Z6258,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z605,Z4303,(R Z7449 u30 30),Z605⟩,⟨Z1367,(R (R Z4902 u78 78) u127 127),Z1367,Z1367⟩,⟨Z2661,(R Z5539 u103 103),Z2661,Z2661⟩,⟨Z3528,(R Z6555 u30 30),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z851 65),(R Z4498 u102 102),(R (R Z7632 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5177 u112 112) u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u53 Z2758 53),(R (R (R Z5724 u103 103) u107 107) u127 127),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3732,(R (R Z6805 u64 64) u128 128),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3797,Z6872,(R u1 Z13 1)⟩,⟨Z913,(R Z4544 u103 103),(R (R Z7687 u64 64) u128 128),Z913⟩,⟨Z1765,(R Z5207 u127 127),Z1765,Z1765⟩,⟨(R u53 Z2819 53),(R (R Z5752 u103 103) u127 127),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4004 u78 78) u102 102),Z7073,(R u68 Z174 68)⟩,⟨(R Z1098 u30 30),Z4724,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2032,(R Z5333 u112 112),Z2032,Z2032⟩,⟨(R u57 Z3002 57),Z6014,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4194 u91 91),(R (R Z7292 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z4825 u78 78) u127 127),Z1235,Z1235⟩,⟨Z2465,(R (R (R Z5457 u91 91) u103 103) u112 112),Z2465,Z2465⟩,⟨Z3359,(R (R Z6346 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z667,(R Z4354 u91 91),Z7494,Z667⟩,⟨(R Z1444 u91 91),Z5086,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2692,(R Z5580 u127 127),Z2692,Z2692⟩,⟨Z3577,Z6674,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z6921,(R u65 Z30 65)⟩,⟨(R Z967 u91 91),(R Z4615 u107 107),(R (R (R Z7740 u30 30) u64 64) u128 128),(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),Z5231,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2895,(R Z5814 u107 107),Z2895,Z2895⟩⟩,⟨⟨Z228,(R Z4032 u78 78),(R (R Z7127 u64 64) u128 128),Z228⟩,⟨Z1123,(R Z4764 u78 78),Z1123,Z1123⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5369 u103 103),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R Z3077 u64 64),(R (R Z6099 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z503,Z4233,(R Z7356 u30 30),Z503⟩,⟨(R Z1313 u30 30),(R (R Z4857 u78 78) u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5491 u91 91) u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,Z6426,Z3422,Z3422⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4388 u107 107),(R Z7527 u30 30),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1531,Z5113,Z1531,Z1531⟩,⟨Z2716,(R (R Z5676 u102 102) u107 107),Z2716,Z2716⟩,⟨Z3632,Z6734,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3877,(R (R Z6970 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4669 u112 112) u127 127),(R (R Z7790 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R (R Z5278 u107 107) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2921 57),(R (R Z5851 u112 112) u127 127),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z310,Z4122,(R (R Z7169 u64 64) u128 128),Z310⟩,⟨Z1158,(R (R Z4783 u78 78) u127 127),Z1158,Z1158⟩,⟨Z2191,Z5404,Z2191,Z2191⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6182,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4270 u103 103),Z7412,(R u4 Z566 4)⟩,⟨Z1338,(R Z4890 u78 78),Z1338,Z1338⟩,⟨Z2613,(R (R Z5523 u102 102) u107 107),Z2613,Z2613⟩,⟨Z3475,Z6514,Z3475,Z3475⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4416,Z7582,(R (R Z783 u15 15) u32 32)⟩,⟨(R u79 Z1593 79),(R Z5145 u103 103),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u117 Z2742 117),(R Z5702 u102 102),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3683,Z6775,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3979 u78 78),Z7020,(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),Z4694,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1939,(R Z5306 u127 127),Z1939,Z1939⟩,⟨(R u57 Z2951 57),Z5869,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4165,(R (R Z7226 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2264 u42 42),(R (R Z5424 u91 91) u112 112),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6274,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R Z4310 u127 127),Z7461,(R (R Z625 u15 15) u45 45)⟩,⟨Z1398,Z5059,Z1398,Z1398⟩,⟨Z2666,(R Z5554 u107 107),Z2666,Z2666⟩,⟨Z3534,Z6574,Z3534,Z3534⟩⟩,⟨⟨Z873,(R Z4507 u102 102),Z7641,Z873⟩,⟨(R (R u96 Z1658 96) u128 128),Z5183,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u53 Z2762 53),(R (R Z5735 u103 103) u112 112),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3760,(R (R Z6817 u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R (R Z6883 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z917,(R Z4548 u103 103),Z7699,Z917⟩,⟨Z1777,(R (R Z5215 u91 91) u112 112),Z1777,Z1777⟩,⟨(R u117 Z2833 117),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4013 u78 78) u107 107),Z7083,(R u1 Z182 1)⟩,⟨Z1103,(R Z4729 u127 127),Z1103,Z1103⟩,⟨Z2041,(R (R Z5352 u102 102) u103 103),Z2041,Z2041⟩,⟨(R u57 Z3012 57),Z6034,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z436 u105 105),Z4198,(R (R Z7306 u64 64) u128 128),(R Z436 u105 105)⟩,⟨(R u121 Z1268 121),(R (R Z4843 u78 78) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z5462 u91 91) u103 103),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3380,(R Z6362 u30 30),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z732 79),(R Z4361 u91 91),Z7510,(R u79 Z732 79)⟩,⟨(R Z1471 u30 30),(R (R Z5091 u91 91) u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2697,Z5584,Z2697,Z2697⟩,⟨Z3583,(R (R Z6698 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,Z6933,(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z4620 u107 107) u127 127),(R Z7754 u30 30),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R (R Z5247 u102 102) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2904,(R Z5839 u112 112),Z2904,Z2904⟩⟩,⟨⟨Z244,(R Z4037 u78 78),(R Z7135 u30 30),Z244⟩,⟨Z1127,(R Z4768 u78 78),Z1127,Z1127⟩,⟨(R u106 Z2174 106),(R (R Z5383 u107 107) u112 112),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3092,Z6114,Z3092,Z3092⟩⟩,⟨⟨(R Z518 u15 15),Z4245,Z7364,(R Z518 u15 15)⟩,⟨Z1317,(R (R Z4871 u78 78) u107 107),Z1317,Z1317⟩,⟨Z2581,(R Z5495 u91 91),Z2581,Z2581⟩,⟨Z3428,Z6450,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z748 79),Z4397,Z7555,(R u79 Z748 79)⟩,⟨(R u96 Z1541 96),(R (R Z5131 u102 102) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u53 Z2724 53),(R (R Z5687 u102 102) u112 112),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,Z6742,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,Z6978,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),Z4673,(R (R Z7807 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z1865,(R (R Z5284 u107 107) u127 127),Z1865,Z1865⟩,⟨(R u57 Z2929 57),(R Z5856 u127 127),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,(R Z4130 u91 91),Z7179,Z334⟩,⟨Z1172,(R (R Z4790 u78 78) u107 107),Z1172,Z1172⟩,⟨Z2204,Z5409,Z2204,Z2204⟩,⟨(R (R Z3181 u30 30) u64 64),Z6210,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4289,Z7423,(R u68 Z581 68)⟩,⟨Z1346,(R Z4894 u78 78),Z1346,Z1346⟩,⟨Z2639,(R Z5528 u102 102),Z2639,Z2639⟩,⟨Z3491,(R Z6534 u30 30),Z3491,Z3491⟩⟩,⟨⟨Z811,(R (R Z4472 u102 102) u103 103),(R (R (R Z7596 u30 30) u64 64) u128 128),Z811⟩,⟨(R u96 Z1637 96),(R Z5161 u107 107),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 Z2748 117),(R (R Z5706 u102 102) u127 127),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3696,Z6784,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3985 u78 78),(R (R Z7033 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),Z4701,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1947,(R Z5311 u127 127),Z1947,Z1947⟩,⟨(R u121 Z2974 121),Z5954,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4172,Z7242,(R u68 Z372 68)⟩,⟨Z1212,(R (R Z4810 u78 78) u91 91),Z1212,Z1212⟩,⟨(R u106 Z2284 106),(R Z5428 u91 91),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3321,Z6294,Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R (R Z4322 u91 91) u102 102),(R (R Z7467 u64 64) u128 128),(R u109 (R u79 Z640 79) 109)⟩,⟨Z1410,(R Z5066 u112 112),Z1410,Z1410⟩,⟨Z2671,(R (R Z5558 u107 107) u127 127),Z2671,Z2671⟩,⟨Z3543,(R (R Z6598 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨Z885,(R (R Z4512 u102 102) u127 127),(R Z7650 u30 30),Z885⟩,⟨(R u1 Z1672 1),Z5188,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2783 117),(R Z5739 u103 103),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3775,Z6831,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z6892,(R u65 Z22 65)⟩,⟨Z941,(R (R Z4552 u103 103) u127 127),(R (R Z7722 u64 64) u128 128),Z941⟩,⟨Z1788,(R Z5220 u91 91),Z1788,Z1788⟩,⟨Z2859,(R Z5805 u107 107),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4022 u78 78) u112 112),Z7096,(R u65 Z206 65)⟩,⟨Z1114,(R (R Z4753 u78 78) u91 91),Z1114,Z1114⟩,⟨Z2050,(R Z5358 u102 102),Z2050,Z2050⟩,⟨(R u121 Z3027 121),(R Z6062 u30 30),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z461,(R Z4208 u102 102),Z7323,Z461⟩,⟨(R u121 Z1280 121),(R (R Z4847 u78 78) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z5476 u91 91) u107 107),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3386,Z6382,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4366 u91 91) u127 127),Z7514,(R u79 Z736 79)⟩,⟨(R Z1495 u125 125),(R Z5100 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2703,(R (R (R Z5656 u102 102) u103 103) u112 112),Z2703,Z2703⟩,⟨Z3591,Z6718,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,Z6941,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z4656 u112 112),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),(R (R Z5259 u103 103) u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2909 u128 128),(R Z5843 u112 112),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4041 u78 78),(R (R Z7144 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1134,(R (R Z4773 u78 78) u103 103),Z1134,Z1134⟩,⟨(R u106 Z2178 106),(R (R Z5389 u107 107) u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3099 u128 128),Z6134,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4251 u127 127),(R (R Z7387 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1326,(R (R (R Z4875 u78 78) u107 107) u127 127),Z1326,Z1326⟩,⟨Z2599,(R Z5500 u91 91),Z2599,Z2599⟩,⟨Z3446,Z6470,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z752 79),Z4402,Z7567,(R u79 Z752 79)⟩,⟨Z1564,(R Z5135 u102 102),Z1564,Z1564⟩,⟨(R u53 Z2729 53),(R (R Z5691 u102 102) u112 112),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3665,Z6751,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3885,(R Z6995 u30 30),(R u4 Z147 4)⟩,⟨Z1018,Z4681,(R (R Z7822 u64 64) u128 128),Z1018⟩,⟨(R Z1893 u45 45),(R Z5295 u112 112),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2936 121),Z5860,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4136,Z7193,(R u4 Z341 4)⟩,⟨Z1179,(R Z4795 u78 78),Z1179,Z1179⟩,⟨(R Z2214 u47 47),Z5413,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z6230 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),Z4294,Z7439,(R u68 Z589 68)⟩,⟨Z1358,(R Z4898 u78 78),Z1358,Z1358⟩,⟨Z2649,(R (R Z5533 u103 103) u107 107),Z2649,Z2649⟩,⟨Z3501,(R Z6546 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4488 u102 102) u112 112),Z7601,(R u65 Z840 65)⟩,⟨(R u96 Z1644 96),(R Z5172 u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 Z2754 53),(R (R Z5720 u103 103) u107 107),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3726,Z6795,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3990 u78 78) u91 91),(R (R Z7052 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1070,(R Z4706 u127 127),Z1070,Z1070⟩,⟨Z1978,(R (R Z5316 u91 91) u103 103),Z1978,Z1978⟩,⟨(R u121 (R u106 Z2978 106) 121),Z5970,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4178,(R Z7253 u30 30),(R u68 Z379 68)⟩,⟨(R u96 Z1219 96),(R (R Z4815 u78 78) u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R (R Z5445 u91 91) u102 102) u107 107),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3337,(R Z6310 u30 30),Z3337,Z3337⟩⟩,⟨⟨Z653,(R (R Z4328 u91 91) u103 103),Z7477,Z653⟩,⟨(R Z1419 u32 32),(R Z5072 u127 127),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2678,(R Z5569 u112 112),Z2678,Z2678⟩,⟨Z3550,Z6638,Z3550,Z3550⟩⟩,⟨⟨Z895,(R Z4529 u103 103),Z7660,Z895⟩,⟨Z1712,(R Z5192 u127 127),Z1712,Z1712⟩,⟨(R Z2805 u102 102),(R Z5743 u103 103),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3782,(R Z6844 u30 30),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36866 ok36866)
