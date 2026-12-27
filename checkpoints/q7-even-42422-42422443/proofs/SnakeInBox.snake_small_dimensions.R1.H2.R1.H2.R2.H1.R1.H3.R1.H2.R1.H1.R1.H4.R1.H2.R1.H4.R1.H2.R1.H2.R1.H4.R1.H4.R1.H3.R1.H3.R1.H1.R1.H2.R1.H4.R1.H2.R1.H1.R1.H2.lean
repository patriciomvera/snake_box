import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s36712 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389500989) (lf 7969732107153134878732) (lf 155653)) (node (lf 1035923583015338118) (lf 1144039658134208519) (lf 6789194543922755797030) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 9371972905825460846638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338137) (lf 1026937271595335764) (lf 6510338137) (lf 6510338137))) (node (node (lf 1155085) (lf 3309863) (lf 8560009904213916385294) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1144016568389681182) (lf 7969930297422576746566) (lf 8707709976289488437388)) (node (lf 131406606508239) (lf 123151745384502) (lf 131406606508239) (lf 131406606508239)) (node (lf 1908841) (lf 1144040757646032998) (lf 1908841) (lf 1908841))) (node (node (lf 14228553874) (lf 3318163) (lf 6936804516513626652694) (lf 14228553874)) (node (lf 12416622757) (lf 9150368781461153497132) (lf 12416622757) (lf 12416622757)) (node (lf 1098997070630109380) (lf 8043735281518988918842) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 131957302001836) (lf 1022421579353014298) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 52229017165839) (lf 963865986829303854) (lf 8560027928508030550048) (lf 52229017165839)) (node (lf 103916332548268) (lf 9372062976718496792620) (lf 103916332548268) (lf 103916332548268)) (node (lf 122610245066907) (lf 123153624596556) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121131109) (lf 1044959920871243838) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597587) (lf 17114734817) (lf 7305757406889440149516) (lf 1597587)) (node (lf 11879653541) (lf 783720896249823262) (lf 7674674293757002055728) (lf 11879653541)) (node (lf 5436416071) (lf 8264979113515059462196) (lf 5436416071) (lf 5436416071)) (node (lf 15101321377) (lf 8855446079352376918102) (lf 15101321377) (lf 15101321377))) (node (node (lf 113811198713999) (lf 3178809) (lf 7674701296663068655630) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 1117005965339246622) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192781) (lf 1117009263874179126) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789404873) (lf 1022424876948422668) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1253401) (lf 3375473) (lf 8560145016600784257046) (lf 1253401)) (node (lf 31339772813353) (lf 837764093791649836) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 8855446063959214129210) (lf 119311441649815) (lf 119311441649815)) (node (lf 16040911055) (lf 1130507970812559392) (lf 16040911055) (lf 16040911055))) (node (node (lf 1318945) (lf 102259682131973) (lf 7231952427191074488352) (lf 1318945)) (node (lf 139650796044462) (lf 1144009971319881774) (lf 139650796044462) (lf 139650796044462)) (node (lf 1024091) (lf 8043735292514105196622) (lf 1024091) (lf 1024091)) (node (lf 8121147495) (lf 5534662810227242549260) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 598021) (lf 3211529) (lf 6051207674188580175886) (lf 598021)) (node (lf 11745452195) (lf 1008901980485435422) (lf 8560226095687728234544) (lf 11745452195)) (node (lf 14564335817) (lf 8265105214304626065460) (lf 14564335817) (lf 14564335817)) (node (lf 107598678058756990325784612) (lf 1026940570130219098) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5436088337) (lf 3227973) (lf 7010456384819777716246) (lf 5436088337)) (node (lf 132503030849709) (lf 117656066375710) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670224) (lf 1080987063388209206) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 909355) (lf 1022420479036063758) (lf 909355) (lf 909355))) (node (node (lf 1269787) (lf 3375485) (lf 7305631313796454940698) (lf 1269787)) (node (lf 34638710399003) (lf 7822347323339725979692) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882133) (lf 1035941170838618188) (lf 66526426882133) (lf 66526426882133)) (node (lf 16175177905) (lf 1022413883576811558) (lf 16175177905) (lf 16175177905))) (node (node (lf 8338730055520019054755) (lf 139647037456460) (lf 8191210140623480274976) (lf 8338730055520019054755)) (node (lf 1515697) (lf 95665833738286) (lf 1515697) (lf 1515697)) (node (lf 69825498701911) (lf 9371927887421373104206) (lf 69825498701911) (lf 69825498701911)) (node (lf 2039929) (lf 7010438364923710062604) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1646761) (lf 3277079) (lf 6936669404126758780942) (lf 1646761)) (node (lf 95119232770189) (lf 117653515976734) (lf 8191327249606954909756) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 1080962874937835572) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108203214755541699262988326) (lf 9372026976508780085344) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1237139) (lf 3342673) (lf 7969714098252183502870) (lf 1237139)) (node (lf 12148170899) (lf 1144039658134208542) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 954865381221695546) (lf 14430134467) (lf 14430134467)) (node (lf 1663147) (lf 1022420479572934678) (lf 1663147) (lf 1663147))) (node (node (lf 270363) (lf 119855827861534) (lf 7305766421785276301338) (lf 270363)) (node (lf 1548349) (lf 8265123224305089069100) (lf 1548349) (lf 1548349)) (node (lf 136903762043033) (lf 1026938369496236108) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007267) (lf 1022420481854636088) (lf 2007267) (lf 2007267))) (node (node (lf 1026919682362613922) (lf 1080981567373705302) (lf 6789194542823244169252) (lf 1026919682362613922)) (node (lf 55531042086981) (lf 9150548926545760272430) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658228184424664121374) (lf 963886876812034132) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 136905641238745) (lf 6125039685380314759180) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 286731) (lf 14093884496544902529118) (lf 7969741114352389636108) (lf 286731)) (node (lf 3825541159) (lf 126452897906790) (lf 7010591501604692099110) (lf 3825541159)) (node (lf 127008023060679) (lf 1080959576402952238) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332690018337) (lf 9150666041026793046100) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017446539126980612) (lf 3506479) (lf 6936768483318561112078) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 119852807847966) (lf 8560262136579375169606) (lf 34637904994319)) (node (lf 122609439662223) (lf 8322121782) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528037642343) (lf 1022395190134030348) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 47830836387863) (lf 3391845) (lf 7969822184643240591382) (lf 47830836387863)) (node (lf 16443154597) (lf 7600869300864496861228) (lf 16443154597) (lf 16443154597)) (node (lf 52232775720983) (lf 9150539925943575281722) (lf 52232775720983) (lf 52232775720983)) (node (lf 7584210991) (lf 1022431474957811738) (lf 7584210991) (lf 7584210991))) (node (node (lf 52228882915351) (lf 1144013269854748677) (lf 7969741125347505913888) (lf 52228882915351)) (node (lf 69823216705591) (lf 810743595539005486) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126021967331803290) (lf 1117018059967332428) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8389566517) (lf 1022439174357893188) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 303109) (lf 2040049) (lf 8560136003903971360780) (lf 303109)) (node (lf 15637815465) (lf 954857684640038942) (lf 7305757426680649449520) (lf 15637815465)) (node (lf 5973286981) (lf 927840484519936052) (lf 5973286981) (lf 5973286981)) (node (lf 15101206689) (lf 1026938371106963542) (lf 15101206689) (lf 15101206689))) (node (node (lf 7600842263877932630150) (lf 3326265) (lf 7969876223440722624526) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 981901273039798302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461298454544) (lf 1008923970718318646) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132506789388457) (lf 1022439170599796748) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3825475609) (lf 3482023) (lf 7969930271034297679894) (lf 3825475609)) (node (lf 66524279136281) (lf 9150422824656682041388) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804653068487) (lf 9371972912422530613306) (lf 135804653068487) (lf 135804653068487)) (node (lf 16040714415) (lf 1022435873407041568) (lf 16040714415) (lf 16040714415))) (node (node (lf 6509830169) (lf 102263642095674) (lf 8560118000500578123808) (lf 6509830169)) (node (lf 12819308721) (lf 9150422825756193669166) (lf 12819308721) (lf 12819308721)) (node (lf 8389402701) (lf 9150539936938691559502) (lf 8389402701) (lf 8389402701)) (node (lf 8523800663) (lf 6493893502061884063756) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 598041) (lf 3326217) (lf 6936651389728249266190) (lf 598041)) (node (lf 12550758539) (lf 1144009971319816222) (lf 8560145035292481929272) (lf 12550758539)) (node (lf 5302231115) (lf 981883683135504436) (lf 5302231115) (lf 5302231115)) (node (lf 134705812644037) (lf 9372026973210245202010) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11879456911) (lf 3211591) (lf 7969687076654419230742) (lf 11879456911)) (node (lf 11879686313) (lf 1080983764853276702) (lf 11879686313) (lf 11879686313)) (node (lf 5839167571) (lf 1117018059967332406) (lf 5839167571) (lf 5839167571)) (node (lf 1958125) (lf 1022431474152505358) (lf 1958125) (lf 1958125))) (node (node (lf 50031738740763) (lf 3473789) (lf 8560009910810986151962) (lf 50031738740763)) (node (lf 94905178115550791936065562) (lf 927836089560449068) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103971162662587912732344344) (lf 1144027563506122828) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16174948529) (lf 1022424878693253158) (lf 16174948529) (lf 16174948529))) (node (node (lf 88255274378863047984037892) (lf 113258758373454) (lf 8560172043696106668064) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 8265069182209072152622) (lf 1597507) (lf 1597507)) (node (lf 69825498701855) (lf 9371954909019137376334) (lf 69825498701855) (lf 69825498701855)) (node (lf 13872496543863466164312) (lf 8559964867118130970636) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1812045835) (lf 3440927) (lf 7674539167076483022862) (lf 1812045835)) (node (lf 103915728511117) (lf 136347495350302) (lf 8191246185913173721150) (lf 103915728511117)) (node (lf 52232238784527) (lf 1144013269855338548) (lf 52232238784527) (lf 52232238784527)) (node (lf 131407277777063) (lf 9150621013826612281444) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403111059) (lf 3473751) (lf 6936714444521079078934) (lf 10403111059)) (node (lf 1482805) (lf 1144040757645852702) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1026922976333365306) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389533805) (lf 1022431474689376278) (lf 8389533805) (lf 8389533805))) (node (node (lf 4093911053) (lf 8321744903) (lf 8560145018799807512602) (lf 4093911053)) (node (lf 4094124077) (lf 9371927868729675431980) (lf 4094124077) (lf 4094124077)) (node (lf 136903762026649) (lf 117656066375756) (lf 136903762026649) (lf 136903762026649)) (node (lf 2023651) (lf 1022439173552586808) (lf 2023651) (lf 2023651))) (node (node (lf 56628540203047) (lf 1080983766396960858) (lf 8191147092427720228900) (lf 56628540203047)) (node (lf 125907571876035) (lf 9150566940944269787182) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025162959) (lf 8855419056655101018196) (lf 123710025162959) (lf 123710025162959)) (node (lf 16712016057) (lf 7010483400919983849484) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 7231916387398939181068) (lf 1138823)) (node (lf 7046766629) (lf 131950456045680) (lf 7674692302657953431590) (lf 7046766629)) (node (lf 127008023109831) (lf 1144009971320455214) (lf 127008023109831) (lf 127008023109831)) (node (lf 6510223393) (lf 9372062998708729348180) (lf 6510223393) (lf 6510223393))) (node (node (lf 11543904397) (lf 3309873) (lf 6936804512115580141582) (lf 11543904397)) (node (lf 91277957943850287122169870) (lf 136347495530526) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781587041621250719886) (lf 1008919572671742006) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129454227529) (lf 1022405085738827788) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 84023517546404981246148614) (lf 3408231) (lf 7305757412386998288406) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 8855247897879028072492) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215052822) (lf 8855401027962940342330) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523735119) (lf 1044959918455324698) (lf 8523735119) (lf 8523735119))) (node (node (lf 34636696838159) (lf 123154362794038) (lf 7010555469509138186272) (lf 34636696838159)) (node (lf 34638307647519) (lf 837765192095285294) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510305357) (lf 1117019159478976588) (lf 6510305357) (lf 6510305357)) (node (lf 16712114389) (lf 1022439174492110918) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 319495) (lf 3162371) (lf 7969849200743446724620) (lf 319495)) (node (lf 3959791659) (lf 1144008871808172062) (lf 8560136023695180660784) (lf 3959791659)) (node (lf 7047159881) (lf 1080962874132234292) (lf 7047159881) (lf 7047159881)) (node (lf 1876195) (lf 1117010363654537302) (lf 1876195) (lf 1876195))) (node (node (lf 1140973581) (lf 3473723) (lf 8191327224318187470862) (lf 1140973581)) (node (lf 62125695688745) (lf 1080980466318344222) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353743) (lf 1144031961552699446) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855486620552901755048) (lf 1022401787338113038) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805780631) (lf 3252619) (lf 8560262110191096102934) (lf 10805780631)) (node (lf 11511308765289616048152) (lf 954857684640301100) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571270) (lf 1116994970491748410) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577312605488510992432) (lf 1022408385884373028) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 123156108083344) (lf 123154362794060) (lf 7674692299359418548256) (lf 123156108083344)) (node (lf 1564833) (lf 954858784151928878) (lf 1564833) (lf 1564833)) (node (lf 696397) (lf 8412679181188222074958) (lf 696397) (lf 696397)) (node (lf 7986667575) (lf 8190993956846249820172) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1253511) (lf 3293453) (lf 7674521152677973508110) (lf 1253511)) (node (lf 26941055082509) (lf 954862082686615582) (lf 7969849227131725791292) (lf 26941055082509)) (node (lf 13893197963) (lf 9371954894725486215220) (lf 13893197963) (lf 13893197963)) (node (lf 9003074085041039229124) (lf 8486529217773582450784) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14026940557) (lf 3457357) (lf 6125039690877872898070) (lf 14026940557)) (node (lf 16174686353) (lf 1035951066443415582) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 126452159529014) (lf 6107586627) (lf 6107586627)) (node (lf 1941675) (lf 1044959917650018318) (lf 1941675) (lf 1941675))) (node (node (lf 102264984453258) (lf 3408255) (lf 7010555466210603302938) (lf 102264984453258)) (node (lf 103916399583387) (lf 8412670155297269645356) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509781) (lf 1026937269984591948) (lf 123709622509781) (lf 123709622509781)) (node (lf 958515) (lf 1044959919260631078) (lf 958515) (lf 958515))) (node (node (lf 99517413499043) (lf 1035944471588290644) (lf 8560181050895361425440) (lf 99517413499043)) (node (lf 13624713411) (lf 8043735274921919152174) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451407) (lf 9371981930616901648462) (lf 69825364451407) (lf 69825364451407)) (node (lf 16712130777) (lf 6789095450437302304780) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 11476770955) (lf 3178789) (lf 6493974567954688507918) (lf 11476770955)) (node (lf 130304812884133) (lf 927843783054671902) (lf 8560226103384309628990) (lf 130304812884133)) (node (lf 100949364644900102929432590) (lf 1008908577555300406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 135805726941383) (lf 9372026978707803340900) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161240211) (lf 3277145) (lf 7305658333195195957270) (lf 14161240211)) (node (lf 11363716799950764785700) (lf 1144050653250650142) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5973385285) (lf 102262903504954) (lf 5973385285) (lf 5973385285)) (node (lf 7315693645) (lf 1022405086678351898) (lf 7315693645) (lf 7315693645))) (node (node (lf 18144022454295) (lf 927836090298646572) (lf 8560289133987883630618) (lf 18144022454295)) (node (lf 68723570810925) (lf 9371954890327439704108) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265118743802991411352) (lf 1080983764853276748) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2056403) (lf 1022425979681292348) (lf 2056403) (lf 2056403))) (node (node (lf 88859811120685952419553286) (lf 1026943867054456837) (lf 8560118002699601379364) (lf 88859811120685952419553286)) (node (lf 125357748953282) (lf 8855446057362144362542) (lf 125357748953282) (lf 125357748953282)) (node (lf 140202699612367) (lf 8486511196778003169364) (lf 140202699612367) (lf 140202699612367)) (node (lf 1024123) (lf 7969714092754625363980) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204363) (lf 17114718431) (lf 8560081960708442816524) (lf 1204363)) (node (lf 11342766245) (lf 1144050653250650117) (lf 7969930279830390702118) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 1144013269854765108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15101321433) (lf 981902374833176662) (lf 15101321433) (lf 15101321433))) (node (node (lf 81604190059559036492267526) (lf 3408183) (lf 7674692289463813898254) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 963883575726948382) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 981901273039798326) (lf 1712209) (lf 1712209)) (node (lf 108807751488355205487591464) (lf 1022413881831981068) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 963853893275631750) (lf 3309929) (lf 8560136009401529499670) (lf 963853893275631750)) (node (lf 93696104730989123407855638) (lf 94563100704812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 9150566947541339553850) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114734831) (lf 1022418281220735008) (lf 17114734831) (lf 17114734831))) (node (node (lf 86441664369572614550798358) (lf 9060712502) (lf 8191147090228696973344) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 981880382318624814) (lf 12819325103) (lf 12819325103)) (node (lf 8389353557) (lf 1144046255204073548) (lf 8389353557) (lf 8389353557)) (node (lf 16443416757) (lf 1044959922079203408) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1368199) (lf 3416479) (lf 8191291194421656813580) (lf 1368199)) (node (lf 11745468587) (lf 95662612267038) (lf 8191210149419573297200) (lf 11745468587)) (node (lf 15638012103) (lf 8855364995867386429492) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 8855446081551400173658) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 3350935) (lf 6125012669280108625942) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 981902372551442462) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132506252353681) (lf 1117012562409111606) (lf 132506252353681) (lf 132506252353681)) (node (lf 909421) (lf 1022407284896333838) (lf 909421) (lf 909421))) (node (node (lf 1515673) (lf 3449251) (lf 6789122479731647971354) (lf 1515673)) (node (lf 16711622825) (lf 1026915279751970860) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 963883575726948428) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175194289) (lf 1022421580024102948) (lf 16175194289) (lf 16175194289))) (node (node (lf 12013838499) (lf 131950455947340) (lf 7231979448788838760480) (lf 12013838499)) (node (lf 12685025441) (lf 1026916379263598638) (lf 12685025441) (lf 12685025441)) (node (lf 53332690034775) (lf 963883578277150798) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114783975) (lf 6124994649384040972300) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1384593) (lf 3260687) (lf 5903651735997144842254) (lf 1384593)) (node (lf 90673421184014633310388236) (lf 102258474139678) (lf 7674737350748855124028) (lf 90673421184014633310388236)) (node (lf 5436448837) (lf 9371972909123995729972) (lf 5436448837) (lf 5436448837)) (node (lf 1892455) (lf 8855473106447699329120) (lf 1892455) (lf 1892455))) (node (node (lf 7674638256168252850316) (lf 3178833) (lf 7010483406417541988374) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 1035953265466703902) (lf 3959857203) (lf 3959857203)) (node (lf 14698586323) (lf 136347764326454) (lf 14698586323) (lf 14698586323)) (node (lf 1958059) (lf 1130491477466808342) (lf 1958059) (lf 1958059))) (node (node (lf 981886983751221386) (lf 3539327) (lf 7674692296060883664922) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 8043744281021662281772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509769) (lf 116556554731596) (lf 123709622509769) (lf 123709622509769)) (node (lf 811059) (lf 1022421580829409328) (lf 811059) (lf 811059))) (node (node (lf 125905692598437) (lf 1008923970718318597) (lf 8191327234213792120864) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 9150539919346505515054) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232641437727) (lf 8043744303011894837332) (lf 52232641437727) (lf 52232641437727)) (node (lf 136905775325369) (lf 7969687071156861091852) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 13624270987) (lf 3162407) (lf 7231844330904412749838) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 1008908577555300382) (lf 7969930296323065118788) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 113254932774966) (lf 114912858300559) (lf 114912858300559)) (node (lf 9076870068535266394278) (lf 1080990362728530022) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14295670937) (lf 3391835) (lf 6936768487716607623190) (lf 14295670937)) (node (lf 12685058227) (lf 783720898263105580) (lf 12685058227) (lf 12685058227)) (node (lf 134704738771141) (lf 8855364999165921312826) (lf 134704738771141) (lf 134704738771141)) (node (lf 7315497005) (lf 1022413882771505178) (lf 7315497005) (lf 7315497005))) (node (node (lf 18144022421519) (lf 94567060701228) (lf 7010501426313609642016) (lf 18144022421519)) (node (lf 12685107381) (lf 9371981911925203976236) (lf 12685107381) (lf 12685107381)) (node (lf 9150593986187708924056) (lf 1026943867054456908) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1728691) (lf 1022425979815510078) (lf 1728691) (lf 1728691))) (node (node (lf 783718705347707014) (lf 123154363023456) (lf 8191201135623248773156) (lf 783718705347707014)) (node (lf 1630279) (lf 8486529190285791756334) (lf 1630279) (lf 1630279)) (node (lf 1144037465621479630) (lf 9371954912317672259668) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 2089211) (lf 6936714439023520940044) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 548869) (lf 14020088513050675347516) (lf 8191093036038052151308) (lf 548869)) (node (lf 1384489) (lf 1144039658738401380) (lf 6936768496512700645414) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 8855473078959908634670) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338129) (lf 9371972926716181774420) (lf 6510338129) (lf 6510338129))) (node (node (lf 3020038157) (lf 3457325) (lf 6936714440123032567822) (lf 3020038157)) (node (lf 1433647) (lf 113254932774942) (lf 8191291226307494019142) (lf 1433647)) (node (lf 122609573945487) (lf 125351037075510) (lf 122609573945487) (lf 122609573945487)) (node (lf 62129454243941) (lf 1117024657305698416) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14228553880) (lf 3473761) (lf 7010591492808599076886) (lf 14228553880)) (node (lf 134702591025317) (lf 783720901484331052) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 8265096210403906191418) (lf 1761367) (lf 1761367)) (node (lf 7584211047) (lf 1130507970409906202) (lf 7584211047) (lf 7584211047))) (node (node (lf 52231030448159) (lf 95666572329006) (lf 6789149504627947126816) (lf 52231030448159)) (node (lf 1564735) (lf 1144008871808827436) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1144037459110920268) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121131093) (lf 1022425980218163268) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1597603) (lf 2089201) (lf 7674692288364302270476) (lf 1597603)) (node (lf 12416524453) (lf 94561624227870) (lf 8560118009296671146032) (lf 12416524453)) (node (lf 5973286983) (lf 8855274923874838855732) (lf 5973286983) (lf 5973286983)) (node (lf 15101272273) (lf 1008923972597448790) (lf 15101272273) (lf 15101272273))) (node (node (lf 113811198697611) (lf 3227961) (lf 7969849201842958352398) (lf 113811198697611)) (node (lf 8781505959783715651750) (lf 113258019799070) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 116556554731574) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506789404841) (lf 1022425976460066828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214797335) (lf 3408241) (lf 7969876227838769135638) (lf 2214797335)) (node (lf 31339772813337) (lf 7600896322462261133356) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415255) (lf 1008908579434659898) (lf 135804250415255) (lf 135804250415255)) (node (lf 16040911023) (lf 1022424878290599968) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214846489) (lf 102259682131975) (lf 7674674284960909033504) (lf 2214846489)) (node (lf 12819341489) (lf 837765193303277614) (lf 12819341489) (lf 12819341489)) (node (lf 6510256205) (lf 8265096221399022469198) (lf 6510256205) (lf 6510256205)) (node (lf 8121147479) (lf 5903597691702104670220) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 204817) (lf 3227913) (lf 6124994650483552600078) (lf 204817)) (node (lf 12550791339) (lf 1080959575597105182) (lf 7010609525898806263864) (lf 12550791339)) (node (lf 15638077641) (lf 8855401024664405458996) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076771388835266596) (lf 1035947769384976474) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436219409) (lf 3293509) (lf 7231817313704694988822) (lf 5436219409)) (node (lf 11879702697) (lf 1144031961552699422) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609906933904) (lf 123153624596534) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811051) (lf 1022421578547707918) (lf 811051) (lf 811051))) (node (node (lf 3959676955) (lf 3391869) (lf 7674566195271317061658) (lf 3959676955)) (node (lf 94905178124558541550665770) (lf 8265069181109560524844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769431) (lf 1080977167783411788) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175145169) (lf 1022418281623388198) (lf 16175145169) (lf 16175145169))) (node (node (lf 1351717) (lf 963883579015348302) (lf 8560145022098342395936) (lf 1351717)) (node (lf 1515681) (lf 1144009971320061998) (lf 1515681) (lf 1515681)) (node (lf 53332690001951) (lf 8486511193479468286030) (lf 53332690001951) (lf 53332690001951)) (node (lf 66528440164409) (lf 7674521151578461880332) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 900812294652559494) (lf 3293463) (lf 7010456380421731205134) (lf 900812294652559494)) (node (lf 103915460059277) (lf 119852807667742) (lf 8560289152679581302844) (lf 103915460059277)) (node (lf 1695823) (lf 9372026952319524274228) (lf 1695823) (lf 1695823)) (node (lf 108203214782563297027211302) (lf 1117015861212676192) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1269907) (lf 3342675) (lf 8191075027137100775446) (lf 1269907)) (node (lf 12550824099) (lf 1080990361923141662) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 963872580610654266) (lf 14430134419) (lf 14430134419)) (node (lf 9224444023323630321834) (lf 1022421579084578838) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 4093861901) (lf 123151745007623) (lf 7674701303260138422298) (lf 4093861901)) (node (lf 33539064504365) (lf 8855419034664868462636) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622493385) (lf 1035945568885194828) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007251) (lf 1022421581366280248) (lf 2007251) (lf 2007251))) (node (node (lf 1026919682631049378) (lf 1117010364392734806) (lf 6936768495413189017636) (lf 1026919682631049378)) (node (lf 97926090784102505085681668) (lf 963865986091106350) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025195735) (lf 8265123246295321624660) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905641238713) (lf 6493974566855176880140) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 548875) (lf 14093884496544902529086) (lf 8191102043237306908684) (lf 548875)) (node (lf 7046766631) (lf 1144040757645852677) (lf 7674674288259443916838) (lf 7046766631)) (node (lf 118211393151171) (lf 9372026949020989390894) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332689952801) (lf 1080980467123880020) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 94567664820362) (lf 3178801) (lf 7010555459613533536270) (lf 94567664820362)) (node (lf 25841409253391) (lf 123151745384478) (lf 8191327260602071187536) (lf 25841409253391)) (node (lf 131406606491791) (lf 139646433067062) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129454243913) (lf 1022399588180606988) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 47832447049751) (lf 3424613) (lf 8191183113528157863958) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 7896017206044386557996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 954865383906115642) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523735143) (lf 1022435873004388378) (lf 8523735143) (lf 8523735143))) (node (node (lf 34636696870927) (lf 1144013269854748679) (lf 8560036935707285307424) (lf 34636696870927)) (node (lf 34638576082975) (lf 8043591159733843034158) (lf 34638576082975) (lf 34638576082975)) (node (lf 1126020317460381850) (lf 125352647884876) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 7852564533) (lf 1044959921273897028) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 565253) (lf 2040033) (lf 7231979437793722482700) (lf 565253)) (node (lf 15637881001) (lf 963864884028997662) (lf 7674692308155511570480) (lf 15637881001)) (node (lf 7047028805) (lf 954862082686812212) (lf 7047028805) (lf 7047028805)) (node (lf 1013431976446263456) (lf 1035945570361720918) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 927837190414786694) (lf 3359035) (lf 8191246159524894654478) (lf 927837190414786694)) (node (lf 8781505959233624260750) (lf 1008922871206674462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461164236816) (lf 1035945568885194806) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 136904835899561) (lf 1044959917515800588) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5972959257) (lf 3391859) (lf 8191291199919214952470) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 837764097012875308) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976533143) (lf 1035930177198932026) (lf 122609976533143) (lf 122609976533143)) (node (lf 1974385) (lf 1022439171941974048) (lf 1974385) (lf 1974385))) (node (node (lf 6509830161) (lf 113258757996620) (lf 7010609512704666730528) (lf 6509830161)) (node (lf 12819308705) (lf 837765196524503086) (lf 12819308705) (lf 12819308705)) (node (lf 794701) (lf 954876379022393422) (lf 794701) (lf 794701)) (node (lf 8523800631) (lf 6936615359831718608908) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 598057) (lf 3178765) (lf 7010438366023221690382) (lf 598057)) (node (lf 6862972516324592599178) (lf 98959670804510) (lf 8560226100085774745656) (lf 6862972516324592599178)) (node (lf 6107553867) (lf 8486511179185817124916) (lf 6107553867) (lf 6107553867)) (node (lf 134705812644005) (lf 1117012562677792858) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14026940559) (lf 3260743) (lf 8191048005539336503318) (lf 14026940559)) (node (lf 11879686289) (lf 119855089664030) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 125352647884854) (lf 6107603027) (lf 6107603027)) (node (lf 1941731) (lf 1022435872199081998) (lf 1941731) (lf 1941731))) (node (node (lf 50031738707979) (lf 3539325) (lf 7010501423015074758682) (lf 50031738707979)) (node (lf 94905178124557991190806554) (lf 9371873825534146887724) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048106303450790821912) (lf 963886874261880908) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8892402629997261095088) (lf 1022425978204897318) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88255274414891845003001860) (lf 1144027564110495822) (lf 7674737335355692335136) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 927837189072076846) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 8486529207877977800782) (lf 52232909938767) (lf 52232909938767)) (node (lf 13872496543863466164280) (lf 5903651734897633214476) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1812062219) (lf 3490079) (lf 7969687072256372719630) (lf 1812062219)) (node (lf 130304812916909) (lf 8321941534) (lf 8560181067388035842110) (lf 130304812916909)) (node (lf 52232104501263) (lf 102259682132022) (lf 52232104501263) (lf 52232104501263)) (node (lf 135805324288199) (lf 1035953266943115364) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12013723795) (lf 3539287) (lf 7010501420816051503126) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 131949717749790) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1035930175722324026) (lf 1744981) (lf 1744981)) (node (lf 7584194637) (lf 1022435872735952918) (lf 7584194637) (lf 7584194637))) (node (node (lf 270349) (lf 9060712478) (lf 8191246166121964421146) (lf 270349)) (node (lf 68723570860077) (lf 8486511174787770613804) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930377) (lf 1144031961552699468) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023635) (lf 1044959920468590648) (lf 2023635) (lf 2023635))) (node (node (lf 88858040197222780681601030) (lf 1117012562409111557) (lf 8560081973902582349860) (lf 88858040197222780681601030)) (node (lf 125908377182403) (lf 981880384600621102) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202833862871) (lf 9150566961834990714964) (lf 140202833862871) (lf 140202833862871)) (node (lf 16711884985) (lf 7231844329804901122060) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 1204359) (lf 17114783983) (lf 7674638245168773726220) (lf 1204359)) (node (lf 3825606697) (lf 136347764326405) (lf 8191201136722760400934) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 98961147215924) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332287299617) (lf 1144030862041382996) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1171471) (lf 3326257) (lf 7010591488410552565774) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 8322121758) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 1117005965339246646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66527500738633) (lf 1130491476795719692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84023517546408279781031942) (lf 3424615) (lf 7674692293861860409366) (lf 84023517546408279781031942)) (node (lf 65425170178103) (lf 810742499248603180) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511432038389123694614) (lf 963872583160873018) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523735087) (lf 1022407286104293408) (lf 8523735087) (lf 8523735087))) (node (node (lf 52228882882575) (lf 131950455947318) (lf 7231916398394055458848) (lf 52228882882575)) (node (lf 69823216672815) (lf 95662612332590) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389402715) (lf 126452159529036) (lf 8389402715) (lf 8389402715)) (node (lf 16712114357) (lf 1044959921408114758) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 581639) (lf 3195139) (lf 8191210129628363997196) (lf 581639)) (node (lf 3959808043) (lf 810743593928343582) (lf 7305766433879904206896) (lf 3959808043)) (node (lf 13490512069) (lf 1116991671688069172) (lf 13490512069) (lf 13490512069)) (node (lf 1892579) (lf 1144031961553010774) (lf 1892579) (lf 1892579))) (node (node (lf 2214731791) (lf 3506491) (lf 8560289127390813863950) (lf 2214731791)) (node (lf 62125695688721) (lf 1117009263874179102) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085573265) (lf 1008926169741606966) (lf 123709085573265) (lf 123709085573265)) (node (lf 9150634525732254580904) (lf 1130488178395004942) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12416393367) (lf 3375481) (lf 8560289131788860375062) (lf 12416393367)) (node (lf 12416622761) (lf 963864884029259820) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 9372062984415078187066) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13577312605488510795824) (lf 1022413883442593828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2617548835) (lf 125353386082380) (lf 7969840204539308245024) (lf 2617548835)) (node (lf 12685090993) (lf 963865983540887598) (lf 12685090993) (lf 12685090993)) (node (lf 1024085) (lf 8486466157483194499150) (lf 1024085) (lf 1024085)) (node (lf 17114800375) (lf 5682272791614206427148) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1384583) (lf 3162383) (lf 7969669057857863204878) (lf 1384583)) (node (lf 33538393350157) (lf 1080962874132037662) (lf 8191210156016643063868) (lf 33538393350157)) (node (lf 14698504387) (lf 8486529193584326639668) (lf 14698504387) (lf 14698504387)) (node (lf 9003074085041039229092) (lf 8855464099248444571744) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879587985) (lf 3440975) (lf 6493974572352735019030) (lf 11879587985)) (node (lf 8855234388183685070992) (lf 1080987063388209182) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107586579) (lf 1144040757645852726) (lf 6107586579) (lf 6107586579)) (node (lf 1958115) (lf 1022401787874983958) (lf 1958115) (lf 1958115))) (node (node (lf 119857170497674) (lf 3441023) (lf 8191147086930162090010) (lf 119857170497674)) (node (lf 105015911276699) (lf 8855392013067104190508) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764553) (lf 1035944469373550668) (lf 119311441764553) (lf 119311441764553)) (node (lf 974947) (lf 1022418282294476848) (lf 974947) (lf 974947))) (node (node (lf 125905692565667) (lf 1117009264881107028) (lf 7969930276531855818784) (lf 125905692565667)) (node (lf 14161584323) (lf 8265096203806836424750) (lf 14161584323) (lf 14161584323)) (node (lf 52232909873183) (lf 1080977168588996686) (lf 52232909873183) (lf 52232909873183)) (node (lf 16712130745) (lf 6936669403027247153164) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 13624254603) (lf 3195173) (lf 6789122473134578204686) (lf 13624254603)) (node (lf 130303739076749) (lf 954865381221548062) (lf 8191327250706466537534) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 1116994970222805046) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131407143297191) (lf 1117018060235931748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12147957907) (lf 3293529) (lf 7674593214670058078230) (lf 12147957907)) (node (lf 101716973740197) (lf 139646433460254) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852466261) (lf 1144016568389828666) (lf 7852466261) (lf 7852466261)) (node (lf 7315693613) (lf 1130491477735243802) (lf 7315693613) (lf 7315693613))) (node (node (lf 18144022454287) (lf 954857688062918700) (lf 6493992592248802672672) (lf 18144022454287)) (node (lf 8389107765) (lf 1026915281362780204) (lf 8389107765) (lf 8389107765)) (node (lf 9150593986187843240088) (lf 1117012562409111628) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2056371) (lf 1022431477239513148) (lf 2056371) (lf 2056371))) (node (node (lf 96218610196643) (lf 1035951068658057312) (lf 7010609514903689986084) (lf 96218610196643)) (node (lf 1026937276696404162) (lf 9150593962542034059310) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 140202699579599) (lf 8855446078252865290324) (lf 140202699579599) (lf 140202699579599)) (node (lf 1040507) (lf 8191075021639542636556) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335435) (lf 17114587327) (lf 7010591487311040937996) (lf 1335435)) (node (lf 11879653543) (lf 1144050653250650119) (lf 8560226090190170095654) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 837768491838160948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025179297) (lf 9371927891819419615318) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81605370651179753903570950) (lf 3424567) (lf 7969840194643703595022) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 981897974504865822) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412365) (lf 1008922871206674486) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789404901) (lf 1022418279878557708) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 963853893275631750) (lf 3359083) (lf 7674701301061115166742) (lf 963853893275631750)) (node (lf 93696104730989123407757334) (lf 1008900880973873196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653084887) (lf 981886981670387770) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194319) (lf 1022420480244023328) (lf 16175194319) (lf 16175194319))) (node (node (lf 86441664369572614550798350) (lf 139646432886789) (lf 8560081971703559094304) (lf 86441664369572614550798350)) (node (lf 17114325179) (lf 1008901980485500974) (lf 17114325179) (lf 17114325179)) (node (lf 745557) (lf 136347764326476) (lf 745557) (lf 745557)) (node (lf 1117027413064843444) (lf 1022439175700070488) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 1630343) (lf 3514795) (lf 8191327223218675843084) (lf 1630343)) (node (lf 11611234467) (lf 927837185984806942) (lf 7674728336952530599984) (lf 11611234467)) (node (lf 14027399365) (lf 927840487606960180) (lf 14027399365) (lf 14027399365)) (node (lf 57731139018789) (lf 1008926171620704346) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473613) (lf 3547567) (lf 6493947550754970746902) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 1008923970718318622) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080987069898670280) (lf 119855089664054) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 892971) (lf 1022408384407977998) (lf 892971) (lf 892971))) (node (node (lf 1777817) (lf 3473785) (lf 6936696432321592819738) (lf 1777817)) (node (lf 16711622809) (lf 1080958476085723180) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 981897974504865868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175177961) (lf 1022425978070679588) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476983971) (lf 136348502523980) (lf 7305766425083811184672) (lf 11476983971)) (node (lf 1548465) (lf 1035923578652557358) (lf 1548465) (lf 1548465)) (node (lf 69825498701915) (lf 9371909873022863589454) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114783959) (lf 6493929530858903093260) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1646737) (lf 3162391) (lf 6125012664882062114830) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 5100716062) (lf 7969930291925018607676) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 8855473082258443518004) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273252903) (lf 1035951067919859808) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 3211601) (lf 7231844335302459260950) (lf 1204243)) (node (lf 3959873587) (lf 1080989262411497502) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1144050653250650166) (lf 14295916739) (lf 14295916739)) (node (lf 1859787) (lf 1022407285433204758) (lf 1859787) (lf 1859787))) (node (node (lf 981886983751221386) (lf 9060319262) (lf 7969840201240773361690) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 8265105209906579554348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904298930391) (lf 1144030862041055308) (lf 136904298930391) (lf 136904298930391)) (node (lf 679987) (lf 1022431476434206768) (lf 679987) (lf 679987))) (node (node (lf 125906229502117) (lf 1008923973335646294) (lf 8560262115688654241824) (lf 125906229502117)) (node (lf 1613893) (lf 954858786836348974) (lf 1613893) (lf 1613893)) (node (lf 69825364418591) (lf 8265105231896812109908) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712114409) (lf 8191048000041778364428) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 11476885643) (lf 3211559) (lf 7674566188674247294990) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 1026922976333217822) (lf 8191291225207982391364) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 116553870311478) (lf 122609573945543) (lf 122609573945543)) (node (lf 8781695141208057757862) (lf 9372026979807314968678) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12080840850) (lf 3490139) (lf 7010555464011580047382) (lf 12080840850)) (node (lf 12148170917) (lf 7822203208151649861676) (lf 12148170917) (lf 12148170917)) (node (lf 14564368581) (lf 9150512904345811009594) (lf 14564368581) (lf 14564368581)) (node (lf 16175177957) (lf 1022418280818081818) (lf 16175177957) (lf 16175177957))) (node (node (lf 34636831121431) (lf 95666571755566) (lf 7305649331493499338784) (lf 34636831121431)) (node (lf 12685107373) (lf 1080958476891324460) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1035951066443415628) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 1022435875420307518) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8486285992611741450374) (lf 1035953267681312868) (lf 7674701308757696561188) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 8855464071760653877294) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144037465621446862) (lf 8486529211176512684116) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 2056411) (lf 7231862344203410636812) (lf 2056411) (lf 2056411)))))) (node (node (node (node (node (lf 286727) (lf 2089087) (lf 6936723446222775697420) (lf 286727)) (node (lf 2751782949) (lf 1080990363466727526) (lf 8560081975002093977638) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 9150620984139798331438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510338081) (lf 8855473099850629562452) (lf 6510338081) (lf 6510338081))) (node (node (lf 5167521805) (lf 3359023) (lf 6936723447322287325198) (lf 5167521805)) (node (lf 34637904994343) (lf 116553870311454) (lf 8560226107782356140102) (lf 34637904994343)) (node (lf 122609439694991) (lf 131948912148534) (lf 122609439694991) (lf 122609439694991)) (node (lf 66527500755045) (lf 1144046255204171888) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1237015) (lf 3514795) (lf 7231952421693516349462) (lf 1237015)) (node (lf 16443187381) (lf 9371729710346070769708) (lf 16443187381) (lf 16443187381)) (node (lf 48934106587207) (lf 8412670162993851039802) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523751535) (lf 1022424877887946778) (lf 8523751535) (lf 8523751535))) (node (node (lf 17044242358287) (lf 1144009971924451374) (lf 7010510433512864399392) (lf 17044242358287)) (node (lf 34638576148527) (lf 810743594062610478) (lf 34638576148527) (lf 34638576148527)) (node (lf 1126021967331868874) (lf 1035953265466703948) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8121131061) (lf 1022431477776384068) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 873787397950750854) (lf 2089185) (lf 7969840193544191967244) (lf 873787397950750854)) (node (lf 15637749925) (lf 837764092583575582) (lf 7010609521500759752752) (lf 15637749925)) (node (lf 7047028807) (lf 837768495059386420) (lf 7047028807) (lf 7047028807)) (node (lf 123709622460577) (lf 9371954913417183887446) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 783705509597364358) (lf 3277113) (lf 8191210130727875624974) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 1144027563506122782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 1144030862041055286) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136904835915945) (lf 1022431474018287628) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3825410071) (lf 3441009) (lf 7674737329858134196246) (lf 3825410071)) (node (lf 66524279136309) (lf 8264979109117012951084) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976631495) (lf 9371954898024021098554) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114718415) (lf 1022425977802244128) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214846481) (lf 102262903357445) (lf 7969822190140798730272) (lf 2214846481)) (node (lf 12819341473) (lf 8264979110216524578862) (lf 12819341473) (lf 12819341473)) (node (lf 8389402709) (lf 8412670173988967317582) (lf 8389402709) (lf 8389402709)) (node (lf 8121147447) (lf 6051171644292049518604) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 335889) (lf 3260681) (lf 6493929531958414721038) (lf 335889)) (node (lf 11745452171) (lf 1116988373152940062) (lf 7674701319752812838968) (lf 11745452171)) (node (lf 15638143177) (lf 963869284625989684) (lf 15638143177) (lf 15638143177)) (node (lf 130307766132933) (lf 9371981937213971415130) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9731956877) (lf 3342661) (lf 7305604289999667413014) (lf 9731956877)) (node (lf 11879702673) (lf 1008926169741606942) (lf 11879702673) (lf 11879702673)) (node (lf 1080987069898621072) (lf 1144037459110920246) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 614443) (lf 1022424877082640398) (lf 614443) (lf 614443))) (node (node (lf 6107160603) (lf 3416479) (lf 7969714100451206758426) (lf 6107160603)) (node (lf 94905178124558541550665754) (lf 8855364991469339918380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882121) (lf 1117005965339246668) (lf 66526426882121) (lf 66526426882121)) (node (lf 16175145137) (lf 1022420480646676518) (lf 16175145137) (lf 16175145137))) (node (node (lf 55528894341157) (lf 1008919575289135182) (lf 7674728328156437577760) (lf 55528894341157)) (node (lf 1450145) (lf 7896134300734210031662) (lf 1450145) (lf 1450145)) (node (lf 69825498701903) (lf 8855446074954330406990) (lf 69825498701903) (lf 69825498701903)) (node (lf 66528305946681) (lf 7969669056758351577100) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1138699) (lf 3326231) (lf 7231817309306648477710) (lf 1138699)) (node (lf 103915728511141) (lf 123151745204254) (lf 7674728344649111994430) (lf 103915728511141)) (node (lf 52232238784583) (lf 1116991671956865076) (lf 52232238784583) (lf 52232238784583)) (node (lf 135805726957799) (lf 9372063005305799114848) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1466515) (lf 3408215) (lf 8560009908611962896406) (lf 1466515)) (node (lf 12550824083) (lf 1117019159478976542) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 981886979388571706) (lf 14698569923) (lf 14698569923)) (node (lf 1941613) (lf 1022424877619511318) (lf 1941613) (lf 1941613))) (node (node (lf 221197) (lf 126452897726494) (lf 7969849208440028119066) (lf 221197)) (node (lf 4094124085) (lf 9150566939844758159404) (lf 4094124085) (lf 4094124085)) (node (lf 136904298930389) (lf 1080981565829988428) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007219) (lf 1022425979412856888) (lf 2007219) (lf 2007219))) (node (node (lf 1026919682631073957) (lf 117656804884566) (lf 7010555471708161441828) (lf 1026919682631073957)) (node (lf 97926681115941660810297348) (lf 9371909855430677545006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025195727) (lf 8412697198885266473044) (lf 123710025195727) (lf 123710025195727)) (node (lf 136905641107641) (lf 6789122472035066576908) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 286739) (lf 14093884496544902398014) (lf 6936768482219049484300) (lf 286739)) (node (lf 3288670245) (lf 1144040757645852679) (lf 8560118003799113007142) (lf 3288670245)) (node (lf 127007486173379) (lf 1116988373421981742) (lf 127007486173379) (lf 127007486173379)) (node (lf 6510288977) (lf 9372026969911710318676) (lf 6510288977) (lf 6510288977))) (node (node (lf 9664831626) (lf 3211569) (lf 7674638246268285353998) (lf 9664831626)) (node (lf 34637770711055) (lf 125351037075486) (lf 8560262142076933308496) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 954876376337989686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500755017) (lf 1022401787203895308) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84022336846697872777953286) (lf 3457381) (lf 8560117995003019984918) (lf 84022336846697872777953286)) (node (lf 31339772796951) (lf 8043591158634331406380) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232641372183) (lf 8043744288718243676218) (lf 52232641372183) (lf 52232641372183)) (node (lf 7449927759) (lf 1022439171539320858) (lf 7449927759) (lf 7449927759))) (node (node (lf 52228882915343) (lf 1144013270459334708) (lf 6789194540624220913696) (lf 52228882915343)) (node (lf 69823216705583) (lf 810743598760230958) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956382669815962) (lf 1144039658134208588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7852433461) (lf 1022431477910601798) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 122887) (lf 1974497) (lf 7305766414088694906892) (lf 122887)) (node (lf 1400875) (lf 981879282806915102) (lf 7969840213335401267248) (lf 1400875)) (node (lf 5973352521) (lf 963869282075770932) (lf 5973352521) (lf 5973352521)) (node (lf 827491) (lf 1080981566635507798) (lf 827491) (lf 827491))) (node (node (lf 927837190347636870) (lf 3391803) (lf 7969930266636251168782) (lf 927837190347636870)) (node (lf 1450033) (lf 1026937269984591902) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 1117010363385823286) (lf 123709085573321) (lf 123709085573321)) (node (lf 9150666052579048063176) (lf 1022399588314824718) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5973155865) (lf 3424627) (lf 8560226081394077073430) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 9371783753541599313964) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804653068439) (lf 1080966173472718906) (lf 135804653068439) (lf 135804653068439)) (node (lf 62129454063665) (lf 1130525562998865952) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10625756950164884619280) (lf 117656804573260) (lf 7231970441589584003104) (lf 10625756950164884619280)) (node (lf 1564857) (lf 9371783754641110941742) (lf 1564857) (lf 1564857)) (node (lf 1024097) (lf 8043744299713359953998) (lf 1024097) (lf 1024097)) (node (lf 7986798679) (lf 7010402336126691033100) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 79791760605869320014184452) (lf 3195149) (lf 7231799294908138962958) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 837768490630152222) (lf 7231979464182001549372) (lf 1417261)) (node (lf 13893198019) (lf 8855446060660679245876) (lf 13893198019) (lf 13893198019)) (node (lf 128108474179749) (lf 9372063002007264231514) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10805715085) (lf 3293511) (lf 8559982887014198624278) (lf 10805715085)) (node (lf 16174686381) (lf 1144034160575987742) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 1144039658134208566) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 1022439170734014478) (lf 2056429) (lf 2056429))) (node (node (lf 120409073868947) (lf 3359103) (lf 7010510430214329516058) (lf 120409073868947)) (node (lf 105016045559963) (lf 8043735273822407524396) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297584074776) (lf 981901273039798348) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 974965) (lf 1022435873809694758) (lf 974965) (lf 974965))) (node (node (lf 88255274414894044227608580) (lf 963886877550231636) (lf 7969885240535582031904) (lf 88255274414894044227608580)) (node (lf 5570601027) (lf 9371873826633658515502) (lf 5570601027) (lf 5570601027)) (node (lf 69825364451415) (lf 1026933973060452430) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466033208) (lf 6125012663782550487052) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 9597722763) (lf 3522847) (lf 8191048001141289992206) (lf 9597722763)) (node (lf 130304007577741) (lf 139646432886814) (lf 7969930293024530235454) (lf 130304007577741)) (node (lf 100949364644900102929465414) (lf 927843783054671926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 135805324288167) (lf 9371981942711529554020) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14161207443) (lf 3178841) (lf 6936723451720333836310) (lf 14161207443)) (node (lf 11363716799950966136882) (lf 1144046255204073502) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5973385299) (lf 1080966172667117626) (lf 5973385299) (lf 5973385299)) (node (lf 7584194605) (lf 1022439171270885398) (lf 7584194605) (lf 7584194605))) (node (node (lf 499745) (lf 139646432690181) (lf 8191291202118238208026) (lf 499745)) (node (lf 8389107771) (lf 8855446056262632734764) (lf 8389107771) (lf 8389107771)) (node (lf 136904298930329) (lf 1008926169741606988) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023603) (lf 1022421581634715708) (lf 2023603) (lf 2023603))) (node (node (lf 88859811084653856798556166) (lf 119855089664005) (lf 6936804524210208047140) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 9371927869829187059758) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610245099727) (lf 981901275321548884) (lf 122610245099727) (lf 122610245099727)) (node (lf 136904835801273) (lf 7305631306099873546252) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1335431) (lf 17114783967) (lf 7969786150348663422988) (lf 1335431)) (node (lf 7046832169) (lf 136347764326407) (lf 7674701309857208188966) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 1008905279020384308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 12986944728738332016672) (lf 8265123247394833252438) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 43433863553039) (lf 3391797) (lf 8191183109130111352846) (lf 43433863553039)) (node (lf 97318524510351) (lf 139646433067038) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 113258019799094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528037642313) (lf 1022407284762116108) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118207768879251) (lf 3457383) (lf 7969840199041750106134) (lf 118207768879251)) (node (lf 31339772698647) (lf 9371756731943835041836) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 8265123232001670463546) (lf 122610110882003) (lf 122610110882003)) (node (lf 7449731119) (lf 1022408385615937568) (lf 7449731119) (lf 7449731119))) (node (node (lf 52231030431767) (lf 8321941509) (lf 7674638256163890004000) (lf 52231030431767)) (node (lf 69823216672799) (lf 954858784151748654) (lf 69823216672799) (lf 69823216672799)) (node (lf 794715) (lf 1117024657037197388) (lf 794715) (lf 794715)) (node (lf 16443547861) (lf 1022435876628267088) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1171591) (lf 3293443) (lf 8191237151226128269324) (lf 1171591)) (node (lf 3959775267) (lf 95661135872030) (lf 7674701315354766327856) (lf 3959775267)) (node (lf 14027399367) (lf 98964368621620) (lf 14027399367) (lf 14027399367)) (node (lf 1859779) (lf 8412724223781565628506) (lf 1859779) (lf 1859779))) (node (node (lf 3288473615) (lf 3522875) (lf 5903651740395191353366) (lf 3288473615)) (node (lf 62125695672337) (lf 116556554731550) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595473) (lf 1035947767908483126) (lf 132505178595473) (lf 132505178595473)) (node (lf 9150666052579047833768) (lf 1022405085873045518) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14563877015) (lf 3408249) (lf 6051252716781923729434) (lf 14563877015)) (node (lf 12416622745) (lf 981879282807177260) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 1144016568390221882) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175194345) (lf 1022418281489170468) (lf 16175194345) (lf 16175194345))) (node (node (lf 11208532131) (lf 126450682920965) (lf 8191201133424225517600) (lf 11208532131)) (node (lf 12685090977) (lf 981880382318805038) (lf 12685090977) (lf 12685090977)) (node (lf 1024077) (lf 8855401038958056620110) (lf 1024077) (lf 1024077)) (node (lf 16712130791) (lf 5903633720499123699724) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1646727) (lf 3211535) (lf 8191029986742780477454) (lf 1646727)) (node (lf 33538124849165) (lf 98964368424990) (lf 8560145037491505184828) (lf 33538124849165)) (node (lf 14698504331) (lf 8855464075059188760628) (lf 14698504331) (lf 14698504331)) (node (lf 9003056068993060733092) (lf 1026943868665102432) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14027071633) (lf 3457359) (lf 6789122477532624715798) (lf 14027071633)) (node (lf 1466419) (lf 123153624596510) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 131949717749814) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056431) (lf 1130488178931875862) (lf 2056431) (lf 2056431))) (node (node (lf 119859250946194) (lf 3473791) (lf 7010591495007622332442) (lf 119859250946194)) (node (lf 105015911211163) (lf 9150539918246993887276) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043093) (lf 1080980466318344268) (lf 136903762043093) (lf 136903762043093)) (node (lf 974931) (lf 1022420481317765168) (lf 974931) (lf 974931))) (node (node (lf 125906229436579) (lf 116556554731525) (lf 8191291205416773091360) (lf 125906229436579)) (node (lf 13624729795) (lf 8412670156396781273134) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451359) (lf 1117005965608026190) (lf 69825364451359) (lf 69825364451359)) (node (lf 136905775456473) (lf 7010456379322219577356) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 10403045515) (lf 3227941) (lf 6936696425724523053070) (lf 10403045515)) (node (lf 130304812884109) (lf 963872580610506782) (lf 8560262132181328658494) (lf 130304812884109)) (node (lf 114912858300615) (lf 102262903357494) (lf 114912858300615) (lf 114912858300615)) (node (lf 135805189808295) (lf 9372063007504822370404) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14295441555) (lf 3342681) (lf 8191102048734865047574) (lf 14295441555)) (node (lf 12416622771) (lf 783720896786710572) (lf 12416622771) (lf 12416622771)) (node (lf 14564368595) (lf 8043708259921224646714) (lf 14564368595) (lf 14564368595)) (node (lf 8389501005) (lf 1022407285701640218) (lf 8389501005) (lf 8389501005))) (node (node (lf 34636831121435) (lf 1080958477629521964) (lf 6789140497428692369440) (lf 34636831121435)) (node (lf 8389107757) (lf 9371972904725949218860) (lf 8389107757) (lf 8389107757)) (node (lf 9150562459341049888920) (lf 119855089664076) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1859795) (lf 1022439173821022268) (lf 1859795) (lf 1859795))) (node (node (lf 127005338443943) (lf 123153624596485) (lf 7674692301558441803812) (lf 127005338443943)) (node (lf 125358554259650) (lf 1008901982364893230) (lf 125358554259650) (lf 125358554259650)) (node (lf 1008928926708973774) (lf 9150593983432754987092) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 1007707) (lf 8560009903114404757516) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1597579) (lf 9408965512754617893054) (lf 7969822179145682452492) (lf 1597579)) (node (lf 12416524455) (lf 1144050653854679160) (lf 6936804530807277813808) (lf 12416524455)) (node (lf 1646665) (lf 7600896326860307644468) (lf 1646665) (lf 1646665)) (node (lf 15101321425) (lf 8412724221582542372950) (lf 15101321425) (lf 15101321425))) (node (node (lf 81605370723237347941498886) (lf 3473719) (lf 8191201123528620867598) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 1008919572671741982) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 1026937269984591926) (lf 62127843434573) (lf 62127843434573)) (node (lf 136904835916005) (lf 1022420478901846028) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117657945956486) (lf 3457387) (lf 7969849206241004863510) (lf 117657945956486)) (node (lf 93696104730988573316399126) (lf 94566321930284) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110881943) (lf 9371927876426256826426) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194287) (lf 1130506871300915232) (lf 16175194287) (lf 16175194287))) (node (node (lf 86441664369572614550765582) (lf 139646432886791) (lf 6936804522011184791584) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 1116988373153005614) (lf 17114325167) (lf 17114325167)) (node (lf 8389353549) (lf 1144050653250650188) (lf 8389353549) (lf 8389353549)) (node (lf 2023543) (lf 1044959922616074328) (lf 2023543) (lf 2023543)))) (node (node (node (lf 139271) (lf 3383707) (lf 5682272792713718054926) (lf 139271)) (node (lf 12550774955) (lf 954858784151683102) (lf 7969930285327948841008) (lf 12550774955)) (node (lf 14564270277) (lf 8855392017465150701620) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280644) (lf 9371954915616207143002) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5435957261) (lf 3178821) (lf 6789095455934860443670) (lf 5435957261)) (node (lf 97318524526761) (lf 1026938369496236062) (lf 97318524526761) (lf 97318524526761)) (node (lf 1008921229322158224) (lf 1026943867054456886) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 909411) (lf 1022413881966198798) (lf 909411) (lf 909411))) (node (node (lf 14563942553) (lf 3187075) (lf 7010483408616565243930) (lf 14563942553)) (node (lf 1116994424494424216) (lf 1116987273641558060) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777753) (lf 1008919572671742028) (lf 1777753) (lf 1777753)) (node (lf 132507057856721) (lf 1022439172210409508) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013854883) (lf 8322121733) (lf 7674701306558673305632) (lf 12013854883)) (node (lf 1548449) (lf 1080959575597350958) (lf 1548449) (lf 1548449)) (node (lf 53332690034719) (lf 8265123242996786741326) (lf 53332690034719) (lf 53332690034719)) (node (lf 16577781975) (lf 6789077436038792790028) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1384601) (lf 3211543) (lf 6493947546356924235790) (lf 1384601)) (node (lf 103915728511147) (lf 113254932594718) (lf 8191291220809935880252) (lf 103915728511147)) (node (lf 5436448781) (lf 1035926878664048692) (lf 5436448781) (lf 5436448781)) (node (lf 108203214782563847118798918) (lf 9371981940512506298464) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812127763) (lf 3244369) (lf 7305631311597431685142) (lf 1812127763)) (node (lf 12550840499) (lf 1117018059967332382) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 139646433460278) (lf 14295916691) (lf 14295916691)) (node (lf 1859755) (lf 1022408384944848918) (lf 1859755) (lf 1859755))) (node (node (lf 2214813709) (lf 113258757996574) (lf 8191201130125690634266) (lf 2214813709)) (node (lf 9224218816401005428890) (lf 963864886579478572) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622509721) (lf 981902372551442508) (lf 123709622509721) (lf 123709622509721)) (node (lf 111830139851395718072385586) (lf 1022435874480783408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810742502202319010) (lf 1026938371845161046) (lf 8560289137286418513952) (lf 810742502202319010)) (node (lf 55530236715075) (lf 9371900848231422787630) (lf 55530236715075) (lf 55530236715075)) (node (lf 69825364353055) (lf 8412679184486756958292) (lf 69825364353055) (lf 69825364353055)) (node (lf 16712114393) (lf 8559982881516640485388) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 13624369291) (lf 3227943) (lf 7969714093854136991758) (lf 13624369291)) (node (lf 8707709976289488486540) (lf 1080966172666970142) (lf 8560226106682844512324) (lf 8707709976289488486540)) (node (lf 131405666967751) (lf 117653516156982) (lf 131405666967751) (lf 131405666967751)) (node (lf 9076843046387410583718) (lf 1117019159747559526) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14228324498) (lf 3539291) (lf 7674638250666331865110) (lf 14228324498)) (node (lf 103916265447589) (lf 8043564137036567134252) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449557) (lf 927843786141843514) (lf 16443449557) (lf 16443449557)) (node (lf 16175177901) (lf 1022420479841370138) (lf 16175177901) (lf 16175177901))) (node (node (lf 52229017165847) (lf 95666571935790) (lf 7674584212968361459744) (lf 52229017165847)) (node (lf 103916399665325) (lf 9372026947921477763116) (lf 103916399665325) (lf 103916399665325)) (node (lf 6376087579) (lf 1080987063388209228) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 1022439173955239998) (lf 2007157) (lf 2007157))) (node (node (lf 1035920284480454790) (lf 125353386279012) (lf 7969849213937586257956) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 9150611976940543574062) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144036915530088654) (lf 8855464092651374805076) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 2056379) (lf 7305649320498383061004) (lf 2056379) (lf 2056379)))))) (node (node (node (node (node (lf 155659) (lf 69826438225983) (lf 7010510422517748121612) (lf 155659)) (node (lf 3288670247) (lf 126452159528965) (lf 6936804525309719674918) (lf 3288670247)) (node (lf 118210990497987) (lf 9371981913024715604014) (lf 118210990497987) (lf 118210990497987)) (node (lf 53332690018385) (lf 9150621005030519259220) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5167751181) (lf 3457327) (lf 7010510423617259749390) (lf 5167751181)) (node (lf 26941189316623) (lf 117653516156958) (lf 8191327255104513048646) (lf 26941189316623)) (node (lf 131406606491847) (lf 136347495530550) (lf 131406606491847) (lf 131406606491847)) (node (lf 57731273498697) (lf 1144050653250683000) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 30238650343447) (lf 3375461) (lf 7674674279463350894614) (lf 30238650343447)) (node (lf 12685058213) (lf 6862999537914772619308) (lf 12685058213) (lf 12685058213)) (node (lf 52232775721031) (lf 8855392020763685584954) (lf 52232775721031) (lf 52232775721031)) (node (lf 7584211023) (lf 1022425977399590938) (lf 7584211023) (lf 7584211023))) (node (node (lf 34636696870935) (lf 98965107212340) (lf 7674593220167616217120) (lf 34636696870935)) (node (lf 34638576148511) (lf 6862999539014284247086) (lf 34638576148511) (lf 34638576148511)) (node (lf 1126021967331868826) (lf 1080989262411497548) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389566565) (lf 1022435875822960708) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 106501) (lf 16712081633) (lf 8191201122429109239820) (lf 106501)) (node (lf 12416589993) (lf 94563100622878) (lf 7231970450385677025328) (lf 12416589993)) (node (lf 5436416069) (lf 9371783757939645825076) (lf 5436416069) (lf 5436416069)) (node (lf 15101272225) (lf 8486529212276024311894) (lf 15101272225) (lf 15101272225))) (node (node (lf 927820697673220230) (lf 3309881) (lf 8560145012202737745934) (lf 927820697673220230)) (node (lf 8781505959783715651726) (lf 963886874261880862) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901283135817486237712) (lf 981902372551442486) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789388489) (lf 1022435872064864268) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5972893719) (lf 3457393) (lf 8191246163922941165590) (lf 5972893719)) (node (lf 66524279136297) (lf 8855274919476792344620) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 1026922977944174650) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114718383) (lf 1022431475360464928) (lf 17114718383) (lf 17114718383))) (node (node (lf 6509830175) (lf 102262903357447) (lf 8191183119025716002848) (lf 6509830175)) (node (lf 1564861) (lf 8855274920576303972398) (lf 1564861) (lf 1564861)) (node (lf 794709) (lf 8855392031758801862734) (lf 794709) (lf 794709)) (node (lf 8523800679) (lf 6124958620587021942796) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 598033) (lf 3293449) (lf 6789077437138304417806) (lf 598033)) (node (lf 12550758563) (lf 95665833492510) (lf 8191210153817619808312) (lf 12550758563)) (node (lf 1663051) (lf 8265123228703135580212) (lf 1663051) (lf 1663051)) (node (lf 130307766132901) (lf 1080983765658763354) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10805715087) (lf 3162439) (lf 7674539171474529533974) (lf 10805715087)) (node (lf 16174686383) (lf 1026940568519524382) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1035953265466703926) (lf 1728595) (lf 1728595)) (node (lf 109412288176133264657432618) (lf 1022425976594284558) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6107389979) (lf 3441021) (lf 8191075029336124031002) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 9150512896649229615148) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769429) (lf 113258019799116) (lf 66526963769429) (lf 66526963769429)) (node (lf 132506789224625) (lf 1022421580158320678) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88253503491431971867082756) (lf 1080977169327194190) (lf 7969876233336327274528) (lf 88253503491431971867082756)) (node (lf 855787295642878112) (lf 8043708253324154880046) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332689936415) (lf 1008919574550937678) (lf 53332689936415) (lf 53332689936415)) (node (lf 66527500640313) (lf 8191029985643268849676) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1006739467) (lf 3408159) (lf 7305604285601620901902) (lf 1006739467)) (node (lf 97318390243469) (lf 125351036895262) (lf 8191237178713918963774) (lf 97318390243469)) (node (lf 44535523106831) (lf 9372062981116543303732) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407277777095) (lf 1144037459111149664) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1728659) (lf 3424599) (lf 6789140491931134230550) (lf 1728659)) (node (lf 837768498751226002) (lf 126452159528990) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569875) (lf 1008908577555447866) (lf 14698569875) (lf 14698569875)) (node (lf 7584194661) (lf 1022425977131155478) (lf 7584194661) (lf 7584194661))) (node (node (lf 499739) (lf 8321744901) (lf 8191210137324945391642) (lf 499739)) (node (lf 68723570860085) (lf 981879285088993324) (lf 68723570860085) (lf 68723570860085)) (node (lf 136903762026697) (lf 1117010363385823308) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056439) (lf 1022435875017654328) (lf 2056439) (lf 2056439))) (node (node (lf 1368103) (lf 1144031962157006934) (lf 7969786163542802956324) (lf 1368103)) (node (lf 97926681115943860034904068) (lf 8265123225404600696878) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202833862875) (lf 8486484175180238897236) (lf 140202833862875) (lf 140202833862875)) (node (lf 16712016089) (lf 6936696424625011425292) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544365527102) (lf 7010555458514021908492) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1144040758250029158) (lf 7010609516003201613862) (lf 3825541157)) (node (lf 127008023044291) (lf 9372062977818008420398) (lf 127008023044291) (lf 127008023044291)) (node (lf 6510288929) (lf 1117009264142909524) (lf 6510288929) (lf 6510288929))) (node (node (lf 11543879818) (lf 3244337) (lf 8191147080333092323342) (lf 11543879818)) (node (lf 91277957943850287122169894) (lf 131948912148510) (lf 8560289163674697580624) (lf 91277957943850287122169894)) (node (lf 8191291231262545068174) (lf 981897974504865846) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528037642341) (lf 1130488178260787212) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 84023517438318590189256710) (lf 3359079) (lf 7010609507207108591638) (lf 84023517438318590189256710)) (node (lf 34638441930791) (lf 8264952087519248678956) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151126) (lf 8265105217603160948794) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449927727) (lf 1130525562596212762) (lf 7449927727) (lf 7449927727))) (node (node (lf 52231030431771) (lf 113258757996598) (lf 6936768493214165762080) (lf 52231030431771)) (node (lf 69823216705567) (lf 9371756733043346669614) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510305365) (lf 1080990361923141708) (lf 6510305365) (lf 6510305365)) (node (lf 16712114405) (lf 1022435875957178438) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 188423) (lf 139654621692128) (lf 7674701295563557027852) (lf 188423)) (node (lf 3154485291) (lf 94566321848350) (lf 8191201142220318539824) (lf 3154485291)) (node (lf 7047094345) (lf 1008905279020564532) (lf 7047094345) (lf 7047094345)) (node (lf 843875) (lf 9372026971011221946454) (lf 843875) (lf 843875))) (node (node (lf 1187857) (lf 3440955) (lf 8191291195521168441358) (lf 1187857)) (node (lf 62125695688749) (lf 1035944469373550622) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595529) (lf 117656066375734) (lf 132505178595529) (lf 132505178595529)) (node (lf 9150666052579048063144) (lf 1130485979371716622) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1253527) (lf 3539315) (lf 8191327228716233981974) (lf 1253527)) (node (lf 11511308765289750265880) (lf 927836086473424940) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804116066455) (lf 9372026955618059157562) (lf 135804116066455) (lf 135804116066455)) (node (lf 13577312605488510992464) (lf 1044959918857977888) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15100813457) (lf 123151745384455) (lf 7305757417884556427296) (lf 15100813457)) (node (lf 1564849) (lf 927837185985052718) (lf 1564849) (lf 1564849)) (node (lf 8389304397) (lf 8265105228598277226574) (lf 8389304397) (lf 8389304397)) (node (lf 7986798647) (lf 7674485122781442850828) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1187975) (lf 3244301) (lf 7305586271203111387150) (lf 1187975)) (node (lf 33538393350181) (lf 98961147199518) (lf 7674701321951836094524) (lf 33538393350181)) (node (lf 14698537163) (lf 1008905280899776564) (lf 14698537163) (lf 14698537163)) (node (lf 130307497435301) (lf 1144034160576266330) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879456909) (lf 3342663) (lf 6051252714582900473878) (lf 11879456909)) (node (lf 16174686377) (lf 1026943867054456862) (lf 16174686377) (lf 16174686377)) (node (lf 5839151123) (lf 1117019159478976566) (lf 5839151123) (lf 5839151123)) (node (lf 1941707) (lf 1130525561790906382) (lf 1941707) (lf 1941707))) (node (node (lf 120409073868939) (lf 3383707) (lf 6936768489915630878746) (lf 120409073868939)) (node (lf 103916399648923) (lf 8265096202707324796972) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048137830297449857048) (lf 1008922871206674508) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 958547) (lf 1022439172344627238) (lf 958547) (lf 958547))) (node (node (lf 99517145063587) (lf 1026937272333533268) (lf 8191246169420499304480) (lf 99517145063587)) (node (lf 13356277955) (lf 7896161322331974303790) (lf 13356277955) (lf 13356277955)) (node (lf 52232909938719) (lf 1035941172315209806) (lf 52232909938719) (lf 52232909938719)) (node (lf 16712130793) (lf 6493947545257412608012) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 10403029131) (lf 3244321) (lf 8559982882616152113166) (lf 10403029131)) (node (lf 103915460010125) (lf 102259682131998) (lf 8191291221909447508030) (lf 103915460010125)) (node (lf 100949364644900102929465358) (lf 981886979388424246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 128108608413863) (lf 1080989263216902244) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013756563) (lf 3227993) (lf 7010510428015306260502) (lf 12013756563)) (node (lf 11363716797751741530148) (lf 136347764326430) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48933972369477) (lf 1116994970222952506) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389501029) (lf 1044959918186889238) (lf 8389501029) (lf 8389501029))) (node (node (lf 499725) (lf 139647037456414) (lf 8560226083593100328986) (lf 499725)) (node (lf 4094074925) (lf 1008900882853265452) (lf 4094074925) (lf 4094074925)) (node (lf 9150593986187843240136) (lf 1026940568519524428) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2056419) (lf 1130507972691607612) (lf 2056419) (lf 2056419))) (node (node (lf 88859811120682653817520134) (lf 119855089664007) (lf 7010591500505180471332) (lf 88859811120682653817520134)) (node (lf 116561655931074) (lf 8486511175887282241582) (lf 116561655931074) (lf 116561655931074)) (node (lf 140202699612375) (lf 8412724220483030745172) (lf 140202699612375) (lf 140202699612375)) (node (lf 9187586568371679461560) (lf 7674566187574735667212) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1597575) (lf 17114783935) (lf 8191147079233580695564) (lf 1597575)) (node (lf 7046897705) (lf 136348502556792) (lf 8191210143922015158310) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 98964368441396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025179345) (lf 8855419057754612645974) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 43433863667727) (lf 3424565) (lf 7010609502809062080526) (lf 43433863667727)) (node (lf 105015240155303) (lf 954876376337989662) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092016033906830) (lf 1144027563506122806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 108807751456828358694338600) (lf 1022408384273760268) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 83573018345606) (lf 3178857) (lf 8191201127926667378710) (lf 83573018345606)) (node (lf 34638307581975) (lf 837764092583657516) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 8855419042361449857082) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175194343) (lf 1022413883174158368) (lf 16175194343) (lf 16175194343))) (node (node (lf 52231030431759) (lf 8321941511) (lf 7969786161343779700768) (lf 52231030431759)) (node (lf 69823216607263) (lf 963865983540707374) (lf 69823216607263) (lf 69823216607263)) (node (lf 6107603021) (lf 131949717749836) (lf 6107603021) (lf 6107603021)) (node (lf 16443547829) (lf 1022439175163199568) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1237127) (lf 3326211) (lf 7969930265536739541004) (lf 1237127)) (node (lf 3959775243) (lf 837765192095219742) (lf 7969849220534656024624) (lf 3959775243)) (node (lf 14564270279) (lf 8265069185507607035956) (lf 14564270279) (lf 14564270279)) (node (lf 1859747) (lf 8486511200076538052698) (lf 1859747) (lf 1859747))) (node (node (lf 5435957263) (lf 3195197) (lf 6051225692985136201750) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 1144030862041055262) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353737) (lf 1080983764853276726) (lf 132506252353737) (lf 132506252353737)) (node (lf 9150666052578913616040) (lf 1130491476929937422) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1319065) (lf 3424633) (lf 6493974574551758274586) (lf 1319065)) (node (lf 16711622837) (lf 1008900880974053420) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 954876376337989708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175194321) (lf 1022420480512458788) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476967587) (lf 126452897726540) (lf 8560136014899087638560) (lf 11476967587)) (node (lf 1548473) (lf 1008901980485681198) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 9150548944137946316878) (lf 1826911) (lf 1826911)) (node (lf 16712130775) (lf 6051207673089068548108) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1253521) (lf 3244303) (lf 8559964868217642598414) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 1144013269854748702) (lf 7674728343549600366652) (lf 90673421238059478307651620)) (node (lf 981897982089117834) (lf 1026919679409291316) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9003074083391570215076) (lf 9371972933313251541088) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14027202705) (lf 3490127) (lf 6936696430122569564182) (lf 14027202705)) (node (lf 3691421747) (lf 1144037459110920222) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1144046255204073526) (lf 14430150867) (lf 14430150867)) (node (lf 1958091) (lf 1022405086409916438) (lf 1958091) (lf 1958091))) (node (node (lf 119859250946186) (lf 3506559) (lf 7010609509406131847194) (lf 119859250946186)) (node (lf 9224227824150620029098) (lf 954857687324721196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311441764505) (lf 1117009263874179148) (lf 119311441764505) (lf 119311441764505)) (node (lf 974899) (lf 1130506872374657072) (lf 974899) (lf 974899))) (node (node (lf 99517413531813) (lf 116556554731527) (lf 8560226086891635212320) (lf 99517413531813)) (node (lf 14161600707) (lf 8855392014166615818286) (lf 14161600707) (lf 14161600707)) (node (lf 69825364418639) (lf 1144027563506499662) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905775456441) (lf 7674539165976971395084) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11476787339) (lf 3309861) (lf 7010483402019495477262) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 981886979388424222) (lf 8560289153779092930622) (lf 6936768500368374268044)) (node (lf 122609573945547) (lf 1144016568389681206) (lf 122609573945547) (lf 122609573945547)) (node (lf 9076870068535266394310) (lf 1144039658134405220) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14295670931) (lf 3359067) (lf 6789194535126662774806) (lf 14295670931)) (node (lf 103915996995749) (lf 6862972516317008347180) (lf 103915996995749) (lf 103915996995749)) (node (lf 14295916741) (lf 8265069188806141919290) (lf 14295916741) (lf 14295916741)) (node (lf 8389500973) (lf 1022408385213284378) (lf 8389500973) (lf 8389500973))) (node (node (lf 52229017165851) (lf 94566321848325) (lf 6936714450018637217824) (lf 52229017165851)) (node (lf 11658900734477227950124) (lf 1035922480617537580) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9150593986187843141784) (lf 1144034160575987788) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1859763) (lf 1044959920737026108) (lf 1859763) (lf 1859763))) (node (node (lf 127005338427555) (lf 123153624596487) (lf 7969840206738331500580) (lf 127005338427555)) (node (lf 125358554284229) (lf 9371954891426951331886) (lf 125358554284229) (lf 125358554284229)) (node (lf 1144037465621479638) (lf 1008922873085821012) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1007675) (lf 6493992581253686394892) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1335443) (lf 2089209) (lf 7010609501709550452748) (lf 1335443)) (node (lf 15637749927) (lf 139647037456508) (lf 7010591507102250238000) (lf 15637749927)) (node (lf 4899528773) (lf 8043618184630142189620) (lf 4899528773) (lf 4899528773)) (node (lf 123710025113761) (lf 8486511197877514797142) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 96216999387275) (lf 3522871) (lf 7231979438893234110478) (lf 96216999387275)) (node (lf 105015105872015) (lf 1080977167783411742) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192783) (lf 1080980466318344246) (lf 62128917192783) (lf 62128917192783)) (node (lf 128108608659625) (lf 1022421578413490188) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117657878806662) (lf 3285391) (lf 8191210135125922136086) (lf 117657878806662)) (node (lf 1515577) (lf 1144008871808253996) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 8412724206189379584058) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114718439) (lf 1022421579755667488) (lf 17114718439) (lf 17114718439))) (node (node (lf 86441664369572064459407374) (lf 139647037456438) (lf 7010591498306157215776) (lf 86441664369572064459407374)) (node (lf 140200551866543) (lf 95665833558062) (lf 140200551866543) (lf 140200551866543)) (node (lf 745549) (lf 139646433460300) (lf 745549) (lf 745549)) (node (lf 8523817079) (lf 1044959923018727518) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 598023) (lf 3178761) (lf 5903633721598635327502) (lf 598023)) (node (lf 11611234443) (lf 981880382318559262) (lf 8191291214212866113584) (lf 11611234443)) (node (lf 15638012101) (lf 954862085371232308) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280612) (lf 8486529214475047567450) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288604689) (lf 3195205) (lf 6936669408524805292054) (lf 3288604689)) (node (lf 11879702701) (lf 1080981565829988382) (lf 11879702701) (lf 11879702701)) (node (lf 1080978823360086160) (lf 1035951066443415606) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 909387) (lf 1022418280012775438) (lf 909387) (lf 909387))) (node (node (lf 14564139161) (lf 3219847) (lf 7231844337501482516506) (lf 14564139161)) (node (lf 1531963) (lf 94566322110508) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 1026933971449659468) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175177937) (lf 1044959919126413348) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013887651) (lf 9060712524) (lf 7969849211738563002400) (lf 12013887651)) (node (lf 12416589985) (lf 1116988373153185838) (lf 12416589985) (lf 12416589985)) (node (lf 53332690001999) (lf 981897976786665550) (lf 53332690001999) (lf 53332690001999)) (node (lf 1144050661371723990) (lf 6936651388628737638412) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1646745) (lf 3227927) (lf 6789095451536813932558) (lf 1646745)) (node (lf 103915460059301) (lf 116553870131230) (lf 8560226102284798001212) (lf 103915460059301)) (node (lf 5167947789) (lf 9371981916323250487348) (lf 5167947789) (lf 5167947789)) (node (lf 108203214782563847118798886) (lf 1080987064193646688) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5570224147) (lf 3293521) (lf 7674566193072293806102) (lf 5570224147)) (node (lf 12148170915) (lf 125352647884830) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 927843783054819386) (lf 14698602707) (lf 14698602707)) (node (lf 2056363) (lf 1022418280549646358) (lf 2056363) (lf 2056363))) (node (node (lf 4093911067) (lf 117656804573214) (lf 7231979445490303877146) (lf 4093911067)) (node (lf 9224227823600260169882) (lf 9371909854331165917228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136903762043081) (lf 1008923970718318668) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023669) (lf 1044959919931719728) (lf 2023669) (lf 2023669))) (node (node (lf 1026915284316102818) (lf 1035945571099918422) (lf 6789149506826970382372) (lf 1026915284316102818)) (node (lf 55531042054213) (lf 8265105211006091182126) (lf 55531042054213) (lf 55531042054213)) (node (lf 105784551419033653416149022) (lf 8855401042256591503444) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16712114361) (lf 6051252709085342334988) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 7453250302387237781643) (lf 3260711) (lf 8191075022739054264334) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 102262903357470) (lf 8560262135479863541828) (lf 8707709974640019669132)) (node (lf 114912858267791) (lf 119852807847990) (lf 114912858267791) (lf 114912858267791)) (node (lf 9076870067985174806694) (lf 9372063008604333998182) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 116560313385106) (lf 3277151) (lf 8191147084731138834454) (lf 116560313385106)) (node (lf 12685090997) (lf 8264925065921484406828) (lf 12685090997) (lf 12685090997)) (node (lf 16443416773) (lf 9371873833230728282170) (lf 16443416773) (lf 16443416773)) (node (lf 15906676909) (lf 1130506870898262042) (lf 15906676909) (lf 15906676909))) (node (node (lf 34636831121423) (lf 927837189810274350) (lf 7969732118148251156512) (lf 34636831121423)) (node (lf 12685058221) (lf 1116987273910353964) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825607806998102042) (lf 1117015860944044108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389599349) (lf 1130525565012131902) (lf 8389599349) (lf 8389599349))) (node (node (lf 1035923583082487942) (lf 1144039658134208517) (lf 8560226089090658467876) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 1026916380874407982) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 9150611997831264501844) (lf 1843297) (lf 1843297)) (node (lf 8389566525) (lf 7674584201973245181964) (lf 8389566525) (lf 8389566525)))))))
set_option maxRecDepth 524288 in
private def p36712 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244e38b867891a7244c49c88d2921b24a44864ed98e161972421c9311086013276ac4a91d9f4ef40264eb3809a4f0c0e34eaf9daa3b3c759852b02e23aba76ac17902e63b542958f0e9d6f3cb47798eb70a56061476c53e591da216e49e885a8adb15b4031492b928a24ac3ae53e388ce4f8628589c2a79f4f3c42f53df962a0d9c59653db8b264f6a9eecde30b5e35b29edc59d0b32353a2c8d3db0b2236042cb8df68b23163c2c88d58a7b738ec6ba85a31bd94f6609a8116a7af228c44744b98972018a9eac39317554f1e63a93c719b9226e49c889aa7a71e2c9e8c939125b24b43ae489592a20bac4a2889491df24c44774853927a214a9e7c93110dd4f3648a88b0a7970e1466e484d927e21329e4c389278f0e345cf53c581aa018a9e1c87310814f062a78845809a211447853bda77a210a9dfc8ef277b24c446e4875926221d29ddc0cb00c5055e09f806282ab055c00c8154a7730b441678062a76f0b049dac71d054d23f61a388fd0afd4ece10681c6a7631fec392844f103a1dac2c253af87ae0f3c28048fd916a22ec47e53ad8fee0e249b653978f624e5a473c93911cd4eae48288d6a75322ec45a53a7857e0a8a9d2c2bf054d24564948914a64b1fdc1c49324a7471fdc16d8387068525364a688ab10171fcc405875706854e869608940a73f4d1437153498ffa0e7c39386e30b061154229934906bd4e763d3870b10114e6e06480a6a6930b8c9a453998db61dd42c5539782160c729cac3fd0cb94e4e21f8062a52b1ff4949835d252a0b8c1729350a723211402652938ffa1b8412382492525228e49888a2a71f23cc453c901114d4e36266850ea6f315449bc538b8cde1aca48ec70510111b1e48e86c6a7131bf49c3c44f26bd4e1638e82a2a69b1ff43bc82e305ca4d342c6538389ca00929c0c7fd0b0e1de41af494389b2161241cc83912854dfe24e8732907b20f44a08802a6fb1ff4121839906b54dee12186e2a6bb4d74473537989ae14d247bc94f11ed4afe3fe814f08aa4afc9bb480f8fe6203a9bbc7fd0492053c1ae537580b6017c0d853738e22203a9b8c71b25e94dbe04b90a4a6db1eac4065311809a4c44198536b81d2054a9b4c0e9023d4d9e29f850e8ae7058c819456f8ade017c2b9536589b6137401250ef82160e440f490eea6c71ff49b14c338b6a30ca9b1c39b103914e604984928a6714e43b58532a6c31c4c3f987ab0726202a9afc71b0dc54d7649c8952a6b711442268024a643113c99053598fe61e9c385880a8cc718bc33153578c661c8420887bd0cfd4d5610f82190ca54a76319863703f5246e41e891b0d8d23ee3188765253a0ed410f8652907720ec47d5353928a23e29a8c45526994d3e03e814d269b114c012534b8042054a9a4c2e500494d1e9978952a68b18d431b8024a6871ea42eb880891a324a4468534192862514491533f842e08448f7533da532248299dc6ed265a1cc4442894f12414ce638293378fe6202a99ac243054d4cce31886ff25e94cc698d894ca65f24e4489532d845e0abc147532b89321cca994c811264f4c64147532585b60d0a991c23305b60d2a990c4df0b0920263f98808a63f137c29d531d815a02ac03a80c70192464487d817122a1245e4638916a637253c4a048879252221a98cc8871252255208cc0ad0156006402b8118a62f07e439181fca62b00e40fc872307694c4e197804d26232294422c91f10894c3e1e78414a61b08640da81e0a61709a4045530989be161a983c0e701ca1dea982c2dd06ad4c0e3c8879302054c0621a847d097d47363b687790a61145628a851b0ef5472e8e591cd0842474a97fd2ff23b610bc8e952ff886210b48eb51cb884610b48e552fd8272018a972c66f08724b92339c6330ce61b8a97dc1b503bd4be68dd842523854bde97a86e30ff6056a97ac7fd047a1b8a972c03925c94bce07180faa5e3084c19552ef82a2054c1aa92ed8b061b8a975c0e325d304e407d52e780b6016402792e583fa008c20b52e38a5214943bd52e1886a11ec26152df8c324b763a184c4a5b700ec21c8062a5b303c407e92d789b2054a96ac6330ff21ee43bd52d381c60c0407d4873927e21ca1dac21925a50eae1d583bf076a4892969c039036a07f214bc29725a300e410d81fe918f24f446352cf8696067c456c8ad128a219a966c38b012e066a965c7f30f560e5440852c981c20402963c4d9256b1fec2f292b4a5731fcc1c792b9255e2042962c0570ae14b0e3948496a583253c45544c18fe60b6c3d5834b255e202a25dc4bb00b6130295fc7790b194a46948858ca57b1ff411e837b06b54aee3f9838d0e2608cc40792af068d1946318865084af070c1568256a5731fcc1c7814306d208c41a352b782160662954c7fb25514ad62278584a5671fec26f85ed089e1632958c7890dee0dc440152ab8fe64ac2951c7f3255620f44a092a3115a20e44a892b1901a203c3a686b910054a8e1a2875125454abe4a892ad928a22b2955c7f3115625341a2875710194aa626f844f0bda1612953c2d906854a962d58d8ea5470d1c35d8802a54310fc35a43a984f20ea4185529f8efe1bd4401529d85c607f294dc3cf08661e3c3c883f2a533253c4a652979076255a94ac58b0ef20d72949c58b2523139427380248d5f16fc22483fd08d91ab635680610d5d) (ReplayFast.packedGroup 6 0xfc2a43c057098952160a18344a9070d340aa5429a8522072a40c3bb054551fe8978179216151f613886e2a8f704c408b5479873a2072a3bc1db0dfe195aa3ac0570af151ce1cd9464990b33542da8c84a8e308c41a3546f8e521b8aa36c23d06ad51ae35d834aa8d30b743bd44a79d9e129aa33c0770159519611e945aa8c7091ca30c24926c9517e038808aa8bb074413c544b8f6a512aa2dc37926090f4e1e983eea8b30e64a12535da6ba143aa2bc68107f219daa25c69d26ab19dc33e86c90e464d54a2581f8a8ab1a0429e87c8a8a713642805451a662200aa27c1b903b9513638086e2a89706d43295449879e104aa23c80327420d12a22c71f0f7210dc2228676a8871c7c3dc867f0cee087c35b544189ae1402a1fc21f03f150f61f188c5009950ee3e49439919624caa1bc31f061550d603a80a4a86703a4a18c133022d50be0108414a85b08ac358542b84561ad2a14c6d906b5509e4488840a84b090c1ab542385b20d12a10c0750159507e98380faa83b210444882b8a837076c18554198f2a1942a0bc0752735505603a80a6a8270b1416180628d5f126c3575403889e16129fcc0cb01554fd606a81b0a77b14642bb53b384521ac29cac2cb0592018a9b6c0e9022d4d263c185470f914cee420889105754cb62f1932989be1612991c23306954c6e11486b4a5bf0324055448f8dae123a96cc3cf082d4b3e0949312a52f15043e4529184864d2247ec7f711f949563f993289db31fdc9674079806a01e275bc63127f13abe7578eb6929f0abc99d49458ff64a4249fc391280524f63d693949273110496f44c187121302357c70d0d5d24de317929692631fec9fa492f8ffa4ef2494c7f724a9249e3178ed8923f1bf498d491980524eca47dc03911f5243e384932c823300dc08c490b870a4c8a484c7f326d9241603792d88cc318bc33043478fee0d1a31ec62d0c791976317865c839300a40e441cb8052072a0e3c029038d0f8e01583e287cb00ac1f24089804e0222088c02f0221043e017810e822700bc089410d805e043204cc02d01310276016809c813700b404d41ed806207b20f7c03103dd07ae01881ea87cf00ac1f341cd805207320f8c03103e110060198400880700cc20143ff80660ffa202c033080920363f9880c8cbf18bc32f4901928a2422465c94f121d21fe48f887e90b3247c42c48c1923e232a45dc931118121f6498887c90bf24c442f489f9176227a436c8bb10d921ae482886a8d8f24a436348f59252249a471c939126d225e49c8896917324e448544d591721352462c8b91189238645c88f4919f22e447048bf9172233a45bc901123122464808890910324044404877920221da419c93f106521e649f88be909324fc45b4831927a20c2423c93d10f11d76497875c89ab238c26a404d90920132420c847009920fe420804c906f20fc026400f906e003a41ac835001d20ce419800ea6e717541c78149068a1d6c3f983470d8a1d5c36087f512a223e64a288f90afd4a7e3f9937286871fdc1a1434b8fee0d2a1a2c7f706890d263fb834890231fc494f47f58fe620422bfc7f50afd18fe316863e8c8318b432046438c5a190aa04c03b2811501e01a94068adb18d42b653d9806e4f629cdc0352735244e3198912a6431fec99053b784724eda9d8c5f127614c5610c9314a62f00e498b530b819e4c2a9aac63126a94c3e01d930ea6d300dc9b453438e224d0a984c7fb26114c163fe9304a5f7086497d52e5843e4b92969c13925a507e601c81f883f700e40fd41fd807207f2100c0390401105e01d8416883700ec20d441580761052209c03b0825106601d8418903b1fe440e41ff807207fa2c4c7fb0b11161e3fd858686bf1ff41af458d8ff616322c2c7fb0b09162e3fd858a92871fec4a141c18c6e07021ecc63507b102a601a80a8815b00d4056467f8c6619fa08dc0370235047e01b811e823b00dc08e40ab806a02aa052c0350149029e01a80a6822f00dc08b46538c62194a32ac6310ca919f6319867c8cf718cc33d46798c6619e233bc6330ced0d5e3fe835686b31ff41ac435b8ffa0d6a1aec7fd06b94ac63f892b08caf18c432b4479806a11e29ccc7fb27314a7601c929c906320c40075411850e28d203cc0a500ee01e4371540f8dba0924123877b281b13842718024a817480c90e831521f14a5e385865e91af1fcc388846f10224a5c46b4479819611e4a03540988ea0f5420a540780f2029aa02c03500720a92a01c7130bba025c965931905255006a0085d70bba2b02a00caa30bb636e29ffd3fd0b9216ec56553fd9c76175456a53fb807614ca9fcc6370dba078413d53f78892126c237456d886e10f41ec456b8ad615b29e1d3c31ab2166c6ba53f58f2213643bd53f3a14a49bc2339268a27f46ec83b8467237941e683c90db030a44fa9f8c0110026054a9e1c5b10b3e37b245ac8b511764f0a41ec7f110794fbe94c8906a7db18bc38787af03d2197a98dc2cd050125363f8894ca54f1e1c37788038fe2200a441c9291105495611992a684bb0974371494d90064c6c4a6524da49a495246ac92911a9493631d924c91571734404483d907a22aa9f5c5170ef54fa60f382a2a7cf1fdc119838506854f0e4ac9358925b221c45844c79272131c4964885929e221279bc1c51e6d4ef614a829b06bd)) (q (ReplayFast.packedGroup 6 0x3bc3bd484b8ef614be0dc81e0807f00fc43843dd85f603ea184c225003e4c1c18481cd8c960782034c7d50a3e15d2025c21903f1010632686b6807f00fc8bc80f5055a4b4c9798307078d00fe0df91bf01ea011c20e8f1f1e42094447f852f2372107c21391bb237a00fc0208165227a038c07e84f509fa117c0b780892356019c17c90770ef611fc335851f0831010607a92f310e100fe29791b911fe09440e6954f043e46140d9804b109e212c43a891903920ba41ee80f5008200fc07d92f301b620c4034913caa9f06fc8df80f5083a4b6c03191bb0026107c8dc941189f603f25f9c01707dd23fe0df91bf238610ac8dc84fb2a9d18e63118578839b10740e691c325f210ac2ef91b8839b016429791b9084e46f4065907704a2019c47f841f237606fc8df80f5008e012c20e8f1f1e4213d427e816f08be05948d58089227a213c979887505d20be40e6877b0c721f5433586b291ff03d407e80e310e3059489e45df879e149c1f7454581c603f2297c41d0a4e0fbc01080f501f9149e0df84fb237d06fe024804700961074218842d084610a48e191bd237646e41e781bf21b214bc06580d101ae41dc7f4919100ce0fc429386390c9a118c23d91792382094428481930136215c42f8875021e00340e4452f837e10a48dc8423237600ec21691bd0862470c07a841d2726087c8c290d90456467c18a822923220f3c1f8955908f611fc23e91c120ee0aa40c994108a4f10c48e184292372108c8dd83cf083a0fc432691790c7210b48de804b082a556432c866f01a2035c8c28fe9232206cc1438870837f10b48de8423237610a48dc841d0a8a4c3c23f907708fa118c96c852f0a4e140ca0483cf2aae4704300803b0862470c0238f1f1e420fbc1f887950c8a1dec37180e1037e0094032807b227a15f40c685df0136216642c88fe8a8b107421691bd084646ec21491b9079e00ec21891c301ea012c32c866f230a15143a18bf32aaa032c06880d707e241dc7f491910c7219341439179036621c612881ed10e20722aaac41d085a12fc8de4bf389660fc434f93928a8b108c8dd84312386107421691bd085246e41e7955723821804aaf9555085a46f421191bb08fe41dc2088431238619bc8c28667085246e41e7841d01ae464415483f1050e1a745ef854517e5557e21191bb0862470c3358667083a10b48de842923720f3caab881d0cde46148e0803b01ea557c06580d720ee0aa48c8828717922fdc2ee8a40aabf4e4c35184c2aaaf11ec295841281eb04ec8df842d237a107407a84312386015c96e5555aaaa1312aa0c06f011903d609d91bf085246e421191bb079e10741f89557027646fc21491b901ea108c8dd83cf085a46f421891c300ae107478f8f210c8a556423e8475258e1b8caad95412abb202c89e555b80f6054aaacc4150d3612faaabc13b237e10a48dc842323760f3c20e83ee90e3211c43855558d360fc2aa9c315036607baaa8c3cf25b21a741f9554f883a470c97c842b2a9521564268854aa9b1bfc37182610ca5552e8dc83cf07dd55263a184c2aa8f019c04e4649a37a109c8dc44f98c9213e41f9480b82ca3fa23acc06d018a029a363c7f70ea61b1c458895510151d4e3a987592a8b4cdcaa1d2af06855506038953f81a20232a9ec22103c1545e9ad9516aa7705e4091953301ba215c42f810eaa73137c29a553791c61f2a3abc757068554d605a80b3232954ce035809aaa63030405b9070aa5f10b47cc552d9f1e3d3432d8f9c9ccb39943428e56924f1e9c9ac9347124d54ae3b687790a694b6621992d8aa5306cc0e3552784ce077a49fc1e9127d549609d8102aa47119c289552185ca0d72a8fc1fd054954760668090aa3704c408e5519818e02aaa8bc7210dc554560378152aa2701d40a95511818a0242a87c18520ed54361af82e5023d542e24d8d64aa1308449c854c38992530aa83c24306bd54163cf880caa0703c4274801d02a50b5616a835caa0303a408d54ff85ae0c62a7ec22f295553ee67c849b19d953e63cc877aa9ef015c07e52558e264952a7ac7210f7a104433b54f3888a1adaa78c1c50f1618faa77c395121153b6362834aa9d70e5c40654e9872e1c4c40754e78fb619daa72c37b28d9538e3d093d0a9c308e413e54df84720a9aa5cc6f529715376393839f103930e6618849b1871503e16e940f2609536e225871508e553661a7877aa6df50849b754d783d24e5aa6ad35b0dc5534e44788a30661506e3cb941a91bf224446f54d18f7a1deaa67c7970ca153363c7944aa99701b401254798e4e51e2a64c7b50cfd1ebe38587af12a64b2aa63c713180552b61cc94aca98b1c4496554c3821653062a0850ea97f0e44a5554bd825e045aa5dc1db0ca552e637b8b3aa96f4d1c9f647af8c5e1ebc9e854b585ba0d62a59c3871a5d52c6124835aa95f1a0433c54ad8486516aa55c0970e2a0a42a54c17102ea4472a53c10b0a864472a52c11f26d203ac1ac54a385b64e5aa50c0970e2a4fdaa4fc10b0f624d9e2649366a93b1b8413e538d82161ec49c6549b8896025c38a846ea9330b6c1a25497826a0472a4ac391070e2e9aa49d49318c20d94696549386e60db46115491843a07faa47c05900ba06c2a46d48d06e60dbc5bd548d98c20dd4588539f829e05341aa939ea917016c1f854898866) (q (ReplayFast.packedGroup 6 0x5766197938f0a95575e36486d1054d575637f8650aba7038407d55d1886e15d29c5c21f271519d633a81fcab9f113c249486f90de06b2ae6c21d03f9572e070811eab9306d40ee55c7819e022aae2c28d2405570e80283171f7d5706171824706ad56fe33f943f0ced56f632b82250ca156ee0a794b0ab7304ec97955718f0255c2a73c7b529ce1dea8fcd02723f2094491755b78e920f1aadac0c7286928ee51d85dd0b8a290251dca3b0b922f229c1c6e1048e4e0c2c2534d8ef24d32ad9c6e1048e09244a255b18f564cdaad7c6ef0d0a2efaad6c6330f7a53e626b94f8ab575144404493d8c5e24f2ad4c19120e9569e3bc858125260d7aad2c65d0f920fe429e8530ab471044a7a95970a7619fc9ec821f003e07e2ad0c5ef1039567e08590e2ab3b0d741d3835eab37015c08b53638e4a4d8a9a6c58d08aa4d32accc1d1175d565e20887bd0a6122ae3d488aaab2b160494a55938dfe09f2ac8c68f0f91563e037835aab1b254c47187c8ab174ea44ac9336ab13178c984556faade1f22ac3c7c928721972ac2d3370d820d0aac1c89705d956063e5957f91c62492abec7bd0ced55ee21f83f0aaf31a743f7556b87fa4d0c2eb895511aa11b2a30c5f1097550de156873097771c143cf868f254a4cda5c5c1db171309e413f82cb01192bf63bc955128c20d721d4c5ad07524a9c1b0837506e60db42d985a10b6a2ec45d18bbb0f0e1ba4382868f17121e7c5c58afd05ba1e64a728bbf07064cda5c4d43717114ade1ca92b6a86f13643cf82dd0f322efc99b8809070616dc98286e10b092efe4aa8953121a238c31f87cb038650da1d4c3a9177e0db4ab3c5b5174544463b6830a977f16b437488030b6a1dfc5ddcbb710562efa4bed56b12a90ea637483a906c2200c2da878906f22e221d4c5ad0dd216cc2d085b50752200c3be877f0f122e245dc897d17612ebe16e956692fb18c416e8bb712fa2ed45df92c709b24a540a6856512622ebc51c85010f6e1ed41f69449297a2e4c5d98bbb02160ff488843a98b6a0dd41b98b8907522ee2abbc86b0331559e185813901f90ea63cb82dd15f2559ca72823d0dfe0ea2abac1db0dfe09e2ab9c901124554dea9b8952aae31a3c31e556f920224d2ab6c6830c7955ae47a8730aad31dac3f755679772076c57c55658f120d9c4015563a67a2022ab0c44f128552ee37f94baa81f1ff4a0752a5a67a1cba5b0d2a51cb1163e5b0858f169a164c5ab458f8b1e16945b34b61969e2d842cc8b6e8fc3035431281b08fab1f843ea877aaabf4c1caa740ed81da03ac3bd555980da03140465557848207de0fb95558e460a8aaa5d54b106d532635894c90d6d5546171824706b9553e09b80fcaa9b196c0f6554b908e07ac14180a4a643009c05e88368cd719ac28f8416a5f31e5c32b52dd917e21928ddc3cb07c5125602b808c891f123c24a4bf38e3e207249cc6b511ff01742bb47ed81ae131234fc0570aed192606884c28bbf0434006c00d03d515ae3f686b48a4f03a49ec4517884a210a23ec6cf0dc209e20dfc333078d03d61078029005e04949c8403f883a06fc8df803f232203d406b91bd0842109c8dd91b9079e01a207ac0f5237210ac8e1803f2322109c8de8747037e46fc20e83f78c46131207ac03f232203d41fb91bd084210bc8dd91c304524b6a1fbc03f232206fc8df80f5083a0fdc114874725b6018c8dd847d098a154430b851688fb10745f943f7a5f210742ef406989f60fba01fc069237610848de803f1fd2034447f81bf237e24e423e8069237610848de803f1fd2107c8dc80d111fe06fc8df80f5083a13ec1fb4517a38200dc01a90d920ee14340c9895e87ef0fdc1f785710aea005c355856a88fb01a48dd8421237a00fc7f4841f2372034447f81bf237e03d420e847d006e4e4c28b83f70d5618e228bc0692376107c29391b888fb01a48dd8421237a00fc7f480d111fe06fc8df841d08fa154496e447d883a06fc8df803f1fd223fc03491bb083e46e421091bd08fa03d431c447d8faa15541e9853a80d300fc7f4841d08fa01a406891bd084e552a034c1bf237e1a7c29090d90a2e1464324841d01ea00fc7f488ff08fa01a41568f1f1e424b6c10f822b230a467c18a954d237a109c8dc83cf09f24c3c3bd93212aa2553c1e35551a1b2470489e857d0312298aaa7c0ef00de0d3c0ac554d81ea06fc8df841d08fa18e401f8fe911fe06fc3f391be8d3f11f401f8fe911fe06fc8df80f5083a1f9c2ba464988fa00fc7f488ff037e46fc07a841d0c9215d4aa886a523724b6c21380d12379192601f8fe908fa192447f866f0cce107407a81bf237e14642908411081e553496d869f07e646e421386232379553686c91c1230a0ab406880c5237a41dc154828708d2064c51d464991fe06fc8df80f5083a15e42b8869d0d4a103c96d83f301a2192248ccac50b3e2a2a23ec47d237a06fc8df842709f646e2351c6230aed11f607a803f1fd223fc06892db037e46fc20e847d097e12f43518551083111f601f8fe911fe03d406892db043e461415681bf237e11ec23e847508fe0aa483b828709ea1614aa09077238244f40c6857d147d23fe0df91bf083a3c7c79091c325f210bc21591bd237203441e783f107de1e5447f847d08ea553404848ff879e0fbca248551097921c632683f0909f) (ReplayFast.packedGroup 6 0x231c42d9669030a4224b5080a708c61012b49c0e121f2049c20e805b005e0c2400c968fa6425a8a24ac0e121f2142c20e805b00320f2c24a88c72d260ffa24ac02b01c243e4093802f06125a3a042c13701c243e401783090026125406a96ab245a018c9138127083a110c21a802b246248a428583cb2d7622f441b84f101095aee00f88c72d75021600c83e3011a021480656bbad42100ab5cd6b9086a48ac05e80b7201a42242448758ad43196432d96a08e7b02f439e56b9882611ecb30922b016e4222b5bc72b09755ace24180cb014d5abe3ee87d101d95a3e41b93210e7b02dcb47449588821252140c4430dfe1cf435b400b801615d213bc2770da20a02b49c46308ce5a9ab47d69320191f5e84496af245d125609e80d52d150c2624a921d042e48c410791e30412480c101801f1eaa3d5cb5983088ceb04f49ee44958fae48c410891e3003e080cb4781dd03c21bfc105920303f208e413e867500324c5c3ca96ad07da1254b4580c5075a537ab47c0f70ce91f5e33a82031eaa3d5c09c80f70fae4c0c19e568d8c9a1aca33ad68d0cea0b84101801f1eaa3d5c07383052d1e1dec90196b38cda07f2b46c67524620844b46544baab2537a9c5c58527851f8e00c808a8ceb19d4101801f00421f8c9c592310422082c8f1920303c25ab40fe944b067a017c1f7538b8fc6080c7aa8f570faf04e498387d706791f8e33a8203003e1d7c9c587e32d654e2e10192310416480c0fe93170ced19d6101801f0cea4e2c918821123c65adc3c7879303c15ade33a8203003e4e2c918820b240607f43da96b59eaa3d5c983538b8cea3d547ab87d70fc64c1a337c66f03f919d69c58203003e3d547ab8139260e0cf4b47867524054e2e101938b2d6704e419e538b8ec61d7c7aa8f5705e61e5c8f182050422480c9c59230ad6310e420b400b801615dab57c489014d5ab60ee95d503c15aae009843b27895aa6066808cad4f029c84456a588b65a8e046900cad4307f49014859879e10cc1f745e1887a15c204dc0b708d2180c2be809b10b21782b4ec7c72d395a7e3dd85f31a995a761e1921cad3713642c55699903e17eab4bc4370825002e0058619245d5a4eaac908891b30f2c28683fe8017002c313918f02d605848069541229d002e313918f00160314b49400b815e189c8c785ff09d642240c0969701a248ac23484fb244e109c22c84a511ba236445d885307c6002c04d56978c4e5a568c7969382d64032b48c4d90b0d5a3e1048205243a5a3618091e28a2f00cc28b568b8026018ab44c1b905cd5a06b4080fc86074c1c07e42f386060bcc3bd56878842119425256858882035425e43d187a20fc2b41c0fb2d034c0c983567f8f6e1ed420b567d85e60782b3dc22b0d6559e63908678acef0bfc974567585fe4baab39c07100e61b8ab38c441026a14742b8566f8a9e4e3c19855c984325722200c3cb0cb61002a08c0e3282159b609a9500acd7135c29d53dd819a018a1fbc44107ed4f6e20f83cb07fe0f8c43c88c89a9b1c9440e4591a7b616449ee85a50b5235329edd3db0b214f0e9e185b30b420a762da8d4c852b0a5414e86e2acd3142c087566784a20222020c43f0081599642088a7065554260148127005e10c4a845663890a501ab30c48908254b1602d92c4acbf17dc2fd844f0b15072e10281b3039559762449414800723049c8800307fd21be05f886eacb710cc2449448ac7f58fc0b4815f1d19596636e86310c6e591c0468059019e078413c56578a163bbab2ac63f1203240448856539f3a18247cf565180ea4d12a9dc0b32a75593e78586131e115936b1695e4ac8f1b74b23564b81663b22b24d2991019591e13f953d04f959163968f26ac871a246fd56238c66590cb1183e11b2a36463418d90ac871a3c3428d8f07c23812b18d6311f16109c7cc5641818a01b4052563f9dfa057474e563d8dba579c13e563ba7221f1c4528330ac733d840af8efaaa7b18c431b953cac6f030c05a8ec8ac6b04bc07080fcac6701740eb8102ac6310bc2158f84ac5f02e40608ea4ac5b0044027808cac570c04af5562980da02a228cc4370a3150b63a3942c97771b9c5dd56278246574c7755625826e040ab11c6310c663824703cdff0d06381ab10cd571aa61a146a853e5821e4f942a4561f81c6040262dcc550d0a316ab0ec8f10a9d586e97980512bcd574e09795d2ac33214c04c55eb8c6218dcaf54e599ca639443478e589ca71a143448e52ac2f006404656158c763c8ab09c123021d5846019802f1dcd583e046960d803203eab05c7690eea18cc31a85370a6a11ec20a56098c6618dc0fe55ffac0e57fc79456078c22183c7ca5605844a078228cc6330c6a146420b560388760fc2b00c3151dad57fe3068f26abfb04e408148c5809a23141f355fb88760344262492992a24ab41a248b5871a22d449455f99e5e0584af48f1100a24bcaafbd5e30fdd57d6afa8e9102c256e474655f582d60594adc8ef0abd30584af4486f908621baa13d427056d57ce98682a2abe3034425e55ef908e20daaf6c5d7153936be2ee8daeabd7088c0f04eed9f223e6c2858eecabd33c440b58eab2bcf038caf2c06f2689578e31886330d63017c02e86b0abc3016406980cd1d6d577e06b84c2abbb1c143cf9336a9771e5ca5d538b88724e2aaedc8450a91)))) (q (q (ReplayFast.packedGroup 6 0x5bf4aa8570b8d1e5c26a9b95dc92fb1c1437395dd0d1e25f2b83c68527d95c1611c86fd0dc523f62ea8149101e203436086bf0eaa23f2b81c43908255c06401933129dd5bfe3c5868f2df14dc637e844f26e1478e38985dd012e478c3fa56fd8036007c0a956558de21b9c6aa5581ab021cc2ac7c01b04762e22038c08f00e2563aa28c6e70d065954b7e44b9a8a24cda25bc4b709715bf634193ecadf70b641b29484ac871a3cb2156f9864a1e943e5566f825a59baaecc12d2bb1545e3199516a73f1ff49cf54ab8dd252aa9c1c2492705539e31994e6ac7b1b2cb1e47af8fe61eba98ec0352639562e3d5958aadef015c2a2432f825a0cbab6ac4312da9026e035809a8e7b1e7c39e529b8bb64a6ab2cc6cb2cb14ade2ed92b6a97b0384a5e556b8e2255aa49cc44512711d4e35e8752a9871ec4a614eb78d963ada4a7c709129d5bce16d96f2ade31c7cb7855b18e0a56c2b68c4312da14f1601b93c4accf02ecb33440188561002b34c1272cd15bd62d683e69eaf114c7ab56278256589a3f0c1370fc15536105954c8ad708ac2b556d78b9253baa50c5c729415a36112968ca7f3120c9fc56ab844a5b5ab42c43b2d55073611281ccacfb088cb3e56718c2e59c2a08c13b28210106112804090e310fc438466f843e19bab23c6252d0954a61029528abc31b2caf055718dce55c2b0cc6cb2c8d24f6386893caa8f02c4aa355278442549aa9ac0b72a6954c60619530a9731ba4a5c54c58bba531249bc7a7126d242e3fb890a911702d415c9619111558a609b8544818b0314b144bf38f722fcaa3bc79728ed51262199448a81310d4a045315836a4c52987c433261d562e1c4958b26495bce118838906855bc63dc95beaddf05e40be9094ad6b0b84b5a54aba8a256c298cd3192955538616094e0a937174ca4d46b98d721aecaa256ed9bee1bd46a74157844e055ab75c7230cf55ba611081dcadcf08a435b43058272040c1828302adcb10b40618836adc7034404856e18f2a1952b46c43f2d1913de27b84ff0ef55b7e3949434865f1f1c19756dd805e049c42154cf83ba533c0ef41c9841618ec0d981c8adb7032c2419414adb31ca424856d78c9a0782b6ac217025a210ab69c6fd0e955b4609687c70a9d5b3e06787d8ad9b0324a1a56cba1ae5b260b58fbead8f510c35656c58d921b6413c56c381a25b06b39808cad7f01f403d86e2ad7b1e5400556bb81aa1312b5cc06f2a7d5ad616f8024ad57193c1f8404b836a012ab53c483019612f2b52c9452d47053401253c582624f12a34c7fd28d15a8621a84149b8337045618aa50b962b326e0cdc11b76174c70d4dc18bb2173c6e0469f8a021e6497942a980b61a7a150c2a90db20a82b47c709052158ce11c82bf2bae09f2042c08526434c84ab6c3e71bed54ce2c4858b09be17ea858d0b10a1642aaa05c3b11a994c8604283aaa5374adc43689592595480e2ed9202a50f1f044175231a68a4a6c1e7877b24570b8c01243ab8b660eaa1f9c6350c620fca8f1d1e3033548a6373956ca44f031ca0a521d89be17bc2c25203a9de4adc8f1c86b12ad453e16393b4a01b04dc07e854501ce162a7abc01d004213940a8858a9ca716ac6ac486586ca0d1242ec3c50e95213e06687d980de022a39ec77f2b5513e611f807e87cf16d42d98d4e875716c46c043098466130210cd0b12516119c94340858b5616b42d38d5880934e44478854c80171bec32940038006038487c4003810a01740308f551eae000c2818049024a049c90e922d0fb2002a024c003010a0184281805d009248b400587d1010a000c281806100ba0124916800b26065ad2089c0f1109d012602480e3229d01260018509245e142c9148021010a0184281841308f648ac21696612112118cb5c802f020a0c2406d81852a66215c42f8843021a00a48f182230432502a001c0031ca6463c314804880d3187c0d84049a91e0212001ce53231e021406d922b000601240928127243a48b4071821d229e480c03483ab030e0c5c0894069810a08ac918822323c60874901805900c20064010886310ba21dc43c8069244e18ecb5283e7039613ac1749624800700bc04280590612036c00c802101c60394073914f09f21cf4001968f021e2184432885b2d264e444709321244e00a4806808b23c658cc27584fb245a18342a4568f810a016400c81852d4d000e39e802101ca039c27c802f010a016418480db0032000c087885b2d1d125613086e28007118c071914f1ca6463c0178105010a016418480db0032061424a8187211248a491280a500060a7c43081110756502ab4ec1b303d55a4e015842727214f76009813b0882018a729c0e302c2453a335c43700c50216071914f010a05848c744f9883a10bc210923124523d547ab8427085a489c27c922c810b004c09b808527ba394c80644f989f219ac3bd4e5381c605948a747e59ca62d823ecc7d90fca4c1a042c085245a016c3ebc137080b189c0d84085883a016c042922b026e038487c802f01c6453c18480190042049c2029229087210cc9189227005612543eb85030a1248bcb5c939111e25a740d885ff09e2153a3ebc02b01c243e4093802f0612036c08788610e7a4e4224ac189030a1f5a202c0e121f2049c20e805b010a48ac071914f01b6006400f850b092a489c21f92312d26) (ReplayFast.packedGroup 6 0x52ae38294aab07b0d9cac14cc190463302c1dc8231cbd4e9639393a4b073556413b54bf845e0abca5f583780ae0b4a5d7c0e3175d60d620583d8b0670b940a68358b0630e4cbef582f857e607a9aac65110b24d52a68c4df29a160b61b29583864a0e2416d879f2b061d72c15c3692de55d0e15f9742b0330e2416d85850b1616dc0a09819101913be27795dcb05308c4ac55827803e0542287c4c9302a254c47388e30a1d60962ed94c2a8af1124397945708d9605e26f85ed302e4aca287c7a50a825d44188850e91d303b408f46638cc623a29e6c68912164f349f65823876a09e249fc22f127d246e119891ab043012c33d581f847255d2ab7c68f2ade55c2c0ed61f0202606e1728358b0334abc1a558178f7a1044acb85270a755eae0f497aab02b1e7c48e48ab8e0a22aac09d6bf02b15aa603796a892531c440a1838f0bba24a43fa5545871a1c4c1199544b0235afc0a8580f82860e3c494933689df1a3c316879f0fe61e0c4aa8953121a238c27793d0b01b1b84153580bab421b5c90e58098302425a48dc7150892246ac03c6d904f96016389873cb0071bec3285719ae2e5c642c258018e22177440449378d0a24daa2ad4f528aa565abffc6fd04f95ff634294f0aff7173455d4e518d1e3942bfcc2770dfe0782276c8e30f061e84344862f09da1f22b9bc38b012e428ab99c1dd2e665cdabfbc0c7014d5fd63b0863125f60c2abf9cd811b8e127472f4c37986e30babf8c2392f315fbe4a98908986f313424e8c36afdb023cb9580730b155fae3dd877aaf431fec3dd85ef243a4c2436d84552f410bde17b877aafd3137c2f7858c8d8f1c4422486c6afcf1c9cad057e58be23532ad0c7bb2b415f8e8c890fb02f2422abcbc76d10394fbeaee93ef2f2d38562ed8e148997132c3a9c7f30ea55f865e495aaafbf1c4c99b4241a73209042c555eda5325772732ce651cb936be6d785db2bd936be6d78aba97931c4c5e457dd8e0a1ba425c55858d1e55c427887c88ebb22bcac247538ea61d749e893a92b0b254cac247538d861d4abedc09305255f669ff8e6697931c445e4537b8e3a4dea033c06701620222b82c71d2e095f5e3fc872726f55f560a7814d26895f4e1a886e2afa31a6c3a5424189ca139c12086e2af9f1bd46bc523d8c2248f2207c40f2b7d0e7e1cf9424aeab1c7c33b52f9aeaa4be2be6c7bb0a615f2e8cf909302f2440aa60c4c92981538e11c94df2e7e1d640da827a8c5f18bca7142578df61d2c12b8652af9359cc04757c78db61deabe2c43100915f0eb5a877aaf83113c2c452778e5a49dabdfc55b2f7b1edca9c48db90f2236abddc24306be0d6c17182e52e821b5c22a84532e7e00e4012552382161ec4a91819eaad31d8cab457b98e52124abdbc3db2d5921464538850af6b2dd43418b78af6710343da8676af631d943b687ee89df1f242779570af5f00e401d867e90ff1b8413d41eb83d621fc430558385ae560abd6c79728d1243e0f4890eaf571c0c34487a10cbd5ea60a0819eaf4f1a243d087caaf1b5e3467457a5a60e040241ac88110695e8e22785e50b110906122824100495e860898150af3f115422996b5004a0744185579d89be1dea94bc783252d5d463c19750af371c1cbc757998e52113c371579787c255c2bcac06f02b15e4e00c80fca52f1e8c94b579180be017435b578f893a1cbaab9c7070d1e1b9c1f0849d2ae255cc3975745828e2b32ba1c2392e8a5d0c98a8278ae5319e4b94867ea95f221c47a828f0e62079ca57578d8d0252eabc5c71f0f7219e2ac1c7832b055e268ee908103264392bc1c6cf0dc209fa97cd2f92f06194abc3c01d00420542bc2c181211553063d194c0a8ef51dca5d9783887e0fbabc0c6eb0dce362abbfc02102b5244e3de89128df3021c37c825aaefb466489b818921a55dee48a9706aef343840c9907caeef41d486b819323695bbeb77911703024122b77c17d02f242728d3d6ef234e43540c99072addf5bbc8858181208d5dd67f98fa303263ed2bb9c1390a895dc611e82dd06fa0d72bb7c44b0afd4dfe383937eaedb060482255b383d25cc29a6d5b3269a0d72bb5c5870b121de4370835caed33a0c73786851cf15d9e3478e7caecb0e7ca83576383860bba42ac8552a8d5d865c4806f04fd5d7eab98730aebb033c048575b8e121cc2bacc69d2eaf1ed433c575583aa00929a5c01d26955d4e216804d809a233c25257518f4615043e6574f8d02070c329440f8076103c012574d81a21f62ba5c6831d01232e4658920ae930a8c150872928295d1e3448e6cae8b09f4aac82a0ae87512c13e5381a7021b842c457418ef20d3c2c5573f85464e6c15551cda39a5cf69ec853aae770074053573985c65bf41af57378d6a194ab9ad5bd0d6a1942b99d72d00c210fc0ee8652ae631e8438186890cbe50e43e5572f80ba03f2b96c6572b7a0772331c9150cc55cae037808eae5310e435b5727910e2272888c75f2221517611d945cae4b0e241c78a5eae47090c9824077a84202b403b835cae431e7c3d58ca0ae3f1bbc3c3863eae3b113c9cf571b85ba4ddc0a684df268a51a2b8cc45500495c5e27284530b095bc6012803b2de1274631989d126895c56373868f121a23d4ab884590e5d4e8e40193a127455c4e956834aae231c6c2f28492ae1f1bf411e8278ae1b)) (q (ReplayFast.packedGroup 6 0x4d64c1887111cb62fd4bf88dc692531e944168e3b06d224a2c40cc49258e30eac3fc4cb067e0b84c3f57f18c665fc2c3fd87f30c637dac3fc82d30c6382ac3ece0130c70db4c31587b905a39bac3cc44f0bca1632263c8e30c5a1e04263986eadf31e14b7c587783a2563ac3ac953112e0b6c192878530e70d941765871871257744aa890d12a61e9416d87f70c5a1e044be970b177655c49e880c306520c9c25183cd287961beab8959107b614f4280586d82de05b47f455918f025642c35cdf30b563552c33c49f094234fa614c4a118516196b8283a0b0c30b6c1a5890b04622c0ac2cc10b16b961562288492b09b03e40315843906218fc32188bd0d260f8ac0cc4d914221614b4886cf0dc211545c481d101c65c62becc7810de218fa588c59f167d22560e188948d7f0da41b28b108997132cc2c83610d7e618cbec837f07120b6c52a81430b9261541a257d9871228bc2e493ad12a24ab40a19498ade74c3c29b558b8b5630d29b9c5ab178125662d58b3e89970d8435f98630bfe5bcc9d48959275a4ffc26586bf06c21e94c3182312b161c44b7993a912b24eb462e85c930c22ad262ec5ab1a8d1afe1b087a530ca6164c3186bf189e0d84402837f16de5bcc9d48959275a5f64494c2312b161c44c308dc691fb4dcc95788fc9077176c70c46bfb0ca20ec963836130c661644949843028e61641b0986330ca20ec963892930861e9416d8389068a4ea435f89592bba4eb49ac85b73032135c2a8959718ba0dfc5bb584398920dfc5b3492986c25bcc9d48959275a16dc118958b0e161c14c32883b258e618c49485cd3032135c2a89597105a39e2c0cc82d1c5924a61b0824d30c620b4c21483b86c21e94c319859107660641b0838912521c4499b8951255a5264c269866b0330d84c3182312b161c14388882d1ba524a661d837f169120ee3d2836130ca6164c31883b05b624a2499c2390e3a0b04151492986c224cc494483b89b21fec11896f32b1660649d4870b0e22115422989591b9e30ec4e496b5275a56b4a0046bfa7522564459883b099a17343fa86bf0afd61361b0837f309961a629a87bd261d24ce1b0837f1265619e0a38c48b0cb132c1b0986530c637dc4168e0b0e0a562c118837f16ad618e3d29862b0cb132c1b087a530b230fcc31c77f309561663c29858b0c313642279818b0bf12845dd585986c21e941c482db0eba225c19282ecb0ab4ea44ac93acb05b577499b87111ba51b1e22792a90d8e6062ac1c3890f4a4cdc9d687110b922a8a265c4cb0d73169c1d544cb86c21e0cc1683890f4a0b6c35c882d2b060dfc265984396ce391c1189842ab071ae41b0878307121e9416d84cb0f0660b4ac18c48b09b0e24a4c96f3028e2d9ac16c7a5309524a652a8929187524ce517892916911d4e38989328d731e0c1b083890f4a0b6c41687532b061324c2586b91c5a3114382837f2b161b1e1188b5c8d731e941b0878330960b6c1c486b9105a60b41bf984d1b2e2dec11886c730a561361c495dd12a24ab4a4c81412b1160b63d283610f06612cac1982cb0970b6c1c486b91006612cc2658438e0a562ac1ec36517195e9eaac82a4aea35e1c20a4c4380b2015c19e49338e222f2a350c7170cf5102635087bd0e2e102433b42e185c20bbe27593c285c320141778389075620b417097a7126657744a988e30b66310cba88325305b16c461a4c43b05a3112499c38905b61fcc3d2878318863184716832509925d4449a893312564a6435e933698870e2416d87a50f0660f462184c906da1d4abd3c3ab100a0bbc170838905b61fcc3d2878309d616ccbd3870509de57744a98951255a60acc2a84c90ea64f443619842b0ab38a45ae8f5728ed614e9548dd2af4f20b4c2a44eda5522a7a170c2e109d6587cac442e18b6661641c482db09de178c27597a70f2e5c5ca3b83892bba254c38282db0fe613b4ac4932d02821b3c36b84c105c208c45bb57a78b62362a184c71306110bbe17785b30b36346aa7ec2af29f9143e36f82a685df0eac275985330b20bbc1c198332f4e143c2d98af307223044a5681008a1f0e0cc1995bb2b820e542d98ac112d6143c01285b72e2d5e9e1778383306657041d584df0bc65e9c2d98a1f2e315e9e1d585e309be0e0cc1995c1072a16cc4b5971885df0eacc2c82ef2dff16cc2d88d9eab2708f4ac942ef8b665bfc17785b32fde0c362d88d6885df16cc2f184df2bba254c177830d2dff16c454942ef91c6226c44b87a50f0613ac19282d72dfe5be4bd387cd06320bbc340853d020a070c29a85330ebe1ef442c86551cd50c362d985e30b620c32bd6ce6b302e3732186d2bf09be57744ab886b12aa24543d28783137e30d49a694ad028205345e093452f56364cc0b87bd1a8e5eb42ee80971b16067c277830d2e1561763de8534b0b716bc5475859905a615e2d998558b62365ac29c5b30b6233c2c28c0970bba4292c27c22f055e1be2a6dc09729b553fe19294fea5f31e5c97c584d8d7212e2c25c9410d824b04992494f8d1207a44a758498b064e7ac23c143288d096611782af04b1534631994d0b08b1c4c11995453087059c260557d8e4655f2c20c14715894a1e402928685c31fec31994d12d7e0b840a8583f85b60d2aac2c7832b096096075811eaadf1e0c1f0956eafdf60942ed88e72fdd) (q (ReplayFast.packedGroup 6 0x16ca3a49d78b46367a444c8f5111125f634795912afe22224acc057097d23f616d838729092226383849f0e5d2196381872e90630e145c7447188e24eac44446f1a37e05e485146c7a8724d2218ec1e706391b0e16d93e689a708cc1a144c7879e0fc2194d2ad26a6134a11ac7952ba9037e06f85ff30c608d4263832889df1c6c24844cb893e1cca11ad863046a0e2426387a5266e1c4406f93ad0b821724265958325522ad42d18d68899713643638c5c898f08d4c3180df098e0b6c4a892ad07120d2c0b39324898f08c44ac43cd8e0a1cba170c6eb167d08d616d87a530c608d4170984517810b862d580de846b618c06f85ff05c20ca417093c309960b6c3d2838901be618c17083cd0de2254c44d823509de0c2437e9875098e25449568955121a17fc361883089df618c06f838905b6617c27789bd30e11bc62ca8e408d870afc11c827d2ab21c741528279076a075cb1686810d865b4c3b380d10cee10d4c2643098b2a391a170c23930c6037c1c487fb05c24eb49ac85c90de21bf4ac197990c662b9a170c309079a254c4718955121a0b843fd82bf0472618c06f85ff09961e9413c81c30d864d24c3e97d91ab11b0e15f823904fa09e440287c10d021b0c41742e1b0c6037c1c487a505c24cdc9d693590e2217242e08ae71546605c56046f1abba2baa170c2db0f4a0e244a9889b046a25449568955121a13ac1e6986301be132c37888310dfa0b82418c2bf047209e40e185ab1b162a4c3c0863f028651aa378c6f106131bf4184475d8bfe20ba378c6810ff60afc11c83cd30c6037c265827d04f21b0c2d58d8b137a61c46cb46c3aab21c743a582a501a20ed404686332ce50f361e6986301be1e9416d984526e5133e24f8d96898f165462443cd899660bcc3180df2b161bfc11c84cb057e09e40e183890f4a0b6c1928785079a225c37843cd86ca1d72194d3ff27590c9e38b97d08613037c170c5ff250d04fe09f83c683b31c6ca6a40df900a1f0406f872b03b220ba11bc12727c908d6018802f063907661c480df27fa08d40ec82e101be0e2426587a505b6051c18495dd12a24ab443282370f32255448689530fee131c2cf8d8b305e2f0211bc59f186908d61c480df27fa076406f83892bba2544956982b162107661c480df27fa23f417080df03b21e641c495dd12a6238c4aa890d09961e9416d87f7046a05040a18237064e2facc1784c71c810c9e0b39544846f1e6426c986f0b161b3c370845517162b7a11ac8fd01be0b840ec84eb071257744a892ad12a6238c4aa890d09961e9416d87f706120d2c3618237046a275c4f789ed17d660bc720878112fa5c2c5dd95712b224f440618329064e0f3421495db2dca133c41849d785b60e24aee8951255a0d2c35d822d06121e644a988e312aa23d448684cb0f4a0cfc26c92c730de3d5c4eb82bf305e1e94aee8955121a254c471879909b261bc56f87a52bba2554486895311c61e6426c986f258e37342ee89fd0d8a1aec116889b11ea23543828d8b093a03dc39788d708da2254340868901260fe43648e6b054a55f40f393971c51275e5ff8bcb2aea2f04156937e91fb0b8406f83892bba254495689531136255447a88d50e0a0b6cc158b67258e2d2447e986106961aec3628a2f0bba275c24e8b3e93af1cbc23686810d120fe45bb96eb2afa079c9cb8b5c91fb050c51741d983b21e141c495dd05b60c9447e49d58f2a1bfcbb1865291fb254c44b987283b323f41c495dd12a24ab44aa88f511a21c1426582db31022754184834b171a08b435d86c5057e275c62b87950dfe09e413e81d303b2020461a849d0e5e118434097b693af2eec24e8c3493ab050c52a48fd871257744a892ad30562c4cb7d8a2e90cb051c43242e191fa0e2406f84cb067e0b849fe84cb29da30fc4ea878130fa60bc5ed830902862ad24ead4ed187e27544eb824d071257744a892ad12a6238c4aa890d09961e9416d97f117b608e415f9575156a38040a1897d0dce5c2c3478bbb2ae256441a58329064e18fc0618429046a3acabf8c7a505b66112a76c3892bba254495696fb156923f606f84cb067e0b841c495dd12a24ab447e93fd8efe24a61b694aa91fb60ac5ab40dfb0c6037a44ac27904fa0744012935100de162a269d4ed0afd06d60da96aa81bf61fc06f8e5f09a61356723859f1b2d134e57582db07121e94963982d12a24ab40a1833f1ba61c44c07949330562dec26598190bc638b4268c16d2405037e27580df105a15ec26582db028e0c245fa82c709a2395437d84d516de607c11c93fd189e09e49d683250f0a0d9444a44d1828e0c245fa82c713ee27d42bd84cb07121e9416d87f70c5a1e0426a8b6f0dfa08e413c81c327fa4eb44aa895312a224349e892ad09a613441a586bb046e08d42cf984289ab0e241b488fd15a9037e3d28389125220b471d8b6f0dfa5fc44a9889712aa245416684cb05b6037c72a84d517ea08e4c0f8279189e070c19287850de30d9417544d585b655141b28c4f29761a0434d93ed1cb5037e3d28929105a2dbc27584cb0f021fdc16d83891c761bf4bf889530c5a4f444a892ad1136255448682cd13ee27d46c086f130622fd438e823904fa09e4aac81c315aa0a94321814303ce0f341a5831d272e08dc11a80df09aa003ac18c30902862b52bf8c7fb266e) (ReplayFast.packedGroup 6 0x2d364168aea96830f9c7048c3e95f70da458e497381be29aa1f3c79908e224a43cf897307ce0db457d43e7925225cc23883e70f322d345a08d06969b1bbcc0a87050d1e255448688f52ae21cbc22c8ce096830f9c7048799105a340a57dd2a712824a64b92880c92e71e644b94a3d9a16037c65143e78f320f9c4b9c471125228f44b98e0a947b605438289552e2a35624b9ce09105a37da1f3c92908e238243cf8799295a25cca328383101a25541f38bd3147a20b45eb4a3d8e0a5c545d843e788e224a43cf897328ca0e0c406895110724a9cbb881411c121e643b18a3d07ce4ad40b685b5150a478c69b4a3d8f324f0a4b9c379295a24a423886ef1c121e7c3cc877d0ec628f45148b4f15f60e5c38984b912e616845a64973872e25cc95a92952fde2d0251ed4ad125211c437787990efa28f438983750e7928f651e97b71729394e382871317ad38262d685a70f32394a6fdc7170e4630226faca7f295a291a682c5ad156924a668285ad125137ae998880e868f0e2c1a34c9d973a0e245d449299a0a1e4c3cc8929193a37d2494c82d12511d5e407880d0d821d5a6d4c7ab0fe932864aa94e897ab49348f94ab38ec61d7cb9e85308cc7198c28949299db22f543c98799305638246f58705294e24a4b9087990f2634242388e0f0dde274c3be876309720d8494a8141156616b40b68df51bf64ad45ec91e31b5124a6a538bd50f321e4cc158e091c1e1df44948ca0a94f2f543cc8793305632841c983891bf62f62572c68315c94e8e3b192b49db31e4c3cc859b0b42383a701c705101d37fe157968e9bf752b46844ddd8d0624f26d2c10b1db12f565ea8d058f261e64c0c8e0e97ab2f543cc87930b6a355a5eacbd50f2616944128c9d8b5e35fa5eac7931d0e1e645ea48658d0621925eac5b31c212d462f8972888e311c43cb87930f32568c6ff46b98f56612a238d5a30f321e5c55686b90f32568c3cb84711c063274bd68bd526c2255444380df1a0a0e4c38987a50efa37ec6d28ddd1bde4e8c25c94a71bfa53f45a897712fdf05040b691e2a94f568c3cc87971bba20b46f753a38dd220b46fe4dfb8d721e64ad187970ec637746f792b52fdd37762d686b888e3568c3cc8797193a5eb45ea87930ebe208c6fe93a306f20e6ca32945b2b822d4441286d91bde20742db8aad0722253c6fd95bf07f211c46d2969f1bba15bca5294a688e31c2404b94fd093e11c29d1c7972b461e649d18aacafdf16846f253a38f32568c3cb97ad17aa34141198c9d104637f435c86e90efa0db49d157ad8f321e5cad18c9d2f5a568c3cc8797193a1d7cbf78de50f2652b4a3c839d104a34142f78def0ade2ab46ee83870216150c88e936902864592bd6d7ad1c055fbe2d086b8af5b037ca568d04a8ab1df43b19454ae53113c2c655a38b661ae2a61c439044a1adaa35c7212b454d3602581d72e5139061aa939f2ec207449a74e018736516c36c881c9a4f0de41ac48d78e3a0b1c3a546b98f2e1e6470086b90f2e1e4c73987991c02349c3cb87931ce65ff473b879f0f3238043b28761298660bc2cd8e411b160de4a568ccb17fe0e549a68b7328d6373404b85dd0892235c24e987aa8d7332c1ca846326e239bcaee97ef12aa38a448a97ab2f594d36665839513fa4d345ff8d8b1c020934043972b3062118cbf7946ab0632ffc6e68077012e17747d8546b9c5251acbd657db818e0292a35c1e9089e08bc3899361129e255473788872fb651aac17c79715bd530e3cb8adf0b6e1e5c3c98e732ffa39dc3cf87991c021d94665837928b22ffca75895311ce530c71485e30b363902bfec797100a5ff2693cccb264a349aac2c95512a624344719584b05b291c1578a2eb05716cc3c998198b62366aa9bc79f2a6e6052c07c7070e122f32b21d33d266d38166fe8e090d0a3812703d6431c0d5ff64128e76afeb1a243418e72ab0b1e7cac257f18e4a1232becc7050bb61ea440457d1891a5efe21b8416af6f0dd4b8057a7889e17c42c2579980ea0542952c7b70fdd247638292a512395e061ed8500aec70b34bff5755a83a084c10a87caae7315542fa571180ea056a94fc5dd253d5c2e2e087a9123934ae3cf880899d733ac69556ff85ae1e344954ceb8b6a33aab75c4d70aaa14d243ec01b003e0562239c8d508e5177e42f887d0bbd5b9613295c8acfb047408b87b701d95756b48862b2b5f04dc979559185ca0d7aac5d56f0fb1560eb5f8152aaff023cb95824906b955f600c956f80ae03eaaa5c7392ce5551620687bea8df090ca3754f18e3a08e416094edaf4e09f2000c2370002576aa6ac6f32ff953463bb97f4a6f71ff49bd5485848e5ce2a3ac7fb2f3151ae2589710865f085c197409b831a026a193c6fb064d50e61bf982ea7ff1feca6853fd8bc65efa9f3c6e92f014f9637994f08ad711142b553d1837259f29d6c0312a954eae3c395ae977f1e045df5231807648c29bfc0590d6d39c63428e70a6e70e1c5245349888212f2966c7b92ea9242e1c39348915b069c0a185c7121622b49665349870a2922186c5b306194c9606f96ff104a1ae2943c59b1c313ace2cd8e4e98bb042c897495980be256262bc1bb04013156344868518a930fe41683aa97770e1c1a54b8d870a290a5c5c0970b8e41fa5a5caeb2ade2b7a588c087169527be02b84bc93db))))) (q (q (q (ReplayFast.packedGroup 6 0x13b423a8dc49b4f00dc01d853a88eb4cb470485dd0b6e113c4e384750b66369a704c5b70ebe3824a5e93789b8b16d454744eda39a371456985c509d937168e685c90bba4aa46e254a399f24734a5194b1157e172471054b18b82176c56954a399f24734a5894a3258e176cc2d8ab0a96333e48e694a3258e16cc6ef54a3a946176c2eb8a9ea9472afc2ee8db4a39b16d46cc50eb8eda473223ac4df0ff6154423a850105ba56b4a5e90ea88eb5a444a1814d27061b3c36d8474a8e30afc13d53ef9a5a16d467644758aa21fecae992f32baa14cc02b84749a23017c9794cf9a7de29f44128d210b86171c68892a919f14fbe1cd93eea8d74d143fd83e70ef6139426c95990049181e30391bca7df602c9f7946b28e217644128e20a8e34fbca35882515a551ae2e385bf157d4fbe9f793b1153e170c6da53ef904a4ec46e253a7852a01e28f1c39723c54c0604680910dfa59ca23ac435260212fc23a86e28cd700ec33553a3818e4d6662183c6948b4d641ca839314894d665ce839714d1349e16e8d2685274e5cb938292a5f35fa436b95a09b4b0b6c6d252a386d251c2875d30f0a6542460778152925b1c3c4964ed98e261d32759c38f0286398a741c3732b55365674185b51b29398e1b692a29c870e1ca514e41814a50d4a584df582e642926f3c725092d2f465e88e629bc710d420b47f58f52176c3fa4ddb87ce1fec36d84552f8535fe3fd97c70b192ace3d387f4907b139427384d90d9e2aca1a4c83d069134de32188b9128e4a9a1a3c233068d253631986310d651d364a6874d0ea2550a3a6d3370e9a2532686c6e91005341633f867907aa5c0a496c3850d8607a4496828e987f08e461f4d01844a077a67ad55106b20d6c3b2876d05ca1b4436c82492e5a56fc1e78024996b0b8c123835e994f09448754ca3a12e46ac0bc910e993342440bc9100991f071479c4c6f8202587ca904c3f8e4e4e9a5e8c5b51afd2d361be847096971fecbce430587ce0c141854ab388aa4be2557c67f298619e2305c60b24d92a5e83e819121c11b1e3d286850d8e5c1a0e3ccd5264a34b2002c20d056e223c43a8843000a071a531c39d2b4124a69d092a68f2f18b43cb892113ad1c363d183fd0e1a2a5a3ccc5ad1be511c6531977087cf0f9c3cc882501090f9e3cc83e708e224a46ad4aab86da611a4ebc707155d24a63cc83e708e216d4709491b8e2e56fa3fbc6fd29c11e5e3fb891a88e30f9c3cb8eb308e2275c1f387971d0a24a43b18d9f0b4655cc1d592b51bad1e5e1f387990b5e1e5a553c1b70495275e41683ab0b4a20b41d583e713ad29de3d095a494c73904a324a5f904633b23cbc5b31ab515765e1839119150f9e52f83e68ab30e545c943e787ce1e5c2ee85590aba24a42388a7714c62aac559844f154d2ace67e8dd3071e4fba555c3e70f2e15742e48c3e954f1d8c2ac83e70b6e1612531c3e70ab215742388a7712521e5c2e483ab0bba176c55393ef105a298a553c797072e0e54a568b9e94ef0f9c2ac87970bba176c6a392a91ad1298ec298e2c8f2f297c3cb855d07ce24a42388a9314c61714ab98b4d0755298e2818a628f2f1e5c5438797158216bc2ae47978ab215741f389290f2e1d8c2e085d7075629dc95a8a8294ef17041d585410f3e16bc4168b4a8ab315741f385590ba217542e6859914c70f9c2db892908e21d8c3af8aa314d62b0406f8df505064d84a3589552ef62b9a2acc55907ce16dc49484710ec61d7c52f8acb19762fac2ed85dd26c238646df895528d62454b838e428ab324a4a5694a7295a0a0c2ae83e70b6e24a42388a6314ee31bc2e485db0bba0e541d58d0d19ea156467593592b0a3b62531c4710dde15741f385b712521e7c3be80df14c60db42e485db0bba0e3c1d58ca7191e12e42ac870b19692a5e342958694bf16cc2ae4a3d8726201e1ba84b88abb0f9c2ae85c90f3234123c9c0df14bd157649483e70f3e11c43cc8ab3100e2a9c51e8de319322aa49b0855d0f2528f63cc83e7156611c44948807154e1e7c2e885d5152e2aac52f93610abb25544a9891511c65c1c651855c900f2acc51e88070f3216845e84ab39252201c1f384710f322acc64d8bd315564d842ed85dd12aa376c6d18915302e5c1c6f84ab3947a1e6455985b515092ace1f38a3d0f3217749d185b51a6d28f61f38799147a37b455a85db0bba37849548daa947b1e641f385d51569201e4948799100e52b451e4807900e24a41f387991566037c64c85d514bd2ace4038799295a34042ce8ce0900f201c4948799295a2acc646cd0301be326a559cc8d0f3252b45594c8d925211c4377879f0f321df406f93a3191a1c441b684b8900f24a4a568de701be0f9c40384710f32565c4a48c9b18f620b4b8a8c9eab2f11c41b692a69bcf1e64559c5b519c12abe347978e8f2717542ee8da08abb379c2ea8aae8ab31ca43cb87930ec61d7cbd79597082253d42ac855d0cfe2acc10f968b0d6e12dc050848e954f568c55485cd154d568e2ea85db1bb155c6311862723a9529e68d80df197551562a383aaa66334b406f8cd4a49b037c6444e098b6616d46aa4b41872e29aa1f3c3e70b6211c449483e7249a38245a08d96a49b5614c0a4ed9905a345a704c5b307cd31be63794ad1731102e205848c994717a4a2a4bd7ac92241a5cac0e302a1) (ReplayFast.packedGroup 6 0xa5e1a58929130a3db44b789ff018a3d843bb86310c6618dc3b0802f062a04947a281fd04020a7c14b83b50406087c7608f5506163ddc05a898918b21a1ead18687283927fe0628f610c6618dc174832113fe3d140fe8201053e0a5c02e821f1d823d547bb8a1b1dc239149798efc9c8b18c4035818511161a0c5704a1b81c2045a4ffc0c513fe3d824c2c98506961ddc50d9459191f2de4634836d184d2de61b983651a69286e6088373171d26161a580c50eee1d8418589851403280450d836d06d22e0a50dca1b160a0dd46084a1b8eee5164bd68b2c94333b74777865b1dcd28063198761018a1ddc18583b503861b74500963d06ba53b45064a0f9dee3b4c18a8efa941b30441b68bac940318c431982ad057e0b346008c11181660bc37795a51401261631983b50da61b74318863700a600d44c281df057e0a92505d6011e292806baf971e925318cc740834b180e03144948f6114162834a688a00941b18cc5bc86311cda18dc0f18f3718bd282e31980c51ec21b7436582bf04f20ed4500cf4513ff0c544b7d4bd1dc124a6319877728b20db467544d3838a3cd21a5c34b0c6618dc14182010c62134c38781e91e8e0ebc1d883a71e2a24a46948d3513fe1e1c0e194511a5e20a44168d331a4a183ca1d49299e8a1b743bb835d125225bc0b48e9692df579c02787d892531ddc36e835d0d9609f4a5e95e71dba00d44b781791d75134e1a586330da61b6c36e87770d96283c6758e8109a618cc3188e6d0dba1ddc31b945b29ca317c5bc81e3191d1a3636e8777075e0eec1ab44d3874e0d749cf85a11c890d2e269868d04660b6c3198637050608040f493ed1e8e24441d883a7255a3c547a2815f0695134e16d86330c6239b4740836d1252134a4ffcf31018a1b743bb86310d961d847a2827906164f7a346c2830c661a344158829306227fc0f485ad1cb927fe319863704023d1c1d3836d1e891a3631986370506080406286311ce2563c4168e651cf63d0c7a38217075e0ec41d38f411e2a3d1405f812914161a3450c8e7514363a1c343978e8d1b1a1434689ff14025e3c73b4a0bab1e18c43198a0b141a39b473f8e810d265e3e1b5933a9cf718cc0f485ad1d010316bfe83ad309639ecbc783851e8e04e4062578faf861b4c1e086dd2ffa0eb415186310c6660bc6038c012e2b20a43428c0e9cf75f0c3bb83b70dba0eb41ab86310c6634a467586850d8f1a0c69988291a5d0316c258777076e1b741d683570da60f04bfe82a30c6660acc228f6d3056612c0f486330da60f0436e97fd075a0a8c3bb83b706ae610cbe180c51ce239ec19b97c706ce568a062c3ad0c661b4c1e086dd2ffa0a8c3bb83b706ae60acc2598451eb20a1c76181e93086267c36386cb0e963a041b5836716f2317cbc7827d2e2a12bc062584baf8618c43198ccd19a61a143418cdb1052335ac22c385308560aebe186d307821b74bfe83ad054618c4319982f180e300441486853055610e67581e917595f0e3bb83b70dba0eb41ab86d307825ff415183c30d8e18cc7a88f771ebe3cbc7c0899f050a2eb45d08341062e3c4477780e9268a01bcbe15831af8e3a12c17c6310c66301c6058683180160ae73f8cdb03d2303aa76c6d30dba1b2c15f94ecb03360647924e71ab1e18c43198d951ce239eaa97d52f086210bc7ca552faa5e3e72c0ccf150cb63cbabfec6330c6e5732bf7c6330c6a105c2f68414afd337e42d685a71c253cee7c1863b1e75267e4cf8a0f03d22612be3c6310c665912be1c1691d555ed6b0a8f2e8fd3214c04e46c78fd21b1a418c831184d5dee66e8c1906ce31daa16c6310c66110ca1646c78c6618dc11581fd0da61b7431886ad0d665dec22283c1105a0eb415197b51bf25bd436357b58eea1d8428046c78c6218cc73b8e8119ba3a1c60886c71c255eb61b483751a695946222822912992dd631886332ca22dd2732c6310c663992bcec6310c6e5612bc0cea108ba3e12aeac839254d4f7e9ef95d518d14f7ebc093deaf1f1b7436582cd04f15e061b8836b184d5dee3188633045610fc359574b9d223c5c1288f1285fb077c17e827cae8f0a1c0ce573d9dea3be41288e8cae5b11144a6572780b601644a657259ea63cd41288e9aae433d0c32d8f64ae2b1b74365827d03ae034403157078c6618d429084169e933cc431d8f48ab2f13ecacb568b86e23cdab28cb810d0a2de2b0ad6151e255926244930eac8b5d2c73b55d59cee07145c155a38c6218ccad155a58e121c0c60355a398b21a0c62f4dd18e061c1c6e855a1924a22e43ba87610f0e5e0431e558f8c66563aaccc6310c665ed2acbc43d07e5563eac7868f0d0639faac7c6310c665d1c73a55878ed21dd431086270a610996318863704ca561611081deaae73cbcb228f16aad703a4b28543b8f421e04342943b0cbd550e22084c298cf319c62c868518bd503e1f3940eaa432bc4576868915d137e61d58df88af3110425b8578a77711049dd48d3a8aa1f32357c6af11a624f2a70c15502a2136400d9718a9631eec26f8da69bcf113c6f354a3889255aa695c7111a552226377939d0d0622244aa53ef88ce45029bcc71f0f725eba67cc43708821232276c3731a1911d667c847509da3a1471685db15d513b62768e849c131bfc0e9958e89db2bac2ee985288eb4fbc67c91cd2946)) (q (ReplayFast.packedGroup 6 0x1986190829707061b4c36e87770c620d5c1bd835f13160e444948661140630041dd8989054d24a631b85210c62078c190829707060314340821f07be24a45c7466192de0a5c190898b07221b743bb838306be0d5c1bd8521018a1b4c318863313360c444c2898d171e319c3308eef069655ac153498586420a5c187831112de262c1c886dd0eee0e0c1af86370a4218c41ab837b03c60c9450e8c0f1702071476d8f312ad60d2c4c2499b8c6e148431881e3018a18cc79a8f6b18ce07145ba496f93161ddc14b83830dba0d5c19080c512de0c440bd83bd1e3125be14b832113160e4436e877707060d7c1ab8521018a25bc5c7821f133620a4ad18c62843f1b4c36e821e92df0a5c190898b072218dc29086310eee0e0c36e835706f6078c1af80c50da625bc1ef89291336087e10f948093371da43b087ef0a4e3bba4b7c6370a4218c43bb829707061b741ab837b03c60d7c06287690ec21a043f788290a4e25bc0e28eda931718dc29086310eee0a5c1c186dd06ae0dec0f1835f064203143b4876114ae2b8451881c51e6a0f7c18883250d023b6c57885270fdd222e01a80390555217e36986dd0c660ed4a9e82a28a431484183885f0c6618dc10086dd052e0e0ca2d832111160c3c1888edd006e262c5008f4493170c8414b838507222a02445c85f0c6218cc36e82970706516c1908637040203147a198451802301c44586612e2a60ba445c63310be18dc10080c51e861b7414b838328b60c84c2285210c6234041bf8a0d1ec1148636e82970706516c319863710be08040628777064218c43b0830b06fe148434083df13163d0cc228205062e610c4cf8c01160a304476f83870dde58d4070812f02364d14032899b181e20ac2aa8bf71ece0eec1de95a111163c64ad286130e5d266e319885f0c6e0804062898b1e86267c3bb8761052e0c8418b8edf01c24d14032830b0dba0e0ca2d9843070e0dfcc228b050a421a041ef82050c621f04356872b0776222e7a997251116544475f498b852e0c84319863710be0804188830f297a3b72290c761018a1b7414b838328b618cc31b885f04020c843b486610a420c44187898b1dba39c4b1a80e1025e046c2aa87ee8a43031414b83210c6618dc10086610ed218c43b08f43308a0c5c6038c011dbe5c8434280e1025e046c29087ef181d262e3b080c50eee0c2c1bf86330c6e217c1008321052e1b4c365830f1e620eec3a5898b2dc63a5a4c5c0c5052e0c843308f4104a220a45ba485f852e0e0c06286d30dba1ddc319876110be501415182a7076a087c185837f131254441de899b105224444c58b74933724444b7898bae960584b9e496fab322df2488cf111d560574797485f852e0e0c06282bf07761a1a346c73126823432269cb2d0c6234a4062863703c6134c61346878da61b743bb876129a20c2cbce82a28cc33dac1878f5087bf3cd479f830f043e3cc2190ccdd06420eec3468c770cc2335c1668b1f2f3a0dac1ef466186421a341dd863319a619845d0870f0c62333466e86ef055a03143bb87610d061cc44928923117220e4b8f92a703860c2cbbd4661864203143bb8761057e2c7cbce83bb0d1a0c2cbbd83df8c62333406287770ec20c2c343432190be18cc669899b133a18c466680c50c6e33743c383df19ae20a466d86850f423dac7af896f03ce08041da828306420d841de92a71e5e25244a38129017e245447197550cc2108c3e443df99ba217c3198cd3133626743188ccd018a1da43b086831ed63d7c109896f076a244419087a10f5a0ef466d8cb11e5e1fbc2aa80bf259e565c65283df1f1525be42f8f5f052e0e0c36986dd05463d441428ba0922318cc66987030c62333434181e7076a197c190891106c2575242fccdd10be0e963188633105620b43564297852e0e944158cc50b5a33721d2c631052e33743198cdb074a1ab4416885f8b5a3312190c631199a031436e87770d961d8419046879e6e30621d2c633052e334c3188ccd0d0a3e041d383b11eee05b4797432184f20c2c58f968b18310a5e14b83bb06410d2e3198637043607f2191ca0b1e310c8636e86d312de0a5c42f832112de0a5c1a580c51c8a0e947b18f5906463ce499f8029077a3c7c09480bf0d0e52b41bf89fe8d0f18c43198c5f18b2262c34343a5852e25bc7228399074a286c4ffc6dd0da625bca0280c52a2252f44ff8e5d14620584ba54e5d82862cb4ba5817102ba3a2a50dc29712de0e641908a1b06c218c41bf8c2718b2295c16d86ef0f0e611a722c6d30dba18cc1da83a70545286e190896f052e31a4a56837f1a6a2e0c4c2951114362bcc0a183072e79286e14b896f130a25bc36e86d3280a2622507ced7030a3ad2190c297074e283c0a0832112de031436e87770c6218cc7b1832306be0c9467586c71a51283e17486dd0da625bca028297018a574c42f89ff93123c0414f8a0e931318dc31a807501c600924c2c6d30dba217e1d382a6864325bc14b8321074e0c8a28bc1432e890c8e36986dd0546087c7c04321867e0a5c1748381049a25bc1a580c50da61b7431986370c6a0e9c1de8f6305463d6478f8321064607f41da80bf00c2017479c82b725e6574c07d8029111e3c0477180db10be145c0b8810f1ef2140c20b496f869630442da8bc2925330040e28b04843f18cc31b821f03f9) (q (ReplayFast.packedGroup 6 0xb442296d083c711a471d8d3b194a1984505952f2c0e18c431b81032ba613ac5018e7503c609bc73dc16d1df939d60b08468994b32943304a0388d20684afc8e7102c23c2c77a8a031da539c60b089849cdb10b425293bf0a9139966948eab1d4e3a54095860f0422576a72ec0bf01723a6272cc50b2bb539163968f769c7704ac0948f669a5300a40138e9498cf0304b2548759be21a146f746879f3a595c7c944698cc221d423483bd194a031c36986db0c6218d40d883b10c5218841e283c30d0e522424646878dba1b2c3ac80ab014e09f4343960c930b3c2c78887c71df511a669d887508d2198436d87750c66565c09b8ecb130a319c96c8ec71c8a38ec2c286211a5139162838ecd0c4206c2633c985026e319cac381b09c773b44acb8ecb08620ec47618e3b0c6218d41f884eb2b2e3b2c02a843b1d92391475895e71d1211746b485a11ab939163068e452b963ab2722c0dd030e08da71dc6310c6a0fd26dec5b3250d26163188635291521d633084691d6a18c431a957b14163cbc71d8f13042200a401a86330c6e3c9c21795971e52391478b95731b7a030c72c88752dba3b5c070934500da5d2cae68f15130a54a272cc0c311ba565c794860d09561174aac8e909c8b565c7948f271e5e00d43b486330c6e18d43b082991e2a391405e8e9100da009430680e11dae0f0478c87ef0f8e0c545e88ccf0c565924c0c4e459c763c4c14c8f1503660324acb8f2912163cbc793842f042200a401a86370c6a3914748806d004a038476b8127275a0c5c18a8f1f075a3c62722c1651de136f678c8f2f0ed21d8429e87c70fde36f271dd62b1e323cbc50587690c6218dc3b095971e521fbc3e38dbd2a4e0994748816f1e3536f636986cb2ae61d2c6ca422b84564bf24cfc99f17a135d67cc84671f2535b630f89fe9a77198431886352af534a665281b08e8f18c431987472765318e41681b088d3198436d877508d2318c2c58a0b1e4e024c36986db0c6218d41f88433092233347924cd79de205947484ccd88ce1f8242ec6d30d962172652c6310c6a017c1f84c678c6218d4a444c638cc218c431a948908d2318c3304aa9994a2aa2631c6db14161b4c049849118c6319a652c5ad0b2a36fa633c7750db6162c3f04c639416318c7848167077a3dca631c63308c64c3c2338f0702ce0ef47b84c599dda316428385091dcd31667c7850d1dd5309e01b80e92bc9301e09e81b098030ec41de835696eb03340d84ae18fce1ab2234c0930cc21da436986db0c6218d43b0959708d2282c5708b751e523c9c60095e71d220fc40b7845d087e10cc78d8f2f09223c94b3a84671e321fbc3e38d4498033c9c79480930da61b6c01b803b14363b5c24893e31e492dd6318863516ea0fc25bec3b128c92dd6310937495d352f429b4ae19416038cacb802d01261b4c36d86310c6618d47cd8f970926183421680b7261e3e4423383f12c9a10fc7548f9f004e11740b784a51eea2374b3a96d51ed1282e31886352c050fce1f9805f01f911a633086310c6a580c2db86db0cc2024c369863309264c3c2348a0a955334f42cf8dbc88d311a42358f8c941716dc36d87750b0a1f863f08d3b0b6a36fa3f0c59f0b42351a330c6610fc2282c3138f2294172aa45058f0495532aa40b08f2295531f84313866094af167455445978b2e16bc56547e18ec21dd42808a1d1e46282c3b087750a0228743f08f22943b1b6c80693c294371da43ba8037007614da507c035299528363a487ec8cc324a436d87750cc2162c50589ff1e4519865068f231f0a24a433086d30db61dd43b0900d0b161404071890b2c9a146476284912f023e0c2338d3d0b5a351a506c9290db61dd42c58a0b82d6038cb268ea094075424b0e4a01827611042bb49ff826e4fd24cfc6310c6639624cdc0e1268924a649485a113352676bc9808a933716542cf8d80931b5564248498b8b2a24a24c4c59517a1261617495d292df1d0c3564929925238ec2da8d6c925316ac2d68d748fc3058478246618fc23c1433081651d411986aac87e11e0a1da436986db0eea3b1433084630926125c06884351112140c4948ee50a6a54ec09d81b11e4524a63ba87612c6a5c1c28046619d8a3e243ba87610cc258d4280892908d211ac7c28f8308825c1a494cf890fc23c142be86db0eea16146de85ad1b7d19863f08f051f123b140c6857d0db61dd42c287690c6618d47728661158a2ae430185350a763e1422084148fc31b6c3ba85850fc23a849f895e68fc3242c04087e10db63b147c486d31f0a124cbc0860308d234f23f0c92902d61f8479149298eea1d84280962902d63c8a485c0351311222631986351bc5217e2a494550a990a6610d829925391b1e02e81de8cc3140c31986350a1214347c397bf1f051486155834b054d134e05980bf1d790f7e34286831b290c86507817102e63ab214bc5c51111031631882970642198449485210706031431984d314ae2ba4540890b10be1b1c51881c51e6a0f7c192868315e220a457646c7852e0e0c29083210cc2134c540890b10be1b4c36e86cb0d8d134e14b83210cc214841c186d30dba1b2c1c38391175a217c26986c7857e512c13d44d3852e0e0c290866106420e441c38bad10be18cc6758c270c6224a40628b2d09a6071419286c707bd24a6694838715c1) (ReplayFast.packedGroup 6 0x100c96e961282970454751850d0a163aa475384830c2e4d2209cc0b9015202cc74480352ad602a405c84d301663a2414c8e972c5e1d1c75581151d46196c01a81e30ed21dd436e87770c6218cc746812f02723a741ae8ceb06823a7c14d95cb27f214c475493bb02ee088456c863b1d2904e605480b909a602cc74482991d2e58bc3a38eab022a3a8c32d81e304ca3a5431d83a31d1a18c43198e9f02ea2b62054c84509a60d2c05980a9029604e476381e309a61d1c76886370c62549c75c863b1d76196c1e08ecb1da21da431886330ec21fbc75f87c71cd1052e05980a902723b1c0f184d30e8e3b4431b86312a4e3ae431d80af0c6611040a58ead06963aec32d89fb02ae3afc18a8cc6829711040a581e3016602a409c8ec70796134c3a38ed10c6e18c4a938eb90c76011c0578633006e04d40ab80631d7e086c75d865b1b9606ac46183e509d657c425f96711042233476680c50bae100a0d5c1b3008e01144408877116e07bc0e583250d2d052e0f180b3015204e476383cb09a61d1c76886370c62549c75c863b008e02bc36986db08c6125c0a5803703561104b38813509d6018c1f2821b117a3aec4638400835702a431b84d30c62549c0598eb90272052c01b84631d8e1d1c7688047015e06ac0e48ebb043604bc03141c983c60f2c31d8401119221cc43c81cb07ca0ba427592c8835702a431b84d30c62549c0598eb90272052c61384631d8e078c3a38ed10c761b743bb8633095a12bc0d597fd07663aec760835d0802196c4648ceb10e6072c1b181c8835702cc05484d30e8e3b443b487610fde06ac4cf414b88c602cc76381e309a61d1c768863b0ed21dd43188ead029611042568ecb0a6e142c0d58e1c829702cc75681e309a61d1c768863b0c6218cc0a58ecb2c16142c713865b06963aea0a5c0b31d5a078c31d84d3008a02bc318863306963aec200865b119a27ec44081572aa63afa087c043008e043a09cc1e309a61d1c05980a91da218dc31895271d7218ec0578889086a0af423d8ecd0076078c1ed87750c621d849548139184e5c1c7588ecb0a0215f42788de482733b343b487750c623ab429a817d02ae3afc1a58ebb062a299a08ac47f057902a605480352bcd02a601a806d268a134c14c87470c6e18c4a93803d015e1ddc09c811501520a0c49781f1057a09a406d81e30db61dd43198ed31db63b747738a1903660f2caa68ceb0b16052c43d42bd8c6618d4b50426980da09a20f8c4d300da04e43a381f0822b04e403684d30e8e04540f8c2691ddd045631b84d30c62549c3a3806d08c6120c23f8661015e07c40bb811483e30a640f187690da61b743bb86331dee3bd478384010366218c32d88cd103a0d7c7808ceb110203141c6954c822b18dc26986312a4e1d1c036813908c6120c23f86610eee1d843b487751afe0a6402280af03c60f6c36986dd0c662184431881d06be03140528283022a3d2431d8f3b08023ce432d88cd19d622041c481f0822b11fc241803500da4d143b487750c622b1c2e68abd0a6204549dd82bd2a21218e14d80a490c3078c31886331db6286431d857d1c7d052e0f1802b0c6218cc0d9863b1066052c71f466189a60a6405781e30c6218cc7a78f3d1e1a3e447cf86610c76196c56c474788861d1a330c175014a0a6c7be4139827205c40be875909063c3209cc4d300da00d49a280db0532010c02380af03c604e40548463090611fc4308f4f1e960f2c286810f8cc2043a430c10501b6134c02180af10c2584c0868c59062a4f741138f690a1a3d92430c04710c223040b081e31e1a236478341398c6e134c318952700da00d49a28299008a0a0c14d813910c605844408ef71dea25bcb4e413981b6134c14c8035008602bcb09810d0a0622244cd8317062a3de47b19669044e04e49dd8f7a9337036c7a38f4b062259a47a18f4d044e4f724b7c6370c62549c02280af062e0c5479c8f630366089ca16813903da018c7c084350cb63de20f5c1eb0219198643088c107fd134e72e955909a50bf61018215042e084417e8f5288d318c4319874315c1078e330959703c510fe3a484c285fb1b7431886cb0c6e3ccc17e95ea883b18c4319896e83c7198450581e287eb085410682131e7e58ac7b541e383c611a41fa816b1d4d0fd6234899b01821984318863503c60fc4219843f083a017c1fa84eb140605ac0b0816d1d463a3474e803325e60c1c7324a0388d2266c33086310c6a078c1f88433087e1074030805f00aa0fd427595e91406085c108816b1d2a58ac74d4a038a063294b0386310c6e280c0138d292c56078474d82e90f8e59ba652c11d2c21280e09580c12c0e4e44478854f140658fc1db8e709407280c633c16b1d45280e281850b2a0205ac745499b83c611a44c2c16b1d49078e23486611416078c422d55918cd078e0f183f3ac5a579a0f1cca50cc2282c69d81e32c560fcc08195d309d611a4b13952f2c0e068433095f902c218cc7858ef51da600a4108802f2bb6140c28592d91e0d0fce0f1846905fe058473d4269806e266a0f1c1e31a76198450586d30eee18c436586370ec20fcc3a59527061609a4bae43f388d205840f184691c761da469d87610fde1984505952f2c0e3c447858f091df626140b682171b2a3bf439683071df23bd49858029003201b41f98eb109d6)))) (q (q (ReplayFast.packedGroup 6 0x21ca330c2dd0cc101fe228807e840b0814b4e44e189c260d26ecc5f11bcd30fe1ce8c3e9b971c14c074a19873a28626d9c3e728d10c2e1f3830a8f370f9c3cd4db18bde52c20e6c3e7039935fe2ec95229ac70f9c9d54bbf87ce2efa69dc01b29c534a6b5f92ee975f0f9c5d74ca5872e6142613c79f2e112b86b1181e2957b0f9c9834a1984724e92507c3072dc921be109886e84cf099cb6746bb90724ab416c95650d760d0a506c36d11f9282ebea939894074a6c642434782860d1a4fdc9fb125d26c62da89b093f716b42d589be93f328242d489b693371b2436784909317119c86e497d82fe064486f496f8ebe1d8c29b495d89be24b2497c9b10b6a27e2496c7b70a6d245e3cf958d300123668938467225523360bf817b20a923261ca839712f5230e01d803523aa41fc23391ce918318348ea48bf848e5a8a45ec0e92b3650d2138c25f04e2122c24286e2916f1474a4b488194f229bc2d48a7e8a5b04cc08b811d0a5a03b243dd3750aed010e09d804300d113b62768e4b0b3e366a276c5b509d921de10682852d390f961e5841f07c920de01380b1106d21ce23f80a690c71ff416e95ac90c3016c02c86b4908b175c2ee8ab890671f4c3ef8112904311045064811827613d403447978dce1e8c2a1897c8e9b1c1c47a88d5093a515a236c4490e0e11b226ec4dd25ad1d1e2da87318b56399a34cc2bf29be0a8498a96c48d2f0074bbf466187ce0df418546258eda1de46d398350049187e56b8a65071229e203fc245014601fa30dc4a1093a33da30bc243054515f61d694e489db16846b944d38056116c213943c84ff1b2436c827e898f1b0c9d0881088d71e24276443f903e3652201c17f0322434a200c6e70f2d0efe119892c8773117491d43b386ce0d2e1c6834a87471ea42e095aa869708cc76c434186d61d3211bc2d7046d0c8e4aa88f507990c86382873085d720a4262429b8dee0dd44014299877609a615393170541099619282d705d508de31693d283e3094c8f441ef8bfe262a0f6c17502e642820e5c18d030a438a0e4d07f031240fa0d5d13d2a1e43620abc5c32b3d04e601c80350dc21b5c155410f821e257c2eb895c821f176c2ee89c2812b10cc263406d8e5a10bca0e4069aa4a0f9c181404389ea13f43bd403da9ea33aa007c03d0152003c76b80af180e01a401ec0a9001e3b5c02186291dd202dcaac8eac801f003c01e8629001e02bc603806983c60f6c3ba87610a020212022c58b278500f6021800f008a02bcb0b81370eee18c431b8761008e03ec01e952707720c2a022c00f008601b402383bf007b58dc75e80b71eb5003e02180a900d202a409c8ef101ba010c057961701523bc402180af03c60f6c3188637008e3ad419080b500d63c5ca9387471e265ed41a5800f0076222421a810f02ae0c8c533400f83c602a479283cb1e5e00f4022802b1e2a60640d9800f106622fc43d8401012a07b209cc043015e5502036c019015e02340214069815e3c9c05b8eb500da0232023c6370c6a283a021c0690086011c05d80a91e2e02bc0a540478272011c08788890152078c1ed86310c661d1c0d5834b077e3b5c7948f2f30323c942858e272c5658520d5c1390e8e011c087888901520d2c0d583c50ed21d843f78f190c663ca479798190f8e333a0d5c34b078a0c8a087c7690eea043c29b4139827201a2023c069008e04e605e80a91e4e02ec1e28f5a808f010c0578c070882010c03480bb016202a40578eb51e2e011c241843e808f04540548747053260647978f25006a3b5c0f183db0ed21dd431886331e5614ec2868e272c2a088409d93ba808701a405d80b1017a02a40f18633008604e402386251112185c76b8eb51e2e3c9479587470532143422f98191ac5011e05e80a9008d04e602387690eea189430b8eb5022a14ea023c6271e4d010e03480bd01521da43ba80430a6e14d42f482bd0c423c9a021c069017602c405481e307b61dd43b081390392011c0218ed70c3e31640d5404783c618cc7948ecb1eba187c3a3829918b254b422f8d62808717fc05d80b10152010c02381e30c6218cc3148eb51e2e3c943a382990796142cc0c84031ac6389c46383e111da15220e4c13900d202f47748f8d1f2a142c7ca81e307b61dd43b081ab8a02117c2788d4a827317fc03480b1017a011c31986351112106c7748ec91f2a12247cb813912163c2209cc50903c618c406e8189046e2af41f08a86821f10d4b05406980d23a8c0548e9102723a2405a810e827302a474881150271052e09b81b080d33a2c0548e91008e011405781e300d2140c286850b1d523a9c30d814b1d1202dc05a8ea51d321104500874706961f047558e970cb612f426284630e56100448b8698829702a474880af029604e675280c3021f0f1474c406980d23a940618e9901520f14748406981523a440348e89016a3a6409c87471d563a241fc87690da61b6c3ba86310c6616dc235853b092e36c46d986830e9236d2034c0a91d22078c1e583f91d1602bc3b487750eee1d844858e8d01ba06ac087846300d23aa429d8d7f03c60f6c3ba87612c8e15f4753850109e23762034c13700d106ae4858e8d031204e66b68ea88153011c05781e3017202cc26980a92c5e3a243a382991d563a5c08a8ea30796196c09c8e8b12163a3406e81710296) (q (ReplayFast.packedGroup 6 0x2e406090129ffb3f8c05e91949f5f4d6c9614f8f9f1e41c40588fe2816702cc7fe8fae9fff128424f8a829f533ea483d4ffd817a02dc7d14faf9fde02c483d40b3817203040598fae9ff7488418892349f5325f48de4fa582f205f48474f9b83963bda7cad5352a624232728c6891ca13d167a2868f30cd262e307923c813b027489f8191131625f27c8d07121a6064c8cc4f8f817202cc7d44f8d9e763bda7c5c4450aed1a36374877f0d193e2638283cd1956590a7c3c7f90e3e5afcb784f858c8a1c027c1d4d3056d3e0605a907a9efb10849444433807610cc0314f7b9f86094c8894f7982f2431a7bbc6110c1e4a327bac25111a53dce016904e9ee302d405d8fa29cb300bc72c4f6d830205e48994f6982f23f1a7b3c337105d3d960bd90569ec705e40bf91209ec310c4b1d4f5dad5e046a7adc6ff0f1e19427acc46527b507be3fd81ee9ea74c3c19380949ea31fe43fd85f69e9f0f9c17d877a9e9b3d347a78215040e48327a7cf4d2402082c9114f4d8412085c10992049e974d6c2fc4f49843607e2503c7a9140d37962a18de49e8f156452d8393147115661cb85589e8b3654250849f1a893d0e3de85369e83380cc0a8a4499eb0d641ad8cf50eda1b64bd74cf5a6fa4af467a4e89873251646f395c11d113cfe83a913b030a435a79ed0c1227a05e48314f3b9e76062c0ba8187207d3cee0d5817302e2412a003c287000d072e0e481cb02e205dc82a41c99e76072c0e44f3ba0b242d40c991469e735a6cb9c429383d217641fe82929e6f1ab421c930f2e693cd621d84c49e630bd4975489d84721c52282c7030d12141238ac6310dfe1b8a1a0c23106810bde1f382f68d8b52dc9b0447381c65452149c0970e2a4e5c149889d0d8a11ca791c03527751fb621d87ec9e3f06dc0ee4f158eca1de42804f138db61b4c2484f1180ea01ec1534f0d818e5984244973a9e0f110caa44f058e465d62780cc85064a36520e5c17303953bf602e98369df7221ca7e4ef7a0ba44dc0bc90ba9deb5bec95787f495ef1ea42ed92b895eb2bd457b4ef1837a07f2777cb1b02162d6a70eccbd02163872776d1c508be3fba775d07b230e0a1c8ca4ee98a2e2a025a2c49b16893b9e02f80fa9dcb007c07d4cab8f561e9c3d48caa9dc7457c8b1845b1fa9187e250861e9dc30e141c68c8a95ef2bdc59643bf855e0efa2a7c42d0a9d39d640f85f69ce32b14c208a78958b050c0a28d148b7316e45628ad71c4a173c71e4e15a55e380a5a1c3f9299921be094886e963f08c4c1f44b39ce22c7a256c4b3095a018a562cb431c2a2b125a1c5d52ff507c68fc81f1049e095480b41f183e2400a30fc49d168516ee30f838f0b75386e12a863b11a5348602d806105a533163db96ea970b186ca7d8d208c37186c673849f19bd2c7e8fa825120452b361289024958739d484182511f552ae61c38c8a8b772c7c66245b98b7217242e185bd1c3516e62dd8acd0b722b0a2ddc5c10b762ae258fc3871a49222e36886c9111528ce5198b85072e292a519c393072a28ca57bcaf707262c5a57acaf5163d3b760158029004e3fea5d2cba51a4a33141c28bf6974b3b745d2839318e13b761c68389173531de7698c77072e296276dcbad146e0e545c84ed987124dca769c38d070a0e2c5364dbb8b8e170c6dd4ecd9b5e2a9456b85bf158536be6d785c90b8a170454c4ddba38618ec8dc4b73a19605e48364b39970e0e5c5264b1f963e0e145824af5871a0e2457a46b98f120d9c35c48d396e616d459c47cb815a02ac00d805903f11e8e2298dda8cbb1eeca3c462f8ef614041ed81e28a0b1e8c99788e30c5e197428287c88f071e0c469463f8f0222e4471863f0f96070c18f830a9d970c943d287cc9d930e64ba14ec780be521a762c70b0e0a531a761c0412d1a1cd433f40ffad36162c07380fe906320c41c48393170d3b0618582df03f1217e01380bb272106b609384230a16217a086c311035a4f3c0864af986ba55443bb82e503b11aee1b386ba8bbf2be45978097144d07ae318878f0ef501b61bc940e801308540364007840e177c42b8099000e00240f545e1827613ec2f04ebf82164d9a75ec24307320a9a559c70b15653aee0969664906b110c2624205806220d41024eb9855e5d6a75ac3eb01ee0092758c0fb003e0772756c08f01220064a7b4ea38fa201a212cc6ed04b13a86014802b1cff1bbc73f4e9f80de054274dc02700523ff4800850b1f6d3a5e4ac862a9d174e846864e8985ca4d6a230c4490dd61274230493d927a4d1c9a14a078bb6042c9ae85db25950d1e1b68346936b281c2da89b49d031bfc11e837d2ee2076cbb04e7f8f0e190a12cc0270052096243bc029006257bc43b4e7b8ffa1fec0aa4e59824e39621dcce7b08be0ee273dd01308b2404273ac253049e3e92738c253049e3ffa591cb2306da2d2264ec27d047e08f40a8485190a20cc2495cc9d07260e34639478b8ff25faa1fbc2a907ed18b6316878b05ae24aa474c7750ed61dc43b188e89bd737ac686410d824a0432736c1270a16119c7364da5870e3692732c0c9274539761c894d690f704f443d4069827601a271dc77921d5275e37389d68e1b1e043864c8d87563232713c6fd29e122fe03d88be90231dc4408446d893a11b26f3c7fd28dd341636b8d049bcb173c9c648738196) (ReplayFast.packedGroup 6 0x15d602d80570ae9331e7998e6904d501ae035881f0add1a5eb8b8696931b3a640e4426ba3d205f40b8915284bb09ac12e49398fce24e247fc06111fd14666678cc70d123322228d24103650fde0b581611fa504fe09f8042846b1fe431987b925aa04fe17c923c80d72094395881f00d61c9411a813f2ab20aa41fb9855011908d609f806b0e4a1fe409d881f055228042bb843719f2123c36786db046a4a7415f8078846b01ac392813f0276207c2bb8cf90db61b3c5008437091e511403082a90ff20dfc07d801f03fa30fc03c413f80d61c94395881f046a04fc36d85191402263209fc81b158e1c943fc955905520fdc04684512ce6124413a826d027e037211ac81f00d617c440a881b158e1fe427e813b243615dc11a80dd259a01846b986b7076e449a6b9c13b24360eec6b99028a24f0f1c1bf8eb7247944060ba817b21992b4628c8f12959f4c140f04ac78c4e207c43d406b903e01aa55dc31126251ade13b92c907b910f603784dc843704a4988409b84363bc2035c7f90136205403586ff0d6d08d690d8577087a08d235bc7950c6213ec1ee865680d7026c30c872b00d60aa440a881b0ff21adc27e84f509f604ec2bb806115762b1c567887b078d2b3e18082f500861b2c36e8278958f03ec8938019255d2aee395809b0c321adc09d80dd259a13f4035881510361fe41e285f515765a6c9cc86cf0dc211541ee8b8895774bcc07194651d3e1c36943902881371fe439584fd09f6026c31886ff046a56f432b84450d6a1ee41ee409b8276047429e8acf104a0aa4500921b0aee0154030944510f6440440292b92d22026c74c81b3158e410c5e88ad115761c3454e52b9a5e6038c95c839b29c14b2636586dd04f90f7609d930707ba010a567c13b023a201429e83c5104a0aa4500921b0aee0154a2283af057e02ac96491050356026c8218ad1159e2aec54e870d17a14b2697980e3075e4ae2961cfe702ca44ea8dbc01102a140a68db816b02da40a28dbcff502de46da95cd46529c14abe0468276a53b1b3ca4e52898d92601a6c2c68f0d123612035c7f900d6186440a82a909fa04ec2bb806106fe03ec00c9307011a0eec75b52879cd616b47284419886e106292bc25f28f949060d38e50813707240d9914923ae420404d91dca47b04eca0f4a41839206cc339406b8e562094154837f077a0e9c5f98939148209d413795412d22550c27e84fb027603ecae986530aee007c03084370eb228640d5910503f62b1c035904312312906412872b074e2fcc49c837b077a0dfc15484fb0276280407d92f32ba608d400c80a7143244140d58a410ce73fd40b2914887ab1fe4bc592cd07aa19ca6e8c7051ba1481e39382a4a3eb4d6c24851018156029c61f801b03f9240e5c984a11735185648186149ff7330c24f8c949c7f3fec87e4317a202490c18b9206892b09cc24a487f8d9e21fa62ad1f524be18ec92b4c538e5631543478c529ae739447358e3f1ae548ee012936507b138fe7288e6b0d1e1a242c98e3e9ae7164c2d48d72a4371f9c7c551ffad5a1e540f04f59a3923fd48ee91d108be3d6243bd24b24e247fc90d9241025221da910c18303024282170c6e90dda0b82735d7f52ece39aa90ac7891a19449eb56852f224d45c631183f6817302e48b8520d82f605e4850520b824604a48864f7380663dca8d4d1a902ea05c487d51a9a2a205ec85d51a19ffe2a2a892c033005e4492882c1ab036530a63958c37093e30a235bc4450d6e5b1c02e80dc9483410c52043d187b6078c1e8944ca1cf080c0ff8f4c9f7b048c0948fbd21ce44148868e1b220145d68d0919d235245d470d8fe4a307105cbf85181806200bc86840b9817e02e28b8c0b9018602ec7f750c3a32246640ca90d2999f1a0c3478ccea0871844302928e9e7b0d4c3bd4f339e6605c40bb91329e6743340be91709d33072c79e90c31cd31cb48214ae5af6a5d2c4694add83c609dc74c8f551ebe386c7994ad980ea124a34ac77f288d1a46111833c840b420434890e483672b9456e868915b1037621b93bc80d745248c590811bb6460487291c923a20374035828d03660c5c01483cb04091a460c891c28d171a4434a868b1cd12b1e5638acea20f05ec88350f3a1e6491488d8315242943ce8c19107061e43ca8c1c311062e482a5d0c311062e460a563cadf0b262b1a0d5cba103552b963478ae494832f445458a7914822a742008acea40b084c1039182a403348477e8576a1873db48375043a08605c40bb912aa02f00bc80b5065a0ca05e486151f9830240f20dec1bd004925f6828897d2235410e8b6817d218d3e5601790429e7702fc7ca41ab83563cec82c8191216947ae18790d09f033e047ca51e9a17605dc87f51b982e205ec0be9166a2bf5a7c3dd8bf322bd461e828872d20ad457e987853aa27f083410991749f03030c7c051278c6e1dea878c20f042e47aa462d18d0e5a46a21eac3d50825214e014863b0856231241bc83710a6551a875c65b198d410e019803121e1405e018802d2085128e25193909f3700bc7cd4ddb9bb645e2809d09302f6411a806c76b1a993ff67fe9151032242ea7fec18b030a43ea7cdc02d207d3d8610b8f609f1b43240bd91649e8b1cac7a28e519ca22f4279ecf8d10363e6a5d0cf3b1e7a05fc0bd903c81833b645d040b99ffa))) (q (ReplayFast.packedGroup 6 0x90c04d82aaa09f1ba41a55045831a41da76cced907263b6a7fecffd20890bde17b96889e5b40fc14390d096e743740c291408397072c83381792189072e0b98171209d07260e581c916e605f48fc4f218422085c7a6930d23c13c3e7878f2d1de6063c7904b2d855e2cb27f7ca5d0b8a29b245ace671a46313c45a8e5a9b870de497944199fde10648ca4927924e370a7eec929268e1cac1d3980b105d19ce7ee8672a74f1cac417447f8356120c23f966aa71b1dcc02153478aaa15849c685910a8a4e626f5c7051bd5486eb7797768ee71d943b95101a92244020e5c141039536ee2e48dba9db30e1476c4eb98ba6536a5cac6ed1d71211603a8b948ba3174442250f1819a486a568cad1268d1486369852096eb084c8784821826e2dd2408c623104113863b58810889b113427053a58e1252ba9a6c1db2699000609380009ac708e4a384005805200123d0c7a11ac5134e05e84d28013030c004440f8f7a103a120c7fb04814e8e1f3979ea48b0f9cb8d52318ffa48c2883d10724894e363db85550b221fec0345045a11641140c3905c9e1f3c3c0bb81831e053c3e7bf81751e1d100ebf18403208a05ec8384ca7994e3f021a2c38f06894dce1cb838f1db53d961028f631ec938569b99238868b38541a25373af0a46420f9c1f305454d9e06a84c2a6bb1dfc6864c8d97a232346fc53498196550a9a3c6db0da6124a21bc43708294d163fe94d8a6833ed412890cea67f3fa41289178a65f0a1c80353179e9a57248785311ad224b1c91347738ee61ddc09f51d1a3a22a4c2d88ab4a4f717dc2fd844f2d354236c0682409b4342342d985a11b4149de88b816f1f8d44fe89f9173041e4632495c92b24ee34cc1c28cdaa4ef24ac6074d919cd616d46c2cd851b21477699c933d0641475631a86330db61b4cbe85039a4de49dc91c5035a3aa40d422c9038a3ab117422f927aa3471b2436882a2a2fb47748cc872d23a93bb68be8eeca29344dc8a4872d2285231646291a2a6174c2c0b0816b1fb54c2e8a381651fe5498e8ea845d1fe544ce3969132a4bb49740b3816d228d49768da816122b948be91792630e5a4972977ca4112721cb481452dd849e094c7ef52d782da058477f51018096080416f830a86c70dc41b18cf094832904880415981c656e416e8158a5ab0d4c1d052cf8fba20ba51bca371db228d2961d3512d354ae6af48f2e97472e94250890317860e245d141bd807659e420681bca55f05bc0b38fcea50f1c14655924baac61cca469c6e70dda234a920c5ab0b5a2f047708cf0a47f032ca1a4d919b2236228e4d1c908be3fd290dd6172a9d46de8db94e0a033466c0b59018a417111498d520189b216328f4cd2306ca313a846cdab0b3636fa11ac2352f113e962da859f19753e4687e923f032642327c7cfa51f2102fe05f8f8e9f4b3e94bb690fea3a316d42d98a8484d709acbbe51a19b6605528bec45d08b23faa79eca0b1e7945c684c8179222545be6c586831b250a4e1c88292a2a750d4248512d9922025c5cd4f71837607e205fc0bf1ee13e0611d827a9e773cec7c04f79866e0c2a7b6cf6d225a05cc7bc512da0d205c48284f599eb2431c834819122c53d668968f5920a144b60c581852235449e8409149030a4392882c47d092142ce85985b52166167c56551019fde05bc8d850df95a23ce27eec16102d63f7283cc4fd027d15de02a80510aed419624293a6a09b41e4832817302e2413252bc597156a295c54245978b2e2a242cb85991525415e112944e9def3bdc821d04302e605c48225043a0e206148694f6da1be41ec0c291429eb3061c8504e7182f605fc8244d73904a24a2664cdb324791c36386815495b35bf49f8815326b62b62663d10122d205c48904ac7a37a437c0c39142931b46440c3913680d701ac6b988250e1a24a249cd69502da05bc7f1470d89b25e9a20cc25122f908d67b68cc920ad036eb8b934a800f0494003406b9ae6209440f80db00d60aa404840db958e036c40f87f909ea04ec07b8235104a15dc02a870d08321db43b48813102e24e4a7083f692730d5c368893888331c3409d881f104a15dca22805524360aa411a95cb01b603dc3959171158e0f9c03587f928f20434700920101561064a70898c8e1b04ec40f88250aee511490d8235158e036c1f387f9102a04343864939ab820d64b8c958287ef24e40b683f692734b0c0b3816f1f9510660d99028846b572c06d80f7027613ec27a872b103e45c456383e709d61fe41838235083220941dd8379127215dc32a8055250e441409f881529c23d64b488cc7208639c454e916ea20b57a4ab94f59a3ae477487291d10a1a3d62859ca930b422a22811d4070b193f4e7e9816d02de3fba7e9d2c302c24562520c16d02d6408a086c4fb0c620f74b7040db904a207c09d88ff067a574c27a84fd027603ec07292d5243613ec40f8fd300320aa40538ac700d623fc75896e125e642cc52080b301b61fe408688172bea48f2086c1ab220a2a749059043225a49c4086924aa16704ec97987f9102a17d49cc923c9fa7188c5004f73a45e463c0be90f89e67250c4944e9994460abc51a45218dba1482734c23b128935ce40f88250add2a767ff91a1093a2a72003c315000d01ae412806a99f304ec2a24ccf805e3dca664c17d216500ce019802f21b9) (q (ReplayFast.packedGroup 6 0x2c41787db106216144a195690a8a110ca434831896a0e840a6800b10612af64a1961e90631fec24087011a511f6e22784ba896b002c25a83c7057e20bc85688c124b640243ed86ff0b02160c3fd85fb1062053c0a6823d26665194ae0946d090e0094bd883d92d565d82418c6ff16f220c40ed9111157a604474f827e90970d9467e47db801612d485688c1201220bc1e382bf05920b2c2fd8b91105e1f6c3fd87cf02261604a1a85832a822e8c0a794652b82212c012827f09224b6c20686b097472e9c5208ba309423b4c7a38cf29723496c1e382bf055a5ec4a728c0a96f32e445bc4c0ba0122e9c46085b723b64f9c1f387ef0f6a302c77050ad801612d4800c82f078e3b1c3f694510a89120624085fa896b12d446085fb20021fec4608583215a0e8496a814d029e506c704961ea15b1ca444e4bdb8b5a169c5ed4eeb9dd6262c3079219050e42b28b7c16d0b5a2bac71692031d09400625a88c1001620bc2c083af0ff63cf480094510a8a015caa0827705f63e2497790c4a003002c25a882f075e23042c08f3d01c616dc1c187fb07b602548b78277251232740e182fb0dca51bc7c494e707324bbc800516f812a002c25a882f1182160407185fb0b061fecaac8e9f09220d4c3908f891eee4dc42d685ab22dd4dfe3069196a6e316b4943c5ab1b2d3cf6071961f01f65144773805d00ae0fc4aa080231e793e263ed87cf0ef53cf60f082769c5309f411c83a0896b002c25a83af0dfe1fec25d96b9089e4a2444e939f074112d60058ec7096a1512191d7e90646380a25ad287001612ec2278ec709320e0c0a087fb09b2250c3c894510b6e120423d80e301f60f6c3f695fb2c0634a413b8f570dca070c17d83991e7a539c3e79001096a40a42d69644896b12d47c4895512ae24344358e2926e216b456f53718d06190c3c38ae69c534dfc2d68e2926e2332a9bfc6830c861e1c6688e2b26e3069c95b5001990a40045b0890912aa254c486889b26e22bac2d48a8ea6e34dc42d68e6ea6e3190c3a88787181239747165287801620ba940c05b26fd479e6558808a3b720c47708b91a96e3b641b38b909ec33214a598aec871332141c48f60a06f616458e4ebf95d638b475f8e0aa02b1a246754ee19dc216a469a436ba96e2bd476c836b172331dc5c84c0ba50e12847a34ba7974e302a804d4af0c1a183c8de4425884a4a02800ce850b5236627e2d0370c223fc27bbcf7723ae18348ed484b8fb608944254f61872a29f212ad01d1f8a0c54804424f849e405412a91e6849f094c12790009db705ec0bf90528183030476d4831946620c460c4ec58cb63fb25f0c12d1ec12f6609290e0979f2f3c2a3853f17c12f3e5ec8543179d203e655880c896b3b1440744af9ad6042c645400ba98e002c460959526e2496c94a972b148208ae0b6816f0c1a3fc2005c00b298e4a540a687fb04564e0c17b844f13de1512115c00b298e4a54aca85fb2db61c6c414847b229e587c6d98baf0e8660843df400ba98e136494a814d001617ec38d84af096a20a423d822b287a56da8a7c2430732453aa1ec73f2e394dc637e82cd26e217eca1e54d3aa96571a9efd6f527bd534621d843507b1532e18591110ef21e8c2c554afa4da18448df4e0f9b36168c7074b0786ea2c1a8a9c3f1012a016c8a953dfa7be52baa63c829298e1d1c2d68d9ea98f16b49efc5ab249b33c49268d9a80171364b8b85850e86115422789ef0d3e580c3ca800b27be4bcaa5bd3c914fe0e5c5d554b18da20a92704ce0929220092a57c7471b3d50f63fd858511821b5ca1e54a7b07a2eaaa4ec97315dd52463ca83eb28a55226b2c806f2c3152060b591aaa8df51bc2fd547d9d8e4bcaa38c25122ed51be04a8f5702a2580c03a899a8b0f162c2c39469889e17eaa2bc5ab1ad151463c89452a89b16d459b544b8b6a35e2a07c6f50e794f8ebd8830a84574ba497e822b1b66087435087be9183503c4605261a7c649824f7c05f13dd4f7e0ea8eb4a4b74f7c307861124b5511e88a81792135511611d8024a87b5b0c94e543b82f24472a16c0e3302150167738e0907e12306a0288c123b14e263fd9388a81f1804302860323a55016307861125150c160e88304a7c7180430291b2a7bf46cc30691b0a4c346d43079260a7bb168471e4f81875637e4b768d031f0237da9a3d3471a454f2e83f819121c50bde39b82f6956f2bc45408a6d264a2ada9afc6fd26bd4eae06f93251c1925ce4b98a7ea18b16b48624e578b2a16b49d54d3598224f2c69a4cbd9cae347c06f8cbca7b716b41845347a68e399a9e9d0792a494f3e6c1808716e147e63de891a94cb037c5324ba7a3f20e3c5d3532fa65e0a141448fa6a65f4cbc7d6505ba79e0a14144905aa79f418c143914c9dc32f0c7708cf2a77b330c72d86c517e94eee6618325189d4ece0f1845f08b23a927c0c34b17a50bde39f86e285cf0b9c17b8f80a0bf42f482f817922711d4e5b78e670ea6348cc148cc2869308c41a453ada25605ec93753ab9c96529c727534781be330a99fc0350076123a8fcca7d071a290a8f0d33f23211e664148798916b22d45fa50dd8036609a3ccd0dd0aaa3f742d98798a1bb15547ee8e5f218b169c7054ba7872e2e9a833ca8f09362a7a605cd2f15da0e2c6054e619cc23a142d28e0c852b501c14a409b8e4e) (ReplayFast.packedGroup 6 0x18dcb0f97730a8a1b1c1854471a7321ddc3b087750ede1da4317948908e220bc19b95f70a8911c6a4486dd0d965d840eb86d310525d8c16696b92a821d2c02d894c801724a427b8471001634dc2278943264111c627b925d1b9213dc00589292642053c0a6971712864e0c01286cf0dae4da42388deb169a29e26f5ce0916f224a49909717029a5d8c6f5447192861b5c367972b2a8211c457b4ebf847a5d8a731cff31ed23ec2730d0a5223e05e48e04e258ffa0e6415f9459078e09dc94e9289113a4f426e4c00b1b9213dc4949691264138268da816b204d37ae417940528a10d263c483489b9313dc00593211b5f038c8db4d379b5e389456b85d91b91342e4a988e312aa24343478bbf0ef261ba611c68f177d302e3c0868f0e0a6054a9b8955063e23d4a1b83c696f32de41b98375161d2f5e5eb837506da2c925ebcb6f06d2348a5d1d1e906da0dcc610461f966e187c5b64b918dde5f3a327c64f17a12c9e1b6904e8c9f4d1c9ee85a11a2a037c65944f789ee002c93d932089ef193c27b9369001629e653c944d0b6a0dd46af8c811516042cb654a7996de388c56a8d811986021c0858fb502da3efa400d3470fff16d46738d8301be32023f6c741078d16ee2dd8d2514f20e5463844f78c9e05042db800b0fda24a43ff823d0bf64da49c48b27264251941c18e81047a0b741d783e728a61fec13b827d03861b94a25878709ee16d46c147ff80164c843f683e70c9e002ca2980f90ffe4e541f683e701f2514c3ff82cd057e54040a085b7075e2c9c5d2944b0b6a61b43c38d7d1bd6360a3ffc0e30ff609dc94481db06020f1ca378d288fdb002c99089290c9e160c400823d0bf64e243ff82bf2d9a0b2411e814d029e38241d795c106ae00940f087651e2a4ebc13f87ed09212c9e7118ad51cce397c661870502164a6c483c16d2d911ffe11e9389029a09dc9448c9d26664c3448387ff0732468a483d451105d2006327800b120e20024c5c36d0695241e15f83a1174a20c6c36880fa35605ac80f48018bf64a2440092f300be017402b8ec7105e3cf497e883090031bf40718c9c89ef0f6c27b86430f3a2f5a3ffc095100212448a987ff28692006b018f350fff008c02c81e08c9f24a4b958b572ab216dc0058ab5029a5194a56823d1d0217ec1c193892d724c841f387fb00de514c56683db0c9e02543ff80231336262ca8b81c3164e512c37787871a6d1ffe1ed864f012a008c4cd898b2a2e070c59387ff1002512c32189072532203c3a3c7471b052c9e5938e6696f32dbc1b78c4e96af01bc57b808c964f397c72d93bd0d06395257bc05725e52ad60718e9e8c9f522caa04601a24605e4854400b8c9e002c930925d0c0a180455a464f80162bdc9308b2702de193a593c6050c0205bc7f84af780165ae4460400b801617da566c0cf011924260938908956b059c8a2498bad8a4412484c12d21a9234e09481232211093e12791f7159a48b235fd147030e438a358c6ab1dd61844306907d050e4622327cff30c1e40ea2c3c729054d12d604a832725b10c8e7f08ec51fe909863b5850080170984191800b0c9e0c16756827389b25fb2005c26106464a5400587db2d365fa42d685a7218a1c146858b57156a2bdc6f0426180160c141308f672bf90986191800b04e6193c182882f118212d4a6582fb0b0e17ec3b584e704c255a2327d25b04563f4a25ac7fb0202040c010801f0032039c072805f00ba015c2c58f8907de0234bc18f5b03c10c16005832304e649ec46042738ff61f6cb4d858b0ec61dac763830284c31feca6583052836098413980fd2a2e1ac2240cc4301190c8e0058323105e11ee19b92ea86d71afc593836f18450c8e00584b50c9e0f1c23d8323029e0534ae0802529220dac77e854486d752b4b0f432388f612d43278323001620bc3c790091182160c92d85fb2f0e0dac3948831108a1514b6c805f082e59fcabc447b8646193c1e388c10b06002c41784b50902053c0a695c10bf6009423d96cd1dfa4c0c2a292f3275e4c1436c84908903002c25a83231182496c32790090ff617ec240836b86d65eb457a464f8016050425a8323105e23042c0864f06a61fec7c483af11a65cac97748d3a4b645bc64246ab93164dfc8ca464f801612d4191882f118217ec1d783830b0616dc92d81410ff60e84bc387290d5620c432788452db2038c2a28e9f00be4bbc34e841690631e3cbc387fb28a20fb40718151302201d44cd86452cfe1fba355c8c1090217ea327ce61190a24243d5895311ce3afc7318375164d120639480e30e026042191c00b064640021c4c3891ec111ee3808e8886470ebc191800b0fb620bc23d97170b0a250c27395690d3a1aacb5884810732054400d80751f5e5bdc78344818fb616143bc89432e2e0e840ff814f06aa5a940e081d52c3d11ee005882f06465b6c24085fb08f65334327839910623b1c2a24831a8a2038c79a815100b2006c03d951e8c9f20bc24087db07424b549cf8ec70a8a5144979864f06150c8e00587db096a20c44178399064616144a1877909ce55a40a8801b1a020c2cb0f432390620e64bc3800b105e0e0c25a8499028216dc5bc8b9101c6587c2a288d302a2017400d81df27c61a041914b919cc2321448487ab12a6254447392ad1d7e169468392a316a52de6b0194509063)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x524c5d3c31719090dae5d3836b0d51429628d90a48ce71ab40d9867294b72a545488a6f01be296a91ecd95190a2bb406f8a7c89034ba400c8480a46f06ac48cc9190b2a16b4565520f8e365b4c7f14c39850a30e2876c4fd19912fa611e945e862f43b418b910f062a483a5d6c49f10952c56aeb8b1496cb2d941578be8965b2cb45d64ee583fe080402e8ee4a4231d8c3b8876b0eea135cbd251fd80ae413a8c9d031246e09448fe42e78a524b8c98382e6a03b46940b5901c842f14dc04a85008423085c10891eca1db0c5c188830f21d945ce97583c68fc7040c08080570fc5406628d923ca02349045d24ff786f65caa429d01922e605ac7fb8853202145ce8b988532325395e807816b232130966128c108c9f395c32751eb87620e9c1fb428989ae14da142c2850511001e92180072449477e9079225050e425a8e9c20d0426081c8ef4fff874e3ffa61dc7fd2fa5307636d8fd2909730744258c3aa38b098c13a86e2a3371d7c3b18534962b08e458a827a800300bc00051978a6e1d7c2804de98b6616847038de8a31b40bc0b591bc8a3f147c9f550eb8aa24f0a215d19b21d64a342159278962746348389197162600b402451b1a362474c21491c4a36310b421391c6a33710b48d84b15a9be4c541504b13a32e1f1c8cd4b0796262c545834909825624228d8c427085e49fa8d6c04b262a4cd2875c429086249f2252c42d094a4efc2a64561842a5f122afc5610abe018a770c02f005a412257ad1eb21a912ce77084b315e9315662a9259242243ac92f51818c26093a842cfe728e2463a003d097221e001c9074289851242120e3c1c71c152f4e1d58bd297f31a243478bf89fe74f6c7f94c37885a576a2a6c42d0a9921f6ae0887c985330a461b4c3b983a30ea844c4350985134e8d691b11fce46042694c39ab8a4222614c5ff185230e262dcc5b1b294fb609b941ea7c704dcb4153dd8b5a515a9d2c5ad27492be611e8af898f3127c63c53d38b5616546ae4db5a7a634e42508db4a7a7127ca8553c98b5633ba9decce101be31ea9d2c5ab191149c62ca8d1a899f126c26743bf9a622dfc6ca8c0d19b20efc73e4ecb8f0a3b2a65bccb71a2d47c62d58b20960f0db45834c25a3e22eaa5c3d4a706e60db45c34b0b961649c2589cb151626309258ac36f06ca0dcc595434985b20d2247cc8f906ea0dcc58a533da67a4d0a9cfd67527493f8e047957d01213f3e7f1816b02c23f3a7f1d13702ca3f8a951d39f02d64a8a9cfd39f22714e9680d816b233d4e7e0b28fe491971a24465537f8102096a9b8ce31064a32ba9afc7ad0f62334a656c7a919592d8e3bf88030b421bdc5b142378f6208da5dac5b517692c2e1b9837516154d661eb9696a5b7570c80f48f998d20dbc5c148ab899a23e445552d598760dbc5a44b0d86ea0dcc58652a382c23f42938cc4506de2d72935c723054d499602f869ea4c30b2c9ac525d817a013212dc6ed055e08bc12d48f992a2059c47c4cb781be32da656c79f0f5632b2916c16522ad488e7359768a4334f2469a4b1386ca0da458946a583ea1a94bab52178b3e367a3e4c77f0f9147de377873ca3e32e7c06f8c0ca3d31bd46b8434b86da1ba499c834b23b7254441c83a89b3b16d46ce51958b6a35da643c5b5190d30761b9836d183938de1b68c1e97cf38dc65993ed17cd24ce16093b712665c14aac83b510fd232ebd588cb172945bea2d94631b654596465872ea2b322c438f93a4a2a7207c5e851238e425d5a09cc45508a604e40124c9199021274648474d8dd61d322a3c7690a8d44262d08be6a20b1a0436250c98f6a1e3cabc50c78e4e185a862c99b215b04ec06e50a9a73224a2664c7fd19914296afa93d2a0d707d4aaa4c2f8b6a30ba7c1c2131f05419e0b58fd48383091c17181c0816b491c05a911ea09f55040468073240120de0168836816b0c5490b4007816a001a71cc5a11c711aa63549224a077455c0b2901ea04f168468a4f219fa6162a5bacb751e4247c410692228fcb2f4472887e4a00316d46be4fff86be0e027f9ce390b42397a7e9c7fb0d9e1b5cb604b4da276062486b46bf8d7e2d348e04faf9bd644f40ca90b49e4308547904e0fac0e3ca26e4d5a70b151d868ac924f030e444a2d1d2c91e9e09da2a3c7610eee1dd431742238446077229fc53f0b4616a46f085431c1d14fe29f85469acf017c02b84c2958f372456345479a96151c6b34f8d9ffe419a27bc4f7228a46fc0c390e09eeb18c43ca81129ec33d847ba911d030a428a7bac1870316414a7adcf5b1e6a061c82a4f69913a08e4af94bd58ec21da43f746a997aa47cc7ba901e8d4f1aa43538062887706dcac243d388760f4a7b0d06b22ca06448644f5b83163cd279ec6cf0dae1d2a35fcb4d0d7d3cd68529167030a447a783c48d2dbe123a770d27123f6493c8178e1b24c931de1c88c769db7108c218926a952f3b6c54b4df59dc205d46fa4ee1a2ce05fc8364b4d969a3b82775c2c72d993b868dc90cb03064302762d2892da539a636886d90e950c8e0138323136937ae0c4818f21b114fe2a1853f1aad37266e4817502e2446a6e4d16302f6431a5a6c17502e2447a53cc17302e24122363c7fb089e39a49af44f7a9523e32238c00b0ec21dbc3bb87750ed218bc2c8800b08e24e643bb87610eea1dbc3b4862f0c62) (ReplayFast.packedGroup 6 0x98c23182b911be12a2263c74706f60d842db914f03b21c4c9dd85b50e7a1bdc59b441981724bcc09080572b724bacae9872b00060d341bd83610ffa16dc8c684c7286a597414188d70e3a468c89286fb24b22dd420c86ab1eee16b42d58d8b1b3626f4349941c88331d1c2008395083216d464044199b022dbc6278e550832021c0e2817b1f6d131e8c68481a29e0d261a485ad0b562a4c215cd9f072e2f021a4cbd106920762200ca8b0b6a2b521a4c747072e1c4c545940f15a909d623b82f684db029405685ed055107ee39a873b187507665db85b517e904e68cf8315230901ee00d8011003208fc0ec4003800604e4794807b03f63f8c1fb41fb80f6000c49482cd03f620bc2f78819273209b20fdc00302723ca41fb807b800624a43fd80e32c3e56e42a381fb00f64bcc55a81411e5204e44178b070be220646b398111482496c3728c29170a187c1a497f283f71ce43a0981080f7038c0a8807b12521fecadc92f300ae017402f858321ba5e1c55a800307820ebc79481392ba60afc16684c5105e29042f785f1103209d4209871524b6510cb6381fb2052394492043d59932467219ed0a71ec6470a13ac275292504e61dd80038006120409c428580be018419e4275975a2e8a0ffd0bf02f241820fbcbd10756353c5e98da31a0637cc2008dee8273000c1e183b725d60fda044cc8f11de2e1a001c139104224a40fb85f102724dd456b93670bde523c04487fb1eae4e6420983bd0762205440c8275160e574c9f69625026e052c1dc84ff0f2a3ac407d804f018e4a0436786a92886000c84681ff24820c5c142890318a909d694e969b010909be056957d015504e656b8089125207dc2f885ef0ff63d5c9cc88151032206c1e38361070204e43ac884d04ea09bc50c8f3b00b6016402b82a90826574c5698103283e06ac0fc95bf09fe1e54440886121ce10ac1ea8a9d036643cc43b91d687ab36546428a4315d6131c5474139a73217c42f787fb07721b3c37084550fb621fc3398a19187e34ecb3183b5261a04e402d83d50c964c1a339d5d310fe4a8c056804b035634148e888530ce62a743ca81d321e64c1c01293a51321214e7808a52909b1fec3ed91c52dc50ee69cc87fb2d36162c3b197a4811356bc0fb808910360f1a044cab5167202e456b90dd1252160cbc381f70be217bc3fd8381049a0e9c40c95d32c3e56e497980e3108a13ac2a3805f00ba04840a8981124ae104c03286ff199e5b1c1f8944316ea10ac76e81fd0772022499d43b981720ee44294089907e2134a13932f02d602246c891c896732b5c494946103ed2b5e41181f6956f27b46034973a12e443c0c2915692db1fec9cc8fd32a661c6c9804933830a3eb2477c38d296e0dcc59c48d38b5a16ac45ad24d1b3d19b633686ac8fff5504b5c955900b65fbc789477d956e16b4a4e471781a24e647904263885e10b47be41f783ee038c0a8807b12521fecadc961f0a8e4bcc02895af04c617b4005882f27120e02131c1f701c624a43fd95b92c3e4bcc090805d00be160cad782632ba627bc417815100f6151c3be8716849f3b8492d95db049e4cea3bec15100ea006cbc382830e3a3c44b829811074e2c1c0ee873b0df6290449c8ee120520fc476e80088e2f0e841e3836107021bf43718717202240245e887ff11690b9e48488d317b246920fbc2632ba624a40fb96250202040c07380570b1647ac2279407035647420fbc263125207dc1d882e68a9744b484b42e7905e0ef40a580c705ce013c3fd854b0e3a575c846454b960e404481d42e7a53a5a6a0fbc26305ce07dc49484d9105e098c37e854b0efa21fcb4d477d905e097c112805900c24e642c59389097a3cf22a5ce29078d07de13181f705cf0e041fb423b842608348f641f79252136441782630ff6389c1e381f70b164294a3441f79d6e20bc37e87fb0a9608ec9db82391ac607dcb828479064e078211dc82f0a960d8475b86fd09b2574c3fd823b0b16113c43f85fb03c23d0c3ca82e684771bf4ae985b70036007c11d80fb04f64e24b4481d30bf627bc05693ff03564a8c3be901124be40245e88ad715aa2e443e197e08a973adc41787fb12663adc12684d909d620bc39595d30ff6465c0fd927d003203942c592a31f9e113c43f82130bf602b40f08503017e405c0d5879505761404971901124be223cb468edb121223bc2a4854b267616b44b9896ca4fb03ec02892c2a32f3adc37e84d92ba6008c00f823b01f609ec9c4805f03a617ec20a83f1232d389e37e83a71c512b4e00d801f14cb55bc046447d953a2b4a131c9291fc620bc23e83a704c6389c93e4263956a3f8caac93b72ba620840d582630dfa1fec319871727125b042fd805701a21ef4081907914c949f655a95592ba620840d591d1156a3f8c4179559276e574c41081ab0dfa1fecb4d93990dae113c7e985fb00b603443a586b30f2a4064532d011110240245e88a6515ad11f623e8e2780b20174b07447d8dfa20841e387fb1c4e18cc38b96c100ae034407d8327003e078423e98649c4f20841e383a10dfa389c11c9822a4f33f740354f2981a6052a785c7190e3617e2753cf291e160574753525fa4be3f640b59144a4bf05840b28ff084db09b4067925e92c710b4309896310dd09d613a925f9ea25b0291bc155246d49667b495c8a483)) (q (ReplayFast.packedGroup 6 0x208c2fd434986f2193a195c3bb011e208c2fb9399011e000c1bc86d30d9618cc31a832b0e965ac44228f128657023c3b488230bee1ffc001837906fe078c1ed87750eee1dbc31883e7083a0c1c5008ae50c5e32340d3877c811f0ef4047430589be5fb20ddcf0b2f91037606e87be80e301c4c0941a9921206a4322901c827f214c253409b9f1a11f2047c51b0692000c17c808f07ce026c40a813f0ef624a418285ef09b206ec990409b9252023c182809a837714fc92f409ba97a000c417872b07760e9c1a482f905fe026c1bc83e705d23f3c951821312321b3c2278455094e145439a8481015a1a4c14182b90656223c45183310376200248cc34900060de4b4d8903a7be3232477c4830975237e3fd864e8a371fec49440738b5601ca1a4c00306f20be41f381551cf616043bd8815069112d6a4e8af2869339ec00183e705f20de40aa85810ef6038c1e7884501360d842db84b50a360e9c1dd882f05ee4ed41a4900910ef20045e844b5905e0eec2fd8e7b00060de4071809b07ce05541e7884506c216dc1d382f7276a13bc25a90ad28a63e041a49008894f3d44253484d94e2037c5524773909a525464240dd827603747c5867a8483009c5f041bb8b5a16ac67880df1b3d026e36c86df0da2023cbe483bb00060de4429877301360be417f808f1046205495181bb006a1b8436c86d10ce6519c1208928837752f44298fcf035606ec15083b91d3232120ddc6df00060f9c3bd930710a61b8436c86d1007206ec43b8241048a0094a06936507ae17d41818ec72db121de36f94bd10a606ac00183e7260e1b847b8972f2d362462429c6d90dbe1b44a16484d990a2e3453e47739036026a195c21305724f5c195473582521912349c0af0172120c053409b80060de41f3809b0c9e1b7ca5e86e10db21b441b0858b2d361dac181805100ae090403c8f81074e06ac3be409b8db21b7c368800306f250b2047c37f000501ce2d68cf11b3e4aec5e040718ff64bb2001c003013601c43bb80732afe01c436e8777000601cca44835c80e301cc349809b000601c41cd83af011d01c695e8070811f000c3498073013658b494a87fd105e17e4785930101a2483c39d8af91fc501ce001837b0d26026c1d389fb011e01cc6e489288d531db43b9469396ae026a263d33b162508163588bda81ff3ea43968204813703fc3bb809b00061b74ace40ff81fe10021dcc3b906220c3c7dc90b902ba43421dcc4c7062a401c8c2815d229903fe04d800301fe04dc07d82e507620ef41ac40ff81fe026c00187fd105e0e6c40a86932eca1d94a0f809b2ba606ac02b9663077224a2349d5d3013606ac13786738be224a2325d28904ee4a7499981e081ff208c001809b01fe1ff432583b106b21d943b693ec8cb72e745cb85431735192e07f809b07ed1916092812d21c1129e2fb93870bf503fe04d8003074e03fc2fc97bb094d152e2a5818702f644e22a5d0d502ea42f227fd1a9131a434a263d0d91f82057486044a7aba603fc04d83a7077a09bc240c1ab0801115e22b87a50f562bc222bca690f3e29b207fc09b01fe4acc49440ff8136000c1d385f7089e03fc368974106bd03fe2fb844f0e36026c00187fd0dc64a4c02880fe8857417c2159073030a4352215c17302e2411a1e7c07d0b06054a04dc3cf01361ddc36e800306ae1ff41de824e879f000c04d87fd0762093eafa85472c3d07ee96a837306ea2c220f2c40103b216ac2d6842a83b31d1c1cb81d8813756bc00181fb03ca587c127917325e6014402f95b901c620bc40c84811dfa509478a84570136505c2f89512813756e4b0f92f31dfa509478a95c100a2038c04d92cd079e0094add892888af1ff4b73864507d64a4474496bf08ae5f5a240c00303f64bacb0f81e5105e2064ae98815049e45cca3e8a412b824bcc028805d00be56e40718e2529ca5b340fc87791e2a1204814978b094e5a7cb7944a78006570496c91f50bea30a42c1933324463d141b98ba689035b9c98d86ff07d63e1a127c1e5103620ba0f2c1fb25e6014402e95b925d6038cae980030ffa16dc75f8823001607948b987ed058e1ce477596bf02a6160c2f686e31ee2093c47c986d16f216ac7a3424f880256dc92d83170902152a0f2d5b925e60144411800b0a063afc395961f09d6048402b805d01c6574c3fe83af073250d41a98939017e106452084a70bf212a481481e50df60c9ca0c8ee5261e3e54200822b16f205bc3068fc48457496c1158027136a401432d90208457085421780091daa576c04b909a83cb24e48148215148210bc281872b09d6574c0f2822b09fe3d4c9ff8ccf1dca093c0148027064605b47fc424f817e093c99d8b7923024b72115c93920520854520842f2ba63b74127822b16f1093e05f824e89531cd439d8d28894f17b449444198e6e1cfc69441fb877a07ea200c4010b5616b454941fb925207ec001837b0b02160c417881510324d1461d961f0f2a1c020fdc92925e6048402b95b925d6574c3958003069a0d441b087fd0b6e160c1dd882305ee07ec05c841909521204a1a965d282a235c38e91a304c6118c2f686fb24b22dd426385ad0c2216ac01989bd094d131e26389f70b6a26ba263ced51d362762254c41901724bcc02b95b90e56000c1a6900917a24e7c72b8213098e50d4b2e94150506) (q (ReplayFast.packedGroup 6 0x207c0f080c7019a57841ab82a715ba2c1c1b58e450965011e1de800f83ca20ac0f183db0ed21dd43bb876f0d9618dc0238441001e07dcafa87eb0fce204418585a3299e0164175400f83ca04ec023844110561e642b881f72bea03dc08d81e30c6618d40f2882b0f325efc09d8047088215c40fb8201083e57d418382ff07b61b2c275802b0dba18c40079611011e1f9c408827b15ca08ac17e821f107e21e41f2422b82d63aaa10fc1e30c7605ac74a420198ce3c920fbc04701a2550441590a8808f079441580470aaa33e4854404783ca07dc415809b19f2159c023820083ef011c0f283f310564754ae5875903921002023c1e5008e20ac04d890b15a25a62023c1e50fd6572c04786330c6a5efcb08800f0276078c1ed821f2c6220ac3e0802b0eee18c431b81f7008e0ba467c92c5133a09341bf830b2a4e08ac1fa88412676229cab983312c7108ae7aa8ef902be3c5a10fc7e703c9080609d85710db63cca023c1f703ca20ac36d80f7008e593486f41f783ca20ac36d961b2a4a3ce4aac8ad083cb07dc5ea81e501c61dbc2a380fd1052578a0fbc47b03c907d69e3921927a90796415876f0a8e4e642c8409b8136335a0d4c055009e1312004d4bd1046002209fcbd1075621d2048c01300a203f2004c13f001201cc00181a90121048e550884d14b90246048800902460b34756412380120244091813f0006193c7ab84df060a58b4a3b858b0e2e25b43d18f3d00b601643de86b2812304fc0048073000602440d4c2dd2ee255fa048c0090352033c1668090835304fc03981a903774b5c77981671e3906a60398003027e03dc004955903520e8424041a9a4f655641f3871d035227ec0f2809104e601642fc81bb0da2266c15292e308223bc20f2c6fd28ba5c149a88f4a83531c740689300827f002409f87fd2ab2000c16e833f00de1cac03983e705d216dc23985811b661e740d4851525c607947a18baf0a8a5dcc13383b500be017402b8be901164c1412681db07061acc7a6953f1e7607d45e883ab1bf237c46fb8def0f4220320f2c00900de2b34004813f00e60794969970f2e5507960018009027e11cc1f381a900e6218ca5680e300de1ff416e8515288254fc1ed84eb0bda4b8c28185811b661e74aac872b0b6e0f1c8888383095244047a681c31e76333c16e833f05d255fc12681db03ca07d6355925b0576223442485ad06ed07967a68f3b17a210043a3880d12aa24340f2890903ea4bfc26389f11d4227d20fac16d193245c43e387c5186e19044f841e583ca41f487091a523120c5489641e582da511a0d4c0e3079e1ff4aac800305ba01cc1f3962d2d7207d4238412380e658b4091413f956a0022091c56f08e103768c5828d210101c60aa955b26090026411807307ee00241e0807300060f9c00482cd058e048c09f81a901c61fb439c87452d7e07dc185804b00e20374328820103ca4022100c30b03aa012c1d5820119362d3c6fb820586ea0c5a100c92f1d6901c6ac2843b2b8201c206ec00307ce0f7428a80dc83ef5afc16f82dd049601c20d4c749001104fe3fe88de82470ebc004c07300120fda03bc0271fbd002e1b4837514fd0026004800b000601cca56882303ca20c2005c07300120f1c969891f10465dcc00182f5037e038c1f385b71cf60f3c0aa885302a20bdc008807502464ed406c81f50bda4bf4a2083ed20224024c3683490e8d0026071814100e6000c1f383831cf60f3c41183ad083212a44fd813f05ba52b4185804b001607d400482052641002e00182dd00e601dc03a951304da17b4005400989d6000c03982dd061652b4025902913f602e4520893907ce1cac2db901703ea002c281886325c610040fb8323001253e4277879d0401002680b81a90d620022100c215085e2f443a3950512ae21ac0cc819b225a041c00491e31da907de520816d034608aa0fac515215a13bc2fd413f80e6038c73d84a9083239a4762882313f60eb4001872b02aa5e1c86e815100ea036409185ed07421c7415288d70df607d409f80f9120507d649c80b92052085414182b91126233c97d8a41085e01840fa841507e2333c76e80091f7a3bb48ba84ab024a16b49a08b3e827f018c20481fc8247038c0a8807513f601cc238813f218a17ea039c3bd00e5031602a80531299026e0b0816b1d19023e0478f19024a3b5a047c12302523b7a039d4bd0776087c04786310c6601cc356800306f2078c01583a7076e20bc04d85ef02aa3fccab9927908a23d7c7ce8f6b1f32331c4b1409b800601cc417808f076e0e9c195821f0c6218cc356837906fe078c1ed86d30dba17d404d81f70a420a8ca889609076a01645729415018907de2fa86330c6e000c1f382010ed21dd43bb876f0c624e64317942103ee1ac45e78e0e813718c431986ad03c60f6c3ba863724f223fc2bb8c8503be07f487997ed2572026c57281a7133d0cae0398673105d03167538911018a267a10fc0730976120c039800306f20e9c41785f1246d0316309964f02ba3a92039c08f074e208c19585f900060de41bf85b708fa0eec41180c50da618c436583610e96087c1a49399028201ca23ec08f10460cac2fc9399011e0e9c1958823018a000c1bc837f0c620d842db81412db61484039834997a22f2465e91f70ea50cae4118003065617b41a4432b8656) (ReplayFast.packedGroup 6 0x1252320c00f24ad0f7600783dc8c77003c7444637801e3d7231ac00f1d4514b6007852c84e3003c1384633801e20ca318c00f1bcd18be007878a89c3003c2704043801e010a034c00f00d118960078b4a8c0b003cb3e4603801e5e922e5c00f26f5169e00796be8b33003ca3a4577801e36ca2b8c00f2ce5156e00796828227003c0894303801e0c0a179c00f05e5151e00796808a7f003ca7c40ed801e03b2290c00f2abd145600787d480f3003c03c44ef801e24c2263c00f260d12ce00792e2895b003c28a44ab801e4bd2254c00f25ed129e0078d288903003c371447d801e1dea23dc23d18dd11a60619752874b0e946ca44658722243a148c2af0521117e382870b1cf111661b683751651114653a80df14c110ee1f581de88530074011845312890f960e38d9486930d241f2441f9c92173c717441d872a56c220cc1450286346a094c75b025110460bf91028813424c843831520950fd61ba836d14490fce1c7839717510f9671985cf1c9d0f8e56085cd15950f866d685db15350f2e698836916fd0eae48094d4874b32dc7244377828a3ba21b5c00f0ffa36cca0f4295a5be003c06482948693175441d4341993e4eac683432bac6a040c080961f00ae00642739729014e072218bc3172ef206040be9052862f51fc8ec43058f2629ca07fc2351f1e03fc396922127590bf6607838b1a650bd6402937285d70854a1342bd889e5ee215dcb4d02ee05f485f41f78d7e07dc7d791b921810ae65f992f92d3e5d42136c6670549099e67f849d19e5093e2ee8db68497060c7d7422b9da62962112c2250456063c0c1819720b108ae1128df5228e062c83f4225844a08ac822913c845705dc0c09062844b37d48e0421f889e4afc1718624800f001c18b8c391469080e0a08f5a840337249c041f782ee37aa0f2c2db1775033e10980ce83c7170ca4f41bd8f524d7a09fc37b1d7d04f639186a4813b024c04e412b85ba51aa086c4fd021904a63d68662823702dc736411588463962067c31f262d03163b681bc81531bdc1a0409b871e3bd2023c37b1d91003e04d800f008e04f405493f4801f003c062885d008d003e05480470136003c36d87751252161443d85ef105d0316054809b008e080460340a9808e189c04dc76f0a8e2874023c00f0c66011c04d803900760314054981913f227ca054c09b008e08ac2db804f0022023408d409b808e02a400781e307b61b6c3ba876f0c62033c08a8e9108be04fc2ca809b049e05bc78d8073060e1614b0a8d6e822b011c05480cf022a181408dc00f02da05ac74e80731d510456023800f03c61b6c3ba876f0c6204fc22f859f0136093c0b68e9d060e01cc10f85851c6902a605492b8819f579c85440a9822a11a408a804701523cbc08a811b044a18c40078633088a59ec0f18f2708b2594402386dd0eee1dbc36580cf2e9609ec59b809b049e180c18580731e5502a6af4811b044a080c318800f0c661114b3d86ad0e56594406780a90c222612054c6dd0d9609ec9d980a903c600ac4d78b3702d65c947528129084e3b3c09540cf801e18cc31886ad019e24a209fc00f17a218c43198d790d0a35ea08dc00f2e590456023876f0a8e045400786330c6204fc2d385ab03c9045695c800f083a1dbc2a380472bfe4c82023c1150236188c00780c5007600dc0f1876f0c62286c2a381f7008e1a1c12585af07c227f2125c0130022003c31889d113a61a144e7411b822a046c125962d2765092e00786310c6626ec4db8685136507de01d8037001e03143b785471436011c34380390c6626ec4db81e50a8254b208dc03500763c4c0f1800f018a3e6476884591aea26aa08ac1150c460454319863502365efc13390ea82370e940f18115001e1b4c36d86310c66046c7978f271e4a116430c848d1e5611946a08d3f0d0a351208dc3a5022a17fc125811b0aa220b427580a903c607dc9d984592bce058478441f78db61b4c24687750b0a078c1ed9631001e18c431981f71f323e5c6c28d651a86172c6b841f7801e078c318863303ee36147c98f9f07965a1c46d83e28237046c125c619022907de00781e30c6218cc22c812b1b0e363c46e83df117646ec7c941e5801e18c431996208257116425540cfa7321b4c3ba97ed2a82033c0954115905a0452095c2012da504563b785470bfe003c0f187690db61dd431886330d5a092c30e858504da222415e81150a0614d409781f7095a3cbc7ce8203015210a4278812b03c909b6125861d0ed21dd429886db0b0a003c31986310d5a1dbc2a3963518b236f46f08de92571099e36d87750c6618d499692b5083507de00786310c66488c0fb8ae10b5e16646b7424b801e18cc31886ad0ede151c9e1939914162ad49d992b91b222b846c3422b801e031401d8039006e1da43ba86310c66369c2bb8c5913c6276c4ee89df0d0a594cc0c4201801e5c9a0fbc00f0c6218cc703800f0c6218cc70241e583c600ac7ce8ed1005a576a08dc6db0eea4e2a047c55b0f31011e0f18631135a27341f089dc801f20ac0f2800f008e110441496ba808f011c00781e510561ddc31886370fd60f14047830b02364b24a4781de823707943f58777008e023c185800f2a3a43c4b1681d70ace19d2047c6cb0da6079400783c50fce1d2c023882b03c60f6c36e87770c6218dca478c070762)))) (q (q (ReplayFast.packedGroup 6 0x24fc10c89db034e044210cc5d90b862712023c04f00aa005401c84c300a206c401d8037021e14cc42d81a713b608644e24039821e00540278055097e18ac02a8015009e12fc202885d043226ac008808d021e00e40098035006e0ec4101895f1176432c82a90f51f8e0544146808712fe25c444580469177043c01d8035032242c210cc10f0076004c0088035006e086445d850b021642ac04b8185032245ac4af8151073225ea42ec40500aa005402784bf007600dc08785330026004401a89ad1386278445d849d215e025c0c28191130245b49f9839902a1101601d8037021e14cc412893e821f101401a803703924fc44fd810f01234b1c048410f8026004401b80350392054419f93f1002a013c01d8055097e043c6d8806b13c2271c23a89591325043e02a8015009e12fc4fd8037006a07244618011011a014400980fd282221744ad810f2069230e4fd8037006a25844dd840503924fc4009801102a200544dc804f00a2015407e84fd09c20dac42e92c70f3a26fc3ea806b097e26ac374877f0bb2270438395ab02da230a4b0c9fb0aca0242202c04f00a210124adc5b5143d24fe08789cb0bb2279a48dc1912195216e01d8037239e438c8ec88c327c11fd63df85768e3316d44e046a182fa41da00ac6a1002a20b44d846f38b6a256a350c5ad0029126e1d381aa822300ec01a8dd90af600dc24d898f02ae270a045c719090100564b080152c5a04fa00ac823143e00d44b0914f130625ac1cb8829142e1e7c3898979007600e400a808b0d42216c8fc891b0d0227f44f2876d0de61fd44aa890d27ca261c1bc8bbe811726644b58979009e0044045898300a200e401a80371412044449f89c9137e021c7d38fb9030a05e40c98fcd1fc2402c9f885e503612586414882312c2287a432c70524951e962e0970b0f491b9e373886492c326644d480df142d257e01d803724d2447c285927290b700ec01c869b0d4104460888982908f3bec4aa4111941207a44cc400d90b6211c00681108b7f183454b4409812e0e44204449ba6f200ec4d7896112ca36c44af85bf07fa4a0c24d895a935f4de401d80350b8e26cc85590af093e208c4d783fd140926ce01a803b006e22ec0bc819111860ec49f949af93c236c44f4499f8dce302a42ec55110b9132e38384ca83d7137c3fd87b703d503be077922b02a126763cf958d2bb9266ec168aea93230f9cb5a847c835306a499f484d97d6167c5e046b18e261fd2007c6fd0ff6003c358446f8e0e112424e846e8fef1774388809710990b0611c82c10fee1d649da49859866319222dc45b24b925f6299919b09ae61a4a20496d831e062488749639f5248344be4959821622ea458c7291d79192645888af122a238c53b4435886a19224a6c0b7017a41643ac8fca868b050c1a2493185ea0302497d4bd0355247e8908185214d15c62b8807e923318345634911818e052a0b9d191211605cc8a8421789ae085a487c6c715d1242e88b817123692426a5e81c89207451c8ae81691fb652f4aac81c881db51eca8d87bb01d921d643a8523292d24062f7806a91ff36bcb4848df86f20b747bc42618ebe0982420c42d025a210246ec0191dcd236e17c847c91b309dc944929d1ed1235e074947a919f58a407180752622054a45dc8d920a9228e384868922ca5eaa449c1e703d24d5c73e450d8f5a173c54a45078a1a141c898488d8f7219fa194c32911c92226085876e90f342fc53c90d690eb03b49ec4639888218e2431d37d28b20afc1cc8f112121217601b93fa90a70eec05c484d88de235465048498f6e189241fc39b276120ee375979a8fab35a43d6c7d51ad620943d6483383ce204615690c690031dfc3cf97dc8fff1e7c61195dc8fdb0e5498c94c48fab1eb43ea882d1ac91f565438c7d083a254441c87d508d630b23eacc7d0faa338c54383950f5616cc6a587ad083a25442d08d5d258e34e441c8955110e26b41bc94ad252a2ecc0a091e329fa2ccc7408d6102da4a9a3eaca8718fa10744a892ad14191eb69ee8d5e8f4b4e745b047778f6e1e4426b847c88b3239428942df85be1dda1e5c45907951e660b38fd48ba31bdc401424b8ba2092c576479382de05b4bba4517a5e64c2a1efc51707be300c3478c048f1f476c20e46bf92a653ba28bcbfd17f22fea11fc23f28890dde28b83771a39107eae7848f0e425efa10ec21d2e91092e125841e8ba3092c55f85db0b9a2b22125c5d50bb6385a060c0c11da631dc54041f78d7e092c0fb43e19b820f846e085d10b9a175454c478b9976392c9928d1a89571bf4255477da6b6102c012477bab0a0c2a3bbc1d1061514e611686d90dc214e4b4747758f1e1a7437f93548edf1e94a7f47698f6e50342bb403d8d021a2401e4341868236523a9cfd502f63eca099c13326da0d623a5c95926d91d1e26b97cc8e8b57b44904429af0e10a2127c5db049d0f862e883e0828f032ca0a407b828a051c53f400f801e01ea13ac00f04e91c5e00788528013003c004451f801e147a371c00f23891b7600790ec8db7003c9f146d3801e4062365c00f283d1b1e0078cc88d67003c8b746b1801e1b1a352c00f1e9d1a4e00794d28d0f003c7c442f7801e0bda342c00f271919d600798108ccf003c83c4663801e468212ec00f04b9193e00790648c8b003cbe44495801e) (ReplayFast.packedGroup 6 0x1a54098c1310c0a1e4404246959222100434a8163077a25ca34ac9331f81197620081dbaab252f441081aa82bf100432e800300e6076ca5a95cb0d2a050c6878c710216443c0b1815f1f82208486c46958cba01cc8ab86952ab23f540b4891122791a5632e81db2b9610040d588210cba01cc8ab816f1fa91976207840089f31ff43fd865c881f52f40fb814b018e063679a8189881e06340c4904a881f418c0c990c083b72f4499086490b6e000c03980f70d2a52f432494b5268e100479488210296031c4b98bd706da58cc94e84f904ee076c9448d251a3e0bec0e8840f2a0a1e846754695801220ba32ecac51e05192649485ef2642135c324828308021eecc0597a70b0a4c243d194210f4e0e6c1d883a71746149c90d46498cba17bc34a8649104638e232ec65d0c92208c5f84695b07619263dd86490d2a207c5fa8d2328f225c6a5680028d2b207c34a86490f764c8426b910928f2000c2bb90268d2b19243dd85ef28f225641cd980a8c931eec324881f17ea51e41ce932109ae10040a1833f0f761fe42f7815500e6000c661838722ae2f5c50c82bf2ab2168a324c6490bde454c1b684010efe16846868cb312824b0447e464986da1ba420081430f7651e43248bf30706207c5cd8bd105b61a52324c7bb28f210045f791530e061eeca3c93210efe1a2426b8649141a2e6a4b5c39b0d65215688783af21f1019e42a80668e0f1c143838dd692cb1544a20429381ca52f44b18ac7282a01d402b836b02a104a6149810b0bb20ff409449618a8649b24afc7f907ce03b245fc399295a1ff41bd88be923b4ddc09548638b521f523d3d5d312f9116e1bd886285230abc14880932085109e213845a8e9b0e64121906a8b8b127c3d385c51239185641285b512be18544b089651a26208c4b585430e9925ae696806b0942344c63a928b1d8e047462e8a7e92cb185432e49618c2a257c2da89610cba344a4b0c5c314fd18562da8615104634b230ac6150b6a1d3640f8d308c2b18544af85b524e118562f885ef102a257c25085b70b6a1c9c6898a7f19fa150c3a681a70c29257e41285b51a451d3637588f50e9a4054bcd495ba3b65f624acd56717551dd62a885e3258e5a444be812f26d91b160a78600868b0b641a24683949a037c525467d86ca508a1d9d6350d0a040c080853700be50ba1c6cc53130902a60548d5b12b22094ab640a981522ec41c68d57076652b49de43b398f60e346ab895b150a30ac1ca86832bb90e366ac882b2de902a64ad8d59015230ac3c483b318f60dcca5540a981521b146ab895b1ab21ba41c68681050619f44c58ce08cfb0f9c3da83370fde1ff416e88df0aee012c891867d0a3e4d62362c95b1ab20e34340868f0efe354436294bb166231ec1c9837529551b164ad8d5918560ecc1b98800871b31ec3628ce1071a0a0c4ad87ab06963562362c6c50152256c395837905ba31ec3d5936112aa254c47a8b9516623a046a896550c7e355c46f8d590386256c37487b50f560e4c9b091dd12aa0abc4868b312e3e1dd46a846c592b630ac63d93610d07254441c846b1ab102a66a986c51ab202a461583731ab202a461587891aa6256c37487a70e0a12e41d9c39318f502a66a9895b0d0635440548ce10e0a3a04598822f055e31ec0f48393264e4d82054c95b1ab21ba46a98705071a0ecc0548c2b16622584340868312bd25866a986c58d8a31ea4afd4bb1aa1256e6aa8959105a55b24acc5ad1ab11eb69bb84e50f5a0864300429d853a37b2434c89b10d125160748024927f10b4218928491931b6436880cb00f118de04781350c6d230e1cc94ad117f0afc34c955911b122ee3fd97172d22250c26c847d00fa004244ac82b080115be1f38d0a86870b6c1a140ef8ade2302008c01101dd222e0088990801f0044007406d802201b211fc011047d1df6008877c8ed300443b44429802210a242ec01123e9157e008855e8d67004435946a780221a9a100c011040111c6008847090b7004491d463b802218ea41ec011117d15e600885788257004409547a380221e8a3d6c01110791c6600888948de70044c24469f80225c62309c0112745182e0089244896f004425b460980225ad2300c0112d4912fe0089382880b0044ad342d38022518a146c01115f908660089594836300449c941a98022545a09cc011281904460089412821f00449ca406380224a4a02ac0112771014e008929480a300449ad404f80224d3a023c011128900960088024807700440314039822601c201bc037174204e201bcaf521b100d601a92730c2649ba01ac6090c15005e30091c6802b3d9c1bc83c680230044379896a8027207c001401193f600e430c803b007216dc00a8051009e004c008801700a6015430e882b008e044401a81510b02023407e80fb0d3e0de4a5682dd07e2290474082d3127200dc32690290e5a28446ca899312ea52e43bf97b6806f01440098011009e023407d830b075a23244184035806a00dc08741118076004c0088035006e054c087c1ab2c5a47aa023c047143e011c38c40918b6a1eb2023c0390bce00ec008801302a600d401b8039103606aa01dc621007300ec01c8091002200e499f8013006a00dc0a98629039100ee01c8015035100e601d8037021e14cc00a8051009e00d402a80390362130c0e493f1008e)) (q (ReplayFast.packedGroup 6 0x5a4482792a912865c5c2d387a70dc218241ab8ba517ae203a0f7c829105a056499083c500120eec1d7813b0f5a1004ae581f701c64bcc06d91b700e257042b84159878a20a44168009059a0eec3a487410e720ebc1e082d103de230432e813b09c20fdc02a8cf901c6169c20c81590d3e5704247415982764bcc43e81590ef51eb62ab855300a9181e0db8aa7004a038c6934035806a46fc30391c087c70d241f18af28e9b038c55a8c9c8b9b1f542ed85cd1511142e7df90210a16409238cccdd192a478c5cf46f18de2447236fcfad1f8205e47f446dd8b6a16cc05446cb880a15da363c0750021173e36385cf0baa176c5ac45cf96d2173c5af46c7946228b42e68a2a8d8b038ca89460fa3c2183c8c946118c22480a35bc2f90eed1a9e09c85368cf319fcb8186788d2b280c55846938b7604c2342ce470b660a7203cc0ab0e3601e233acf2d21a50c4e27283d883b310040ec804883eb07d469a41bd862606f46558cb08ccf1de43d6465d8e821a4a247ce7b0ce9122e245848e821b0434034464fa96a33d2095c37d025510663ca8418835b1d8c0d6462f8eca1b2a132c78504c915c602786c48ac3169c2b840ed8ff203b22a7c4e10db9148e27086c68a2b108c49f44f98dbe232204ec2c30e99026604e8098847f08fc38c44a58d0a1ada247c0c90c9d10ee5358a4b06ce2962210ca3308420dcc5a04421973e0dcc519441987da1a9cc014417882e0db457d4417962e0dd463a43f391ae0fca060ced90181103ea3692bd2b7600421ffc3970722336a1f9c35905ca51ea17ec3f305f90cb68198fad03263f02181c93112e5097666c836d18e5002e0058a2e847708ec88b915d030e494a11dc96d22ae065485f4229832a065c82440eb822e047427180eb0c5d08363c5829c80f7106403d42078aa225f20dac62b0a3e12320d6c76b09ae0c0a03dc07b1595069606381371a4e03ec00c82e52a0e02920d1c01128b10666314936682fb148c29f4171860e06d20afc72b1d8d0576011843a829708a40d840b19cea162c227969880cf494c8878193212d01260988067009202c47f48ab516ae5194b9540b1826252f40338049080202c40bc814b0106038c0af87b700da587cadc80fb0512015cb2e815c82bf100405881790296068c0d2808301c61f0473a814f02ba5b6caac902f30da407c1bc961f2b7203ec818945100ae596c053902d08c6142c25285b51c4505760718fad02da425c1bc837b2b15052e0718ab502a201d47d640b19f822ad40b68ff7221d020e04180b102fa06047e09559209502c673095592065020e8e090d91fd2064caac9076809305ac0988067021259d405894bd020e00bc01380e30f8239ec20091c1007e467c0a58193024a02f48df90770a1201d40248153015e02ec0419435282a430c394844f2552097477740b1826252f40338107005e009c3e08e7b08020424b3a816b007e467c092814b237e02c405e804927824e4408584eb114a587c174832c817b083c0b89178816302c405e90772db646f20a5ccf909c213f4adc94110aaa1aa428a83071bb6195470e4109810261b4a40410782d64362033d4bd0f8204c420093752b5e58a4410814b1e520ba419b80af01aa031c083802700ce331440f8109223e34dc2dc95cf091e1b64390841728b610a2084c15d024a057c109810924de064c850415fa116064c91c415da48e064c8494109805e0cc445288a72d262104084941124ce064c84f4109a146064c939410789d63f04807901b205e00bc092821306622294454969311c240ac2a784fb2061019e09894bd02ba1ecc3db85fb08c616dc0a580c701aa3ca441095af03420504200810721f6446c825819910ce05bc22e92ad221e0dfc1838379194e2c9458d86c300cd041e09894bd02ba1edc3da876d02960354ad783371e521004106815f035a041c0848ca882bf057c90f816f041e489418391e482bf057c109820723de0ed4904420da46a05bc0af924f060e47ea0d6c02f004e04c4a5e815d0f661edc2fd8463029602bc79495af26ea39ec20081ad02de1174912804d06f21084bc3967f246506b601787b70eda0cdc0af81ad23de05bc1839242835b009c3b5876d05d21f0419888a5114e217c420842f0d0e1f4493a415f83860944185837f1ddd05760a580d52b5e0cdc1f382e91e5204dc410962901c61f0473d86b302aa0544277858100ca1b2c17d85a317ae407c927910f244a08ec92191f3024a117442896668263100427c815f0f82057432e8131218200bc207882102963ca47ea80af01aa031c8a880271eb208347b08127085a06b428187b700921b6c109833722a906b620084f902be19740ae8131081e083440f814b018e03547ac8f61085a4304093906310423f540138f2922a202bc01787c11cea17ec23181ad22c20ffc3da92e7229a416c103883687ff04dc98187c10db6148427782fb066e13ac8a59155041e4f02106c8211faa05bc04291570aaa49ec3d98666835b10847ea8027005e049c0d6850b11da01242b084a5118e08348b48ee307fe452c1e488708263057c32e840109f204c232ec15d297a100489e81ab2ab2419a0aec4010cba1a54a5e815d101505c610982092322283c8c2415d82e205747e046cb8eda0be43654933a6061edc3658547066e1ddc17c83c68d2b19740af840109f2) (q (ReplayFast.packedGroup 6 0x11462a0945507ca11422e6caef0b6a2a422e5c397108e1ac22d7c39906f61a622bcc3c5049515ce85d816d02de434c4278fba8043047408f805d0042007c0fc8678800b024c01781050e5645148a1913d024e02dc21683ad075e0e842158ef722920a0c1098005284e44d401580412099158e38286e90e7a26143c492152b5625043aa87ab11ee32e4bb78c928a674cc474243e58bc6137cac4851f21ba0f94074869e87cb209428f87750a1e4ff441683e48a3f178c98485330bc64aa4b8b85630c56147c416874a8ac7053c2f197170022053425f8c008a671dd429943e5868216cc1f24551818e489c811450fab12154428785e30c4e4aa44be96288ac316c47094551a552143c2f197170a3e081c299ccf92b11147e2f184df30ba14ccb50862a8247296c24e81228a1f1cac2f192a92b12235c2938e9726d913ee30a8958897b0f9cbd044b786da3a2c1a344459872477a101c203031a246c8364443888a110c31544ab918a12ac883872d249205ec88644aba1ee05ec90f449782fe05d482e44779c2a11dc0cb818320e111de847817f2331104680981790821110621696dc88670f9c46d4429872a0e3c6354419a55211c2195d62506550cd6ae78de31bb10cce8b491630e5a4542169c4a1168909d636a850e839f459c2b99252837f1ca42b040cb81961e6480f40cb82de48b203ccccb0b6a320a028c7fd08f2032c2e580788077208c028882905ba52b439b8743105a00ec06a83b10786519498294b506161b8412496290c0e0b4c359804b29a21efc33d840d097900ee416882300a200ec23841b79462288c1c98a2082bb03e4012405190460b740ae835d260a014401d87fd295a4db439b87430e7e20b41d682f70616012c48994090a6611dc37985f882bb1d24416815d06aa1b8449492b32a650576028815d096e52d4123824910524fd407180250012036a0aec05100b2318c0df40f982ba533a079d6db00ea21cc2994051866a1d0c01d82dd0ffa0c2c09780f901e6073ca7a8051036e0bdc13a94090a650146258873f0e861cdc02e80510956533c42c85330bda16420e7c82d13dd05f60ae83d88077110416e83e70ffa04ec41481cf007612dc791857901aa034450084ad02fa182420041cf85ba04ec41483e70ffa073c3708249048e0ccc31c80f709f6216a199c4410a3e1a8a0e7c2dd06ba038c3fe833306160bdc0e7807d009e054a205c55119f10fb609d847087c31efc23e43df8ece1ddc3d9847086d732143478a66862f15543db94bd05110bc62bb842911150b563958d66851b2c446a44189831206540cb818f20790a0636494b084fb5704325421d80b20872130c23904fa1b3446c424b847a092c1d8835a84975aa407ec0fd12524a7413b83ed0b09090602c864a81fb20ac07e41efa26643fa0ebc0fd08324a7413b8b7d1056075c0f787b708e107be219857683af0b743fe81b38fa2010a07ec277051a0b543d38419047a06cc3b6835706ba1734a5e9289253a074407194ad03ae5ffc13e9593067e092c1d8876b253a161407e41d780ea508491f840b004a551424640fd927202fc41794bd04ee075c174876b0ebe4a74944821301fa1e4c3de81ef048203e428086230ac6036401d4241a02e0984315828114ae08d418b82411cc5098609d94f32ba219ea07ec82f0bfe52f43df82610276154407e42618d5a405c299809504c2295c11a85af244507be41787bd07c60f841c68497092610341b581ee849709dc0e8929d25123214300847504960f7c178840b80ea508491f840b00490f7e56483df151d1806300831524ed1806909816f201517363d3823d03661db41ae83570ed64a741d894bd01c61614a8991a70cb90a3611e81b3083209dcbff827d051a20ba286cc4919760c9472543df8b3a2baa1c6c5cd0a1a35da1b5c6232d0a0982146c76d06ba56bc63795b901b60984b42862a83c311d412541b3836608f494e959304ee31bc0f092f300ba192c4a1970c83c331bcaa8835d051a07843b2805d06d506ce0d9823d2ffe4a24ac9827728ca52b49a686ad076240a20d9c23d2ffe4a24ac9827703662abc98682d5a95a012a0d9d593047a5ffc16a838d2ee21ff41f38113253a5dc413b81d10c020b74a328419047a5ffcac994ad03660f7a300d2bf2e2e18020d9c15300ea52f41c1922305e2115c0d995212fbe365457187a115b50bc61d8860885ab08f4bff9593244609f4372827703864a74174878918de0dcc4a188032e1a251c0f0889700ba0bc497982d48b5f0b9c34581b31b0a469c18b859d0b5e1eb63e389eb27811e9e11e959304ee4f441d683568f27010404a867a871b0e3462d477ba86a508491f805b23051066944839b083119768e88943216518263c9921a886724a41f6c4d907d91066bcb946c87db5dac0a692bf0ffa5c5c2c280250ec61dac0e8860285a350ec8df42cfa5d6606c97442cd86b6349c78f4225844a1002163d0d71f6a436c8728e1b219d07be2ce85af05390566ae090dc81171fe40454055858e0b341688829078a0eec1d7882d0e72208c3a087490012056499081ef08e2106402a95d3080207dc4be80e315b101561e282d1059a0b1c1dd83af105a1ce44118741105200240ac932103de106423884d707820b3c1f380f928820154bae843307da0fdc298887d2b0a444220cc4710ff6) (ReplayFast.packedGroup 6 0x1630c8621013a451430e9143085a17a4057875920b202dc01685b70bc6041414c800d050617ac07080e5035642d41c1812701ea20ac41683a7075a0ebca2c913b08563bdc583949304260934002942706e60d944d240f581ca0f9c07b84b327de3682057c00d013a187431086190bd2178c2ff925f01c202bc8f581aa815f038400c80a7273602bc07a816102d63ecc0bd91eb1fa903d67e780e107ee140c0d6802f024e03d47e59143004e0bbc61b8213076e44e207ac0e1035a05940c391eb1fd1003604e86210bd203d43ac800d012b084477981651d2500362f185e90c3a03d404e8759278613ac31083f72cee4a8c30c925f020a0a0c28185ff297a0254173816102d63f5c7d9842d02f615247ea88ed053e3f3410483150019025604e85e901ea1d64a5e85e30c3a4f0c26b84eb0c420fdcb3b92a30c32497c08285030bfe06b4017812705da14a421980fb00be017402b80a72cc6007400d8245082a1c8c1dd8fcf0172084c149889d0c8202548d88edd2bb50a4e1fb843303ba3ffc8f584570eca0a4c0148c3685db027430c86210bd203d43ac925f297a06b4093802f0bc618749e184eb07ee59dc95185030bfe472c176830708ae00a410788532bb50bb6310861d0c32472c04e85e901ea1d64a5e896f24be06b4093802f07ee59dc08282832422040407d85371e860c5ca20805d00ae1db4053801b048a20b48f583bb03fa3ffc950898d017248141268323284d03d604e81050c3a188430c85e90bc617fc07a82cfa97a05b40b08409035503d62db8299059e14a4295852503563db407a8167074e0836176907481eb140c8a2894d216a10b409380f50a92153427585b30b361f040808577041903d685a81ab050623cc4788891093644ec1cc83ad075e10ac77b80f5042644d415b86a5049a2c1a167c2cf20b245046669142859f059c1679075297a0bb60c28878859f52f424d42998ece1dc47578ae88423058416741ada16a05947da409d8bd2178c3f085e30c421874a5e810502aa090c9a596fd0c3217a42ff82ed0b4216cc14e84d7105652b41cc809d068e14dc362876d25e6516402e8298813b0554a5685a10b660a7426b96fd0f7a02743918f4308b62c340ee8155073252b412196fd08e6038c0d692eb02a6544c0908f110166258c15583bb0cde40a46518ee107aa10bc10887ad152d0d1e987926508290bb62f585e3068e393c3108155020a16dc41594ad0732392c6248d2b0f0a254c44b8cbb0a1a0e5416b847330da0bb21a3d4bd0b3e0d1c2f18155020a0e64a56882b0c421b142768c3519124bac19283952f9504162f18105109a178c08285a117690b3e0b58e8e8397024c0e58b72820b17a42f185b7059e0e0c30f94e912ae21ac08285630bd2169c3ac81050bc61884167857f20b2059c1d390748b4f0b3c8f581050b6e178c2f482cf0c3e53a44ab886b0706158e0a0857f0335041616785e90bc605ac0b6810523d65084a418fab297a05e47df410582c216dc2f185e9059e187ca74895710d60e0c2b18105033e15fe04b87e08ac7178c0b685e90eb211cc0b08409874e07fa1a3c5eb1b3d06b60718e7b035a198c07d42cf8bd20d1c96f86210bd6178c2db94bd0356050473d81552dfa4d2c07180250afe0eec03882cf1e9220ac3f08409190a3e946098c8b19120dcc2b1457f8e721d042d34347a97a0d1a225c7fd0eb202aca10946707ee015c317835e868f16dc30f94e912aa221c1cb85e90bc620ac416834709d616cc2cd8da10d0a53f45b3878b06f65194c0e4347905a20ac2f486210c3e0e5c31185b729d2254441c92ad0bc6112c2d083470afe185431c81ab0cba11ccc36465d8356050465183790ac62d8c6ca4639a842349c137457f82aa345c68c81ab10021d64c36444b8c3e0e5c31085e90bc6112c0aa807b227a06ac0b587591fa9112e416882b0b6e53a44ab886b12a24d4c4aa88d5072e18842f485e30bfe185431c897716ce2d245bd8b7f028a025c2258eb929360acc158872d033e15fc08a874f122d18e62f182af09a9188e98e84028c3f17ac2f1861f242e393a30fc5e30bd616848ca461586f6539495e8f31078d181e58e85b51631112622487f68c03180473385c31c6518062e485db1c4516fe579810b19b9115e89a81651fbd0886110852e88a313ec67342d38c3e0b4c597849f167510f66dd8d3681df602c077443b8bda5ef2208c8b30216170c0a181a72aed0316062867687df258c2df900887a7104486a90730322467a1e6c7050e8a1cba1b5c7a90bae2192182c85907de0f4c02d8f06808f238c44b96f92e9e099200fc01f0032044c023412b88e6038c037876b087a2414637805702561f62091c1230b6a2a52091d0b308ae173409183050b6a296a182c5b5080247441f287050efe1ba49638f4715061f54a5685d71d06293a091c70508ae17343bf86e909724cdc1b081230b6a16cc1b98375060a0dac5468a4f1d02289a1b5c56f149d0c165288a2905ba3a046118aac824717343bf843b06d62674091845106090dae395868f06d6037c53d412388ae1c1499b895511ea1ba41e68123080110ee22b8705266e254441c895311c6225c4aa88f50dd217343bf84b908761a041e6899d08a210041828123a58e048a21dc5cd0dd20fd43bf94bb0d0610ecab283251d960b5c22889d514e5))))) (q (q (q (ReplayFast.packedGroup 6 0x55c67385a5034233c40698cf30f5600f46748787025a055c673859319ca1c1437781bf19d6605c3ea970b05520e8a0dfc0a9034233c40698cf3007a33a4096815719ce164c672844f0e56196495487d50f4a255447a969b0dce29bc0a0861082af33c40d085a119ca4b1c36e412d99e206fc676403d85ee04b401e8ced19e22c8437b80d319e6055c4ac81e901a633cc3828cf10efe1eac99b838d0971055e0698cf30e0a33c437b877f0f5628f201eccf1025a2c8437b80d319e61dfc3d5803d0d3633ac3858a6f072a201a01eccf1105a339c0ab8a6f0342034c679839525521f54678812d16420dd40d0871b19e204b459086f7007a0f9c0698cf30efe1eac2e884b91292250436088832532095c40684b10b82339a096c03d29761a040f680d319e633c43bf81a108c61eac4d089a3063250e467589590d3633b4374899d184e0f348ee82b1025a1834234403d81a633cc678877f0f56306c01e8ced0dd21c140f68373097107b60698cf303d310a4537403d8666306c19280d319e633c40d087ab0bfe07a459092b106c6251c44b88e304ca5be4765878303861a042a180a92d7a1f5401e8cec83d31bfc60d81e901521e5414b804712a607b214bcc1b06e633c20f6c0d319e65b5c53741e98b4a33c20d0c1a119d6337c0698cf319e207b41ba83731642306c1f381e919da0a5c673834712aa243448a85b301520c646748787245237741ed89650fa90a5e67886e901a633cc14b978d0b890c66a1c94bb220a25620f6c0d319e6337c1c98ce719e2168467283e50faa175c9a1895311ce226c0698cf30f56337c0d08ceb03da33b41c98ce719e2168467283e50faa0ff449e8a6f072a042c28985110eb60c6441387c719dd0e4e2d68cf083db07b44a09299068d07b667886e90b5a200c673877f105633ba0d0ccf103da07a467681a101a633cc67886e90f560d1c4a8883908d616cc60d80a907ce0e3440185a1254e1dfc6728ce919de1a743da856501a90e366788951107211ac60d837505522c84a1c8ce8868f034c679841d14dd0aa6678837318360d8437486dd055215bc6774333905a339a191c795008d07b60f682f799de0aa6678882b034107b64ac81e919da337c0698cf319e20e4c40087c10f56059c0b691e3024507a667881bf905a06862d68ce681a7034c0d0412983d21c3c09440d399e2034c0abc59319c9034e0ab881f19de034c3ea854314de17fc635810b037e572c4118b85097644a20dfc0d300d6297a0abc81f19de034c3ea854314de170c2ff85f1089e31ac08581bf24024da40d3912f10f6055a0dfccf10b4a02a2069c82519e2034c672859319cd034e4118ced01a648720d0c82519cd035610087ee81a72094395844f0dae220406a895909f6337c53180d281ab06fc22780d50342337a0dfc72b089e33dc32480d28343113c06a85a919f903562278455050602b439587db170a034c04b85c70bde42ba069c0d31a1e218c68940d380d61f6c2278b8501a6114427d8a6f103e33bc2a18c6b2b96042c89440d38fb6113c5c28881089e115414180ad0bb2025c8578583103641a47ac81ed2a3641ea058c82d0b6a34b2003c7d70c4e4b1415487dd0fa2178406680d50162001c81a881f117616e2003c0b10c4e1f5c06692c505521f9c3f587dd0fa2031c0698059026e572c1d8881f077a20a47a8927b0bf6153c2ad84a507ba043426381510e0206fc7608007126216ac02440b18646572c31387d7019a4b143ea84f505521f9c3f587dd0fa2031c0698059026e06841d8881f077a20a47a880b10a9e17ec263855b094a0f74086814102a21c040df8ec1000e24c417b80488647189c3eb92c505521f743e888bb12510c561b68b3e861f16fc71942f78b5a4e949018d9e85df014cbb88b3485db0e341f142cf8eda1f441ef419383261a8214fc24328cd094e48487fd01b6182403780e308e604ac01285850d9e1b5c322987715a502d6ae081f9053e494c91c80b5065a094c303429f853e0b3c88b90ff21ea442c129830f0c0d0b3e0c8908f212a427412983110c0d0a7e7e381911f610a362e385c90519002e0718070800f001c1fa800a85334b1cb3194152d350a4e0b0816d03fd091669682db19a908467ac8ffd0e5a0844122906f030e461a122c19103164332108cffd1eb21cb448f8332841b0b7448e42078576242c8ae4201876e081a031c063196a08041af845308aa08261728024840f1fec3ef87eb0786207c415833b0c0a081c21d8470840f1fec19d82071056207c1e083c3075a24cc2fd4207867620ac40f83c30ff61f4c3ef87eb0c0a54e4238418fa226493c0c8909882ef493c306925082cb10bc2188424820f041c0c1818f2275041e8d5817722ad0416a5e81f681eb482c2b583c681c33fbc2e385c9192d02be4698876813b04dc1f6408ba7f211e4b5988ef011609143fd82f681174fe424184792d6623bc2fc82450e7e022a016d11f01c2027405796a91f8205bc01640e581b601d400880e302a600949638207028e505ca10862b2aae010c2b288250f7d038688f80af2c520272057c189218255640b28fc0813b041c041402da21e038cad78379236d00366569338800b178c85986210bd202740578759059e17a4310809d015e1d64006800502ce00b4070820c805b17a4310809d015e1d6400680e10935) (ReplayFast.packedGroup 6 0x173403682050722042401882ad025a08bc1bd882528e60e6c5e88003049635340d391c10b8e3752117c109006251cc084820500da00c4412898506e617341c882ad17a2000c0d3837b04960e6c8d54205990e3362084c06d0b9a00c4084892b074208141178cd9164e336a117c14304661c2426082d2840b17346988d3318e656c42d985a112a2255c6848d19107221ac235898506fe08145e88775258e07b4ae5824f19f6042c04b910f02ce067a102c72b0eb90426102810884170e4408585c32e8e4e5a084c825020f2f442d58d9a80db30342e68205021100c60368bd1006216b45bf406d904a00c45c0803100da2d545808b7f0b9a16841cb8b65258e2d1c94f80970bba255446a846f167901b601885b316fd00c603680310b9a082c157810704b20ffc1178709055e1bb41ba8cd91d0e4d843f689551baa221c47a84651bfe0a3c3998e7d0126224c24c87212b9e07b41a484931c96111c4554259874e0ec41d794bd1ee5041e03685cd04160ffc1578031049a041c1de83bb1cae544423b410780da173410583ff055e00c41268259020e08bc38482af0dda09341ba83cb06de33644c293610fda516c4aa8dd5110e23d4995853884b301b41694107a44a0a9c1e280b7020d082e2e6806d0213303c606878f173902de91281092d9e407a018c06d0e5600c4002882e8063173417b806d03da0c6415780311d0e336c1ba8391021652f442a403180da1cac2e681ed063208bc15782f70b6e09343768f41148a32b42e5895523ba49544328883110e10bc018820b04b237fc12d83c51dfa04741e080b7105e18641d785ff05a20b9c02685b12781096e1178709055e07b439585cd049a20bc31089390102096c1ba8cd90216572c148857285ef16dc036824d06c201cc00285cd03da0eec18c82af05ee18841d38f41148a255472b888326fd0c66607895b18190bde0028621074e572c74384030b661684a888e111c9a3f3c963942085a7367474342a7a4720eec929406d80da0cfc4128bd1049a1cac15387b906d216b41df42a780da20945e883690b5a01b419f82a7045e0abc376824d0e5633641df838522b20d0a036c2a705a620945e8806d05ee4f2409697e51a9a000c69386b32a0615da17bcbd106320abc37684cb124222142d68cd9297e1732036cbd127925a7c3dd806d0b9a26145e88319045e0abc37684cb012e248c4908839110a4ac417b8dfe863316b46ea42f787223362102c82504090a9e41282a717a10b4e1cd83af104a0ec41d38bd10b9a0a9c15782f71a620dd416942f7855e17341b482d3834e463a154c3e710e90a9e2d68c0c852f17c48068b5084c704b47004235825a4d8a112c12d29b908162d68bd083db024471841a1904a10020c5c5a118fd05cea1995912861059613181650a2a4a320aec173092e44dc0b98497031641c2094c1291c59055e0e4834d0c1104a66428aeb1812374c0948e78825b2094200881503420ef41cd88230f660684a4787b926ea1ad41e282250eda07a40ab81ed264204b43af945906ae57041ac95b50da2213c1e180b50a1205745bc97330fca44620aec76d06ae092436883592b82002c888983302b906861cd82250eda07a40f681a1025a1ee40fb820528b20d5c62b823524360dd458d8b6b21de2bfa11ac39b0eda0d5c37094590f721eec06d877a840b0e6c11281f706f20d44102872707760a9c11a826595ee505211ac9290ed65e9a102c7b303da1db40f481a106f208144a4891511060d841cd822503ee208c5e881570f721eec1328813076e469c3e3823510c220d42d0896317ce573c1698c29064a3c0432d984f1901099657b9434844b1ecc3dd876d0ebe529407680eb023e4da4039805700325d940528224834307b43dd840119861ee472d87b317a204b43ce876d073607a40d041578f6607b45e8812d0f721eec3ce876d08020e6c0f481571cb6330c0d0cb6f03420de46278823064a1e1472f973111961bb434487032b02079c4088bf48343330c72d945906ae52940d08bf482af1db40f481570c0e1ee40f68cbf0f662f443bf879d0536251c47187c90d1233020abc7b303da2f443bf876d03d21ee40ab893b126a245441c8205295a208c14d8b6b16da5eac57f420597a21dfc5bc8d0d0ba2208c5b641578f6607b45e8877f0eda07a41cd87b90f761e7476587cd0f920c7c102868902ae208c62641578f6607b45e8879d0f923b2c3dd87b907361db40f4877f0f9a0c7c10282650d1252b41bc88232b964404abf815716d908166258b6b295a0de4ae59101040909963d981ed17a21a244118d7c84af021c64441ed87361dac40a882303da036c494814d0ae212fc2c295c128b61f6c1de95b9118107b61cd8815270224a20d0cc5721dd04b63dd876d025a06844128b5b03d30e6ca7241bf853e50841af41a1904a1db40d0839f295a090c393839b025a1ee43d987bb1c4632a45e88e1f18821dfc19288231c420eec9f49730834304b43dc87b30f7620946548bd11c3e2f7c2008391129e208c710415786ea021c96d412d8b5a1ecc3dd876d1c620e6ca728b5d025a31143c2937102ae208c71641578f721eec7158caf0f6638c43ce86890e061bb4ad997312b0220cc5f1412d8f761db41cd94e516ba1ee47158caf0f6638c4a568be31046232c71640d38d02035201ecc6b19e2)) (q (ReplayFast.packedGroup 6 0x37ec0cf81e7272e226444d96ff12a61af46d4419f8f6a1ec4782867f1cde0fe4316845882b70e5471685db1b2a056c63088891136254c14a415b82b63654a56933082b738b46ca8c0926620e542ed87b129d6254c44d888918c2042c47394c10293382c26a8379026904e616b85db0fe6042c3d894eb12a6226c47382371cba144c7378b431cf1043e0d3810e826b04d40a08052826b176c3d894eb12ae21ac389839502164a6c0cf81a7012e397c9638dd2825f05b40b392028227207c4b8410f9056397a082cc8505b62bac19f8e2d0a8604142998e4702860b6c08587b1021e14441fc8113181208cc6d28093012e37646e9411387f20e1c393811316f608c458f8da5115e024c44d8dd91c86374c0f383fd111a39e2089c3870216286461f809303ce067c4348e42821f170c1c3810b11ca23ac956886d113e4c8c0f28b1f033e390c604822d16f6024c0f382bf240d04161c385c3099a37940a4832881eb36544128e5f073a0e6c66a8c091a5a071c57584d9115a5e9c6e940ef902a0b3c41740e981d208bc84e817f24a503a68d59075032e46d206bc7bb103a1b64364969f104a1fe440f80d701d203bc3a3843511821922077c4d7021e155c1e3827905e61a42074c81f104a03a44f6969f2a864c84077859081d32094082969f01ae4c8407497cd086a2302074c77909c6137ca36979481af035c3bc946d09be055408240d797e65a7c3dd881d251209fc074801d003603d406b84372c6a14ea06bc82526421eecb4f80d681eb0b243dd87f909ae043cbe6930f082a10e48ff82fb0a7d03a63dd881d25120b2413f86d9020a03d409a811309ae14d407481512b822b3a089c135103e03d43fc81050f761e6c089812f297a14d209ac0f50ff204143dd881d103e4a2413f86d7021e1e6c089812f08fa06e409d82d0825f1de426f946d02b5043e2ab8553021d03d65f981050f765a7c40e881f251209fc36b86c903a604e409780f505a2017c09a853b22be1054328876528da1a5a168c13905920b2c087866b0ada251429d412f82721eec08285352f9a03a40128407025e043a166c12d2851041608281a0858f1c9419a429fa8ca4984aa080fc81af01541e288c10a62035c844422f83066022115c0a90faa13246448d9f140e1f52111d4472365081e8bb908302f243a20f8c2dd0615073eb0f83f6836f20943244169a9a2577a0acd34121a5030e000820680330e9c0fb4011a16e3ecc12890ba800300041b0955907ee036c03a80e3002200940a8815302b200640618cf91286113ca2c942081870d84315945907361064a10401980020d84aac83f700ea038c06d81510022516491f400182d255640b789110c4e233c2ff8019078a0d8495781671fb63f6428483c323d618a47e880cb1fae084c0ca842d0186165c0004169a97a55640b48911119e05bc0b38fb28033244446793112a9e006407398792fed05a6a5e955902de05b47da40c981921ff43fc8f7f018203247bf87f90ffa24c2064c1cf1c8203241e381b7020a5084117964101fa570445e82b30446181c0b4839507222c120dbd6411c82032407e805904560b1c1ac835b059a1db414f81f11a9a06da163c22b1c820324b2083c701fa5704a10822f036e088e0f8830104450966012877d081a0f5c3fa422f825a3532115d64104b1073ea5e9641039e48fcb669435078e016c117822b05660b1c0b4d03302d24702163c93110462fcc3b9942b22fa05ec0b48fc6845708ac12cd033238205a492941cfac82073c082822b83420306060822b04b10ace88b925302f646d2158c6e32a210aae00c80a4854f4da44749728852b380ca828d948523122c14a428f89fa1b4a0f9c6d10d9207ca143c43d1d99096e2b08d9e84b324c451b4257807a0db445a424f84ae181a117c2010c665c4210dc0b92db602fa050c2c5014222c2069c12d103a207c6938002808f086c20085ff045e25a44b38af3158250043d48a930dd612740698a55112a17343c28d2b06d625544a988d111aa23d4471846d13ae0fec56f859f1596011c29e87cd10de1864ab840478f2a514c1ed846102de021c51786ff008e29aa069caf307ce093c2b2849d0b3e4d0ca518acb12aa2b9c47a87b501a620ea127c49d0dd62bcc39585cd1a560dac4aa88f51076275c25a868115be52eca56899a8437100410d882d153e2a8c402822f912a048a10dc8251549081648382c683ff3cfc53c81fe83a301d49b541198cde0aaa03bc02900ed042623182832e6e0464a10951909ed041e35d895106ce1d5c9d092aa80db00c415685cd00da1c240848205072208bc08393a7043656c44a9895112ae226c41c886b08d62614bb8814103a2001412c81ed0ea24a6c0b694aa843708bc6ce810683a35dc41bd823d03ae086c33081d101c604ac34f847284370b742be4107820e042401882912ee2050417482050b9a01b41c8822f1d0e56c44ab886b12a6239c44d87ab142a284c15982b10e120ab4127825b051e001412c81ed0eb6042c94d8513140e067c211828704360c6a147c37b047a0a3c0eb4291840a17340368391045e3a1cad8895710d6254c44d803102120dec11e82ad130a0b5c9d3824f04b203f4147d64104a752f4129425b8baa176c725850f03d909661c885b7000a07b40859397050e067c0b0819c849f0dec310824a845f) (q (ReplayFast.packedGroup 6 0x3ac5f9812d103a1b641ab82210eca1ab496886c9003a03a406e8523006903765c48b78806b069c01a80dd07221462075c0ab0776207c41280c70005034e05583bb018e207c1cd882500060b32030c0ab07760e6c412812d0ffa0184172983306b23dd42c8406181560eec063828301a634846b981e90eca1bfc1cd92bd047a018402f95c1103e1ff441f814f009e103c25480ff07d21c7cb568f3701e9034e05583bb0736207c06380d32b8235cc0a7804f004a03ac999881901b503ae1cd80ab07765704027881f0506031c412812d0ffa3bf4b7480f106ae1d9407f86c901d503fe24086570ca61c7c430814a81e31b64075c0031039034eae092bd06b20d6c32796e90eca1b4498d8652818f0e6c09682631a4e1b2c00540ad9eca0cf2055c0ab073620940568819023a034a056c0ab07360ef408e82cc81570e6c05580ad04c6574a056c0ab104a1ff405683c70a5a1d9409940ad903e01ca055c1a105060074055881f00da031c0d582af104a04b40568d4d04c603ac07883b707a6181c1c883251cc22c3c2e38b0881e304b41318bf31a9a207c00e83c7050a310ca1584c301fd03ae40f837b053d02b640f8825025a03ac05686cb000503ae40f9473000502b640f858f015a000a063c825050604b4063881901a6207c09694210be2544c07885770005031e0fb8d4d284102ae4128283025a068405580eb1036031c20184ff284217c4a8980f10aee004a063c81b05060ef408f80c71c81047e7fe811dab5e02b4b1440eb815606844128283025a00740759375077a523c1cd8263281657041259519033207e47c8844516f2127c0fd40eb81560684141812d04d63e3c9b194208157068414180eb023a0e6c0558476823b206c0d080eb104a0a0c45b80ab02ba4da49b6969f0c92359c35540eb877a0e6c1f940ab823a5a7c0df80ab0eca015c075411d823a047c02b82aa818b1db4062413d89b605f207cc02301f104e6113821c826b0de40eb412fa8ca09f2060c931018104a60ca8192820f0df4106408b8c3a022a00fc7fb003d04161bc803a81eb114c18940b18bde0ae2010c4330b45007601085a10039008601080f4815b04b44b54021804202b40948825074902b600e812900420cfc0838e171b2a1dfc64288251c922b240f094ef12a220e409780b0804300746e28825003a473400e81070b6a1f5400e81291b2a1dfc056833f08ea3214a778951107216d414d895710d6254c44d8395026a4b1c3fd810b1112350c59d8c3100420dec1778bbd012e5ea2056c129190a209491e83891b2a041406f80ac820b321400e81291b2a1dfc08241358252615c09a8139104a0d0209cd857053a0cfc23a8135020e377c00e81291b2a1dfc642882515623834085839529de254c4a8889b10721dbc14d8c3d16a652b474097711ca637f40a092a702da1a5209ad85730d504a641580f4821f10445064107820e00742da8d70820f0f9407a41059a5e0b6c00e8d991a5e1bd455540f5803a16b480040b1803a47a440140ad816200f204dc2e50f6e137c2f68e3b257e48c410f4093871e041a010c37b1185007626a801d01360084575801d0b92171c74280f51ba5008600e80930bc60082049c0ad1d0a2bac00e84df020a374c3888c8507ca1eac1ca92cb1cbe25544a988d51136043c2c686e10dae1f6c6cb84cf22da4fdca50926f0126061460483af07320a94122831c821f02b474281051ba61c445758c852596254495683950282043c69693312932365400e87b709be524c3d19328821f043c6048141015a3a140828dd30e222bac64292cb12ae21ac00e83e51cbe0e540d3819b012652b42d78399291a494c1de91c0821f050400e83e51cbe02b47428c850f5604146e98aeb034e478a082d2a9003902b600e80ad01eb5a7c40f80f4815b02b46968c85003a0f9472f87bb0bde51e46048aeb115a374a056caeb003a1eec2f79479181232141c8839b107e4be49b78dd281370f9472f401d99aa00745754021a50e397a00ece2d01363a144128e5f0b8600746968105087d007604d8e85104a00740898224803b026c742801d025204b44128e5f07365f94184401d98120e4404d8e85104a397c716810b003a00842f88308804338b4085809b1d0a30241c88235003b1c7c604812d1c5a209472f85c31ba6008404b810f20aa02b43e5801d0cf1043e40d85f520965084031409b813620ac0ad409b813604d471685db0f62043c60494eb12a6239c72f81e3029104d671685db0f62043c60494eb12a24ab41ca8d2d048a050c991410f8136056c71694ad1a5a09140a1810f072a4adc94d88670d825c4a04dc15b072a38b42ed8c6105ae04d473c845f1566254c4ab889b10d64e5c72e81e7181220ac09c809b1a5904e672f83950bb6042c1cc81a7256e06740a0809326fa0eec15041359c5a056c630819f1c160b5c1ca85db02161ec409e8c0929d604e44aa895312ae1334441889b10d6391c9cb882b1cbe069c09a819d04162deca46828b0df2365a09ac5db0f6253ac4a892ad072a5bec696837b026904f60ad87b51c5a31840cf8e0b0e4604f426a84ef03725d5c78286811cde14bc0e388b927ca2dec11c82bf05460a941d39838838f176c35f41b998c20b5c1ca85db03ce4e5c44d86be833f0b5c1ca85db0fe6042c3d884c90f1a1ebc09c8e791812) (ReplayFast.packedGroup 6 0x437402395d325e6486c02e8b072ff21d32022c09300660e04007978702aa39ec02395d325e656e4071961f0e2e017c02e979902a201f40228095258e0014209809f10560eec1d3840312c61cb405681bf02461c5437f87950cd2199413d8ec328a5027e04a861d0089025600792f300ae017c04980f1001e011400195b9077616dc0719799012600cc1c08361008e207c1d38019162a24c48044045808a003a049c00f023e0374001804581c646dcb0f4033956a003a00ec1290306065c81f400f801e051400e95d3008e556424d4019808e08340498c4f068a399a007d5d3003a003c0238045003a574c0078047006616dc00c82ba808b126c0ff4033803a025400e930b028a00cc039881f074e007402395d302c6011493d808f009e1a4a022d5d32a4a013c99040338066040c080805701ce598c0224033808e0e9c00e95d302c2187456383bb1f9e0edc95182130c321cd405c925f104a0e0404f887f00665a6c24481ca813f0074ae98047074e05840d6802f0c32497c30e8ac7085a0eec7e780dd0e5a0edc95182130e6a02e44128381049a097c138826f03960a0c14c969b284e027c36b802b004e5cfc7f581711fe900ce27585ff10fe00ccb4d8463039505860b581610ea500ce21681ad006601dc08a804d08ba3fb20b1d6a711ba5aca0a2c01d001e011cae981ff023b55641fb401d8762007400783bd008e574c11d401d8c42003c023948f26ea000c00e83bd023e0ec440f8145023a06e49e284830605051600780470ff63bfc7b782f506ed0476001811f07620f1402395d312221b6c3e78210803b35b41d88911003903360178aba803b0f1413a8003023a00743e786da803b011cae98210801f066c104800f0c420472007c19b01ba003c1048b0703360d8406683b100390336023800f10962e8c2e38209010a2e1ca8c809720da058c0a28fb1019a413a007cb07033603740078225174508260cd80eb033603745d18047191e172408e8361008e08240a28902839717e400285fc8337072c0cd821f0b3e08820e5c1cb174616ac11042258b2a087a0e5c825035e0f1458383610c42072c1128c1d0b11089694e85888397323c0238145043e17540e5816f1fb5087e10f8e371891087e1b983651a35072e02383b12ab2459c83695d3123505160238143028a01ec1b98c1e83370824009836107ee08245838361008e556410f884b044a025c5c382bf0336178c7ab95d30526059c30e91432292119cb8181ca8337087c0cd8ba2844b55640b6816720b1066e0b3819a843f08241b085e5089e4acc10f4221807a0db41b28c34843f162c27084708337082402381a70bfe17ec5d684df2286066c2c5421d8be228644258097170d08360498d2284135a4419580468127024c40f82088417011c8ae9369056508269908bd1018e000c10480930c922e8c3f8804704162fcc0758d0d128e250496088fd182a32a465f82d90a09082e1c18c2f02860b6433e8aab115e1b9437a8b9106463202104c5b50079024e5d1820904161e24023820d05b2024c2dd8aab0dea360a106c0471a4a1e2401e86f52e0231c2105c04718423acc62842098b42011c1048649041a082c623420d841219242d0820d1a2a38f435c8cb2841b08243248047041716d49548d3d0bba360a104c0470b6a16ccab689290b6e250c3ea844f0bb234f20fdc6dd04b5037e0188c25055e181c06f8b2a83ab181c3d595b112a24ab48f8834b0d862c0a0e0cb83055e304201dc03b00aa52b40ad87f52202199c0ea81c0823b047c00140c5823a03120f4c4ad0bed068627d803c808f42cc0f4889503424e9c1f2804723a107a606e840083cb01440ad4047a58e011a0f1c4e907c101863958060802b1cac00a40398e5600e201ac72b006903be39580ee81af1cac06b401d85820072082c105003900ee01d801c80a3014400e41e18e564b3a007c00f0039075e9c2801c80ab015400e41d38e5623ba0e3c72b0cd906fe39597908013002400e41b98e564d9a0cfc72b1b690676734801c83371cac3ed4199a29e007209fc13f0039065639597f283271cac9a441858e560f420bec72b1f0905a63958efc82bb1caca61415b864e00720a5c72b25410106395804082931caca6441338e56510a096c72b25c1048e39586b4823f20a400e411d8e760072089c71d003903fe37e801c81eb1bec00e40f18e561312075c82300390376416801c81a71cac38040c78efe1e244c24091904600d2030c035105d005601a80148073007403080390122291c2e48bf481230ea44a092990122100420e8b9a812317242d48a388073007401c806101220f9451f8beb0752250494c841d173102462ea8a470b3a28e2030c039006a3044524806107ca2fb42ce8bc280c32fdc2de85c717da4aa45e64039806a01845248be50b862fdc608882b0071018603085db01222f8a030ca47112a00e601a80390af616741764039803a00d401c81230bb6024201cc03517da29245f285c30b6617645fb8bdd258e2f3201ac39b007204b440e86d7018e209401a8f3300c100e640f839b104a04b40018d270ffa01cc00183e70d9600e2009c8250025031e1128825022502ae171820880c320945ed8bd2809f246427b40358342209405583bb0736207c1e280c700c20a0c06996cd1ae60534ae0804f029e0094272883f02d2)))) (q (q (ReplayFast.packedGroup 6 0xe64036407d8762016e02d8909008d016ea5e807d008e0e9c06140598b6e16e4a01828680731b64370946709f2123200ec01d0071012e54b86f0807304a4825818121b100b60c48202804700b401a80190ffa0224011805900721fac0f0804b078e0e641a9964101fe03f410c81e88097022411e83b12b6a556498282608073008c02c803905ba0d4cad7804a80b30afcb66404b811200641e38201067211cc0974039805a00d4a5e802301120064a7294590afa0ebc1d89421286a590402d805901fa564c94482770912012c238896f02924a92011c02d006a022400c87fd00720ec41d68353013e053c01181b305be1da42384023813e00e41a9802d006a0ec404480190ffa008c2c080ff08e204063bb961e81ff1f440f0847c804700e41d78089047a008c07e409f807200b41d780890032027c23980fc813f00d41a987fd0bee1ddc2c84039811208f498295c100720f14a4796a90c9500e601c94bd005a00d4a728089013e54ac238409f805a00d404494e50eca00e43b68019297a08f498285af008e1ff430192f303b2027c1f74039847a022498295b8806f011c2dc85f7003500b608f8018803703c47304019847a003400d85b7011200641d780fd0046006400d85b701120ebc07e9559008e00b44844019803200b6044801b0b6e15e200cc019117e011c95e80910112006c2db800d24c20f1ca1a805501d200e40168391020100b695e801b0b6e022402388bf001a4984a1a8129297a00b200cc8bf008e4af4044801b0b6e003411e8c43078205cc1e1943501fa007400c401b801a041c00180050036011c0448091117e0ebc16482cb078a51b4ae081f91c824af4a5282e50782019c0b6816f006e04047f4806f01fd0406023810108420dcc66e41078036011c11e8089117e0ebc1e280c904a5040e023842b2ab24a8a00dc00d008e08f4044801b0006092c07e95591212008e63792f323fa11ca00dc089008e08f400d824b01fa5564129401b81ba187431081030112003411e8c6f25e6015c00d8795037e5504977401b82060034979805700ba022400d95410c95006e0818089001a006c30c823d18de1404979805700be008caa0959307e1006e00692f300ba08f4637812b09ba006c3254103820e00140488089001a011c11e87fd00a60d74aa881cb05ca609406e86210c3a18647b68ef703fe1cb40b68c6f01f6449c78a805d0296040c0df4107aab2041c8f592bc820f22fc04480752842041c2f2970c820f0034aac824101490236730812900590036bb8811d029a053c11e837d260a0b742be83b105be009400680dd0012036a006d4ad05ba15f4330804b03861ff41be94bd023a5dc40a6861305be08f498283b1020e1e743b5814f008e0ebc048838302823a049d383e5256a1a7c3df94210b6e4f9c09a813f00da0b4c0f6893910ca003424a808d12aa254c4ab86712dee2434473886b10b60f6c3218e7f0e9e33646bf8dd4827f1a3c3ff863f0f0224944a3813f1a1a16d40b684af0cea2f0a09fcd9f13ae375a09ad3e71b9601e409a813f17fe362c6e68e77093a112209fc5b50faa2ee46c6929b02da601209ace730b6a362208ec23d06fa4c141d7809105ba3a04bb8857d07621984071847302a604fc94e8135251201d49d3861d1272072c52084910e5a057481441038dfe06a2080ca3318320e445c740ffa8ca2992073c96308061cb4056408986fe022204cc7eb0fce039c04c83c7011e17ecb36828701be064c81c917d275a05ec0f740df850e17ec06f80f1919a4f2a073c0990fd60f1c04785fb00fa3c3c31b40df8bf60a1c730409980d600d404c80d7897a003a04cc04700d6209493c80350132147440d8155016704740d54099904a49e402380350ff2003c0aa82a901860722049c0470eb22ad40d5408986f6003a040c0df038101f60fb804680cf328c022ce7101cd004e0238013147617742ed85d5178e147c5e24013979a17642e385d317ca2fdc1f28bec801f004cad7800e80672fccb4f82c68053019c114911703224272009c09300660114007978702aa011c009807d160e00a441280d717e62e8c0d380f1057e5b345c382c71716212a014c00f008a00cc8b9800f008a00cc009807d191e2c1c0aa8047057e5b345c38ca51096113c55e40198102020a009c08901e20f040198013001e05542db8093008a5e1c86e80472ba64bccadc80e3156a587c02f81212f3205442758ca307aa3b840328a97013e063c1f780b3085a006441580050bca104c07f8283057e5ba41038029041e210c61b88570a1605ac04c907481ff0ab417a8dcb05fa1f1c133868d07163042044c0f1001e05540198047160e0afcb668ab530da05b40b78089043a3e8a078c00f006601148b94093812a024a073d5a921ad024e0198045001e01f458380ff00aa1d3203ec047108a03a2019c045001e43740aa8e7b075e01f42db85810b0600cc49c95d325e656e438b961f1036025404f8a410e5a40a40498045127229043969029001e038cbcc92f300ba017cb0f95b92ba643740aa8047160e077492d8019256a20ac09181bf0f2a14040be848f0e46039c0b580ef9f7e05e47d540e79fce41d4842845d0bbd027e02b861d025a02740778288812b047c06e800280fb003c55a807d108a003a03ec3af00f9024e94482770e2a581203ec045001e) (q (ReplayFast.packedGroup 6 0xdc02394ad04860e0c04885b7000a20ac1db80dd0c3a031c68689491282245494c807f00d2018c9b480f5054249ac201896307a6079c6e8872d037a479c32f82d319a60c9462f407f800a02440e5807f1161028e1de80a1808e52b41c1945926fa0b9405080a301ca054c03a95af0269028e050838326fa090cae080a3008e01d409a948f04d1028ea2c82e52b824df406d802481430e0cae082430122014405180a10bf20574add948f2fee09a2050c0a30706516417287792b824df4a5682430e5202844588489090a3c4430b802507b203a4ad783c681d31ca409c833b036205e2051c38312e20146a2c82e52b824df4a5682431056188402880ff00d2544a028c3c701fe310ca0a4037814600dca568005005a014402e92f280a300dc1c1816301460014016805126960244a56804702e622fc0b8836f01d20eeca4282430d8a09a2051c03700a20e0c051807f8d8a01fa07dd4ad012901fea56824301221ff401692bd196a0d7ca8885fd0eca1db43bc82e50e5201fc244848501f6180c01283d901ba017c1f581848147058c02382430706052404880470b5e05c40288163295a05cc1c19369003617f4458836f0776011201bc05102c60e0c04880cf022e028c9b48036822f0e0c02886c5019d03fe0a383c681470e0c0b18051019e0244a56804702e622fc9a5817106de03fc05180e9808e516436380e8814752b40b180510706033c07f83bb297a587cadc80e3003a25f4051815281ff0244a56804702e622fc0b8836f00a20e0c0b180cf290a000c0e580f128b20b94a8994bd008903c639487b70776023c4588f1103a2122435340cf84860244016937d06be072c2fb83bb0eca1db43bc88b10912243a028c38300a2018a04dcffb072a399c24f8dd680a30244023805101e2080441583830136101445f8163295a053c06787650eda0d3c05583c72d9e024c0e78569013a4ebc48740cf8122011c02880f1295a1ff4080945907761ff41c1809b080a0244023805101e21a1c41594ad012a03fc10088bf02e2058c9b485fb05ce1ca405088b10c2e1f64b6d84892b92086c2558165019e045c1ca8997132a4c4a08bc047061e399c0d381588137011c0b18383026a03941c181630122011c02880f1295a05cc45f817106de080404d802d069e047c0a68243030221247ee81eb2336045c02b941501a616620c0d55901ca058c0488047295a00b43008181282a015c28b4181808e52b4227858509b20caa0bcc0252f6607f204dc02d02820394023809128b20f1c074941701361804105417398d20e5460b41718c0e0e545c14163a95a0ef4ad7937c81e33a1c1ca8cd8803b011c1c1801d008e024445881cb01e1057610083c6826b52f400d405180a20244070c13501c104fe09f95192fb601a403995ba827f4e9c034844a80a31f040288091027e03949d3413fa95a1f041c1800300d2018c13287c100a20e0c0ae879f0b6e0244a56800300d21c1c404895511ea0e0c00c94ad000618841ca8063029a17fc2f1824305c2587cae592f325d256e4275804b00be01741e9813f064202b4156926b02450576a5687c10006018c30e809100d2375c0ae86211b3e1274a5e896282bb000c07ac06904c90146048805101ea52b404a8d9f01ca1cc207ac05101220386608839119b901461c18397072a2e7c02a87c10032090ca56819903ae5564ae4824f182e181c02880e100f2071404a80e52006172466140e181ea0792028c7c10032181ca568c170486322402a81d703ce06640488cd102ba01e407a88fb01ba16640289459012a0ef466180e1034e498a0aec3ab126d052e415801882930d7cc1281aa828f04e4134411582d609440ac917f022a45ea0a2c3550e2d03667da81911f45024e97983f6801b011c06c81ab2e560034049413fada24e3c19740a981ca011c2f185e70b6e01a40fd87050d021b74054830d0b621ea4404895311c64a5c6cd8201027e08aa054c0a91bc236ac99e883a827f1c1418685b109e213cc3d485411a8e20246cd893d12aa364c48690c927ce18f46c540e5828a00b40a7814d01ca04fcb8b80aa81cb0ec4072414581ca00b447f9628827f03941de84bf06ad03961f28145005a01a40728845284201d40169717034503960a2802d108a00b41a68069028a051c315813f0ff600b40728cf8828b011c0a4813f003607240a5834d0289052e0a4813f02961384bf68608829704fc0e481450032159467c4149827e006c0e4862b074e20ac0a48019156a18220a4c1c92e9a18220a2c1c921ba1384071869e827f4da40164069af464b1cb1480690bca4b1c41597172f4604fc1f281450c56107c2ba9434828b011c91f9369003501a62f292c72f464ad43b5813f008e1fec1d883a700d258d431596b9247e182209fc5e507ca0a9c39492c701ba5e8c415844f2e2e4ad43b1877909ce0c1409f80752f32009400c86310732516406983bb077a555c30b81f3076a19542218122827f179402397a3057a5ae4314801b074e182209ac397072a2e7a097c681297639aa095cc791901016e0aa805a825300d40aa802d0b2a06dc41285f4823b20942ca8dc6820f36ac9928c9481fb20945e885ad104a262472540c39f4a062c644401b803a006a03ec2f1001d00b6a5e804700fa00b4061823a805b011c03e80010059030e1de805a813f) (ReplayFast.packedGroup 6 0x514c2aa800680c30fc4a08957502ee0da418a4055807a10a455c405182ae006a027c02d01ca0552024c047274e00240168ab501c65e64a5e8608808b00440234013802602ba014cac7108a258a009c401002600b4422802d02aa03ac02496b70c92003c9b4806b002a5e1c86e804517e6006c20d83bd07864dd4a478029024607f45eb94bb21e63944654928f0a0e4a12022c3b1005a1924007932102aa13649b487f9102e0e9c1d7807d243601bc0224049805a1c34990404580422f5a009c67300e6192420093210bea572c02280eb2d6e004c40d8f5912222b1a022c649001e17d4ae580eb2d6e2404009840107ce5e1ca298ab50e2e03dc520979926ea0f141f8957517ae206c0c7403f823e002201cc039164500eebb8847a80730dd41b48cfc804b0034023401f8732003200ecc9506da31b200ac0eb006a126400987250be2573c227800f2f820f9c2c297990ed6007a009c01301d600d430d8195008e32441b688fd2752252c9ae9152802703ac009819f008e128424f8d47006a186c0958387021d004e075803501ad00461d8800d8006004c0a6814f001a0044a47800b0ffa008c1de95c1004a139400a82dd28b6237c34386d101f258a200ac0450021004e008804f00050046006800b002600540019173011252f4001801d001a002c0098015002200e497995b90092057c1f7403980060d3c1a8800d0016004c00a80110ffa01d4aac92f32c3e012402b812109ba069ca1a97490d0e00fc86c8fe923220a0cae491c3005e009c05d91e105d5007608f800a802b005408f4013801a0eec001801100465b3c418400b801a024400593a700a9002e0068003006e002c0098379078e50cc00e80090035007607194ad28b60924a108105048e1b64048800904b200e2009c00b006e000c0098075003a57041e38e65286a029c121974928b2044c31d95cd05ca031200ec0030026003403980948027002c006801300e604d2009c00b001a000c1e394330039002e1de95c10786000c00c884f11ae00dc006801101221ff4a47804507ce0b74b91945b020a002c0f895b50dc2067441e962903be04f432686810076056c1fc84b3089a0cb405a8013051a4f3c6528926808b56bc001403780c2003601b80030022003402a83c5029605a4b678dc3106100360a58003010600149b480370022011400687d90c4220c2006c0dd0c3a02440d783c710564bac071807100d204fc006404580060de457b83790006020c00293690c3a00dc2ff8011286a1f640228f3b12c61b7cb3a961f2b72009c0b5845d05ce467c27591bf007e43647cd9077017a30dc026809702162e4a022c621010500de0418621000652b457b808300060144a5683bb01f600149b4824300224bccb0f882b00ba01fc14c804524d600da028c0830006004402882ad078a0afc16287d930da02da041c08d026a02340728003002202443fe807510560064049862b0a4e023ca1080a5012a399406483e705ba516c36c86e1036a0bb42e78087010502561bc80a2811f023c0014093800648fc047d4ad0145023600180e5009f0ef400595ae80070044a5e80032ab206940b0955c8007000c008818d0c4206aa001cd27002202443fe802d0262000c03181cb0bee1edc0468591297a0a3c23f804e811b00b400187b70db501160468403015a18743968962806f3444091401d8006006a008c0470122004407085b50ab21572008c037008e52b41c180910ffa004402a83c5057e0eeca2c937d0eca1db43bc94bd011e16dc04a95bb2d9e024c0e780ab027614041f5821701a611c4148882b008a007447c4095811e52f400883bb28b21de43b68765070657041e082c5058601541218091012a4e9c2fb85f90abe4a9429b87290912046204ac08f297a00441dd937d28b20b943bc876d0706570404886190c3a025429b85fd0e52544c42e4095811e52b400883bb26fa0afca5e82c5078a00dc023965d008a1684586408f870600441dd937d28b2011c1e2808f01b602aa047c075026900761c183950c0e01e41b8899f1309004605083bd01420074a5680c70006024404a85fb0f6e023c28183830bf210140088089008e090c3fe94bd126614dc02e833b023e0b5404c810106bd02663e083830ffa1d94171834f289e5ec43018ac709ee3f8c2a5913f0cde13ac21683b92bb10256050801d018e0e0c04880990bee018c06380a10706024400e80990bee1014a568003069e090c04a80890e52185cae480110ffa22c424282b100ee120c05c84890f8200dc02392f32b724bac09091cb023e44fc34388c5019a16b40ac80e8813352b404c8002802352f400840998bda521407880ce812b4da4a8640118122011c0508089003a069c074817b02fe52b4063800307061ff400882a11162100c8d681ab208217ec128834f1f421ddc3f140118142022404894ad008e00740638003006e090c1c187fd012a0044ae486172aaa1ca42fc85fb013210143db83b30f6e1e443bb905701a90046a888047034e03a40bd81750ffa00441a780752db616cc0b5956d1f763f0c26e872d0d0e3f22063c01d006e52b406340e98c0e0e545b840c7805a52f406340a380ea4bcc051961e818f011c1c1801b00ea16b42d9956d25e6028e071805702a65584a0a401d818e039401686c5018e039405194bd0039031e05180a106c2))) (q (ReplayFast.packedGroup 6 0x11c9b480e32f325e1cb81802900420092014c0031056209412b849d007100960778fe6804305ac0b7845d004a41d4111811b235d002e0138003002a20ac02380e300165e6401040278006005441588250bfe007473d804726d2038c1b09677077602241d38037001e013c0aa8ab50e2e2114bc383070c3a186403485810436100c02583d301ce258c17397030866084c2168ccf0f7e49ac060803101021b7c40087c50b66009c08a8b2d096e509a012c16b02de435a010c01d008e4da4418806702da05bc06c401da97a000c00a8005081618ac1f28473008e016c0798050802b188441583b1008e00dc0274013800620ac005801906a655fa001c021077a000c1d880208007009401a800f07ce008407680250006007407e8035001e0f9c3fc802100261dac26c8520802700740018021004a03f401481ed006a004c02385c3078a523c9ba8015078600cc40a87b9024624444ff922f00763e42019c01d0006008401280fd005207b401a8013008e170c1e2948f26ea005400783e70ff25f9423e803303720f2c12e810b1c7e43cc895806d00763bc4a1c8f0d026500a601a800f0f7617bc26f895f2a7214ec55b8553016100760128035001e0f9c0018013004200740148055008e4dd407681b900864be43b0849f1551010e021804680ab0084012801d0052572c0238033806a4dd40dc80330087489c0aa8015031d00ce0168761002a17d2014c021000600740128035001e0f9c009969f0066011c076887b052e00a42a193d28053456c88a818724a100760128035001e0f9c001801300420074b4f8033008e03b443d80290a8624447b04029804a008401a8033052e000cb4f93d30025007602a8003004a00d4009800f0042010c00e802917e604bc24f804726ea523c2e381b902464a3a014c055008600740018025006a004c0078021005231d42ca8cbb078a17bc4808caf008e150c3cb810900f2607c5cf402980aa010c00e8021078a000c01280350026127c010804726ea06e4014815500f6458c09483871a3500a601093750372009401a800f07ce03b402380030026127c2f78901005206846898283012e042ca8c905080530e1c456814324da458c2a18819244e537c5f1401d804a00d40108cfd003a00a400a80570bde546c6dc804726ea042c1c381b92235015e0128035005233f408384d9002a00845f98dcf1a8e1bac4518bcb0aa2286202ac003004a00d400985ad0006009401a8013004201540198039109e235c20b8057165649c424f83c5006a011c9ba81b900c2042c68985ef0f7602c498f40619ef643f2019c0352f0e055448885f10065015e0128035082e0da40a080030026008401c849f0b2a2d9c02b85ef1202011c9ba8b5d070e06e44b0405797e62ddc59f8689279a1abc58197e716b901560168003004a00d400985ad004a00d4010800f07ce03b41e19375008e0f1420b80551656015c97c85f1002a344c0dc8f591c7e042caac8f7a80af009401a800324e2004a02ac025004200d400783e701da011c20b8143070e0da486090370bde17cc0948b668087000c01280350b5a004a01dc06d0d320f2a014c11d1b7d009600193a6804300840018047004a00a407194bd274e00d40aa9799002a182452085f12d6d00a60018073008e00849d383a7006a038ca5e9799003500960108003274e00d455a40218006011c0168073274e0fdc40d81da800f0ee430382b52cc9000e40f8007077a008402383a7125e011c0108007074e000c00782e90d26069c1db808907760ef401687c12a223f3c95194bd060e084c0d68077005e049419888a503a600a405c84a28043001c010834d0049008607180070776207c01d95cb00420ef41d380472f321c5c2c380de80430084007881f000e02241dd830706c20ef41d381d90b5a07d4804974d0c1e07545c1403b801e001c17c83e70f6e18944944021800e1aa467c87d109de24a2003c7c1000e00ec00782e907ce0cdc40f8047297a010c04e847109c21f443f385e100aa39ec0718ab52f3215141ee810d02a21824814856700ca17ec2318057078e24e405f802107420854102828300c20f540b6816f1fc901860928f8306622b0c3f488a080af0ebc088893110610156b2f802c8087010ca5e800700aa00b40dd83f701a204b418b863512ba164202ac043297a011c003803b01c62ad40aa97990c1217b4b5b4043a97a011c003803b001e0cdc40f87c100860f1c1d0828300aa038c55a81552f325e1c86e87170c124bbc26f85ed0fce24b421c84150cde09b202ac3c7008e47acaac810303fe0a4c02a8167024a42d202ac00f05d207fc77b842b1e763db41098f83066209341b48375114a2f5c4d389a50945010ea5e8047000e00ec40f83af005252f402380b3008e2ad40aa92a9106216ec2d6809a807701543fe804300c21ddc01d961f0c16164201dc7fd00aa010c03087770a8e015c003835d0076517c1fb4061808e00341a980531251010e02a8035000e010c3b2852308e1010e02a8007006a1ff4021847080ab001c01a87b70fa211c2003c3b1103e0f0c09b83c5008e52f4a47882112224fd4008803d21ba1c5c003826903f243cc9d281d8807b011c34980cb0b560152003c137078a207ca47891127ea011c008800f26ea4c0cbc390dd2c521c5c0aa826903b224c4250803d00c2) (q (ReplayFast.packedGroup 5 0x3ac06e80ae800302440038001001200141d380488013000400580e32f3252f40238007000600fc00d4001a97a002c00380232e56001c001811f0012011c00683a7003e002c02880e300ea0004a1081531c124aa423884e100b1002e005800f1042003c310802c801f001c001803f0059002e001802d000e146c494808501d65a6c93d845508a6002c1fb80090d6e1ddc055800e8017001c00180eb008e00441de83b10079001e00180dc800b047c001c04700260e9c001800b005a001400c808b297a556400a801302c22b1c0d6801700d2018c00782e9060e0bfc951800b00325564001801508ae083c03b802d0c32497ca5e81ad024e00bc216808b00260eec0448fcf0172001c2208ebb0f96223c188828323c20ada00cc0150026002c1d3892f008d005600a80028027000c00a800b00060fdc00986190c3a52f40239559035607fc149816700324f0c05483af229100660058003002652f402383f72ab20a4c0ff8167216a001400b800b07ee5564a5e80470356014cb4d827309b2003c7ab86cf075e03dc11f40178186042c3ea859f0b6a3862009c02d0017000c071801d26d2011c00a802700160394239815300ea1822005c0270006005441588250bfe007473d804726d2038c0a0861d0c32004c520800b005205141d783ad2dfa05540e59513043624e497782e7003e0064231943f202e00840f891d325e6017c02e8123035205f476e8017004a23e458584d10185005e2138017085a11740264021800620942ff801d002600a4b7e861d004e005400583af25de011c0aa83531056006430c936901c6544c0e5934b028a290473d8d01039a191c25381a9090e078c2758021000620942ff801d1cf6004c014934b10565bf430e8027002a002c1d792ef039a05541a980e30396051400c8d010c8e06a40f184eb094e121c0208047003e50fca8983ad148218649b48025018605b477682551f6a3e8c08d8fec8027009c02380e300263a7a014c58101c6000c41283cf0c3a009c00a882b1cf6002c0a283af25de0eb40148019193a09dc9448715001e5e641d08281038e1a92014c003003a01a402386190c3a009c00a8a4100160ebc97780a909d600a400f9421105624e404f821b26d20b9c018802502da3ed47f88fe50f8600cc015807700823faa019c2130006005441285ff003a50849b48f9b008e05044208c37114e042c38c837325e100c60018619002a01a4023861d004e290400583af25de02a42758029003e50840b780030c3200542ff801d26d20b9c30e802700160ebc97789391482011c1ea802102d6084cb81944925ca0f242694029804e000c00a85ff003a) (ReplayFast.packedGroup 0 0x300020114001c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36712 : (runProg 6 (evenMask 217) (s36712,get4 s36712 0) p36712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h74 h78 h79 h91 h96 h102 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s36712 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u46 Z3178 46),Z6801,(R u1 Z5 1)⟩,⟨(R Z969 u91 91),Z4691,Z7567,(R Z969 u91 91)⟩,⟨Z1788,Z5302,Z1788,Z1788⟩,⟨(R u46 Z2455 46),(R Z5777 u126 126),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z228,Z3505,Z6944,Z228⟩,⟨Z1128,(R Z4978 u79 79),Z7818,Z1128⟩,⟨Z2011,(R (R Z5447 u91 91) u102 102),Z2011,Z2011⟩,⟨Z2666,(R Z5868 u126 126),Z2666,Z2666⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u78 78),Z3756,Z7238,(R (R u74 (R Z491 u66 66) 74) u78 78)⟩,⟨(R u74 Z1328 74),Z5070,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R Z2183 u110 110),Z5543,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z2805 u102 102) u126 126),Z6258,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨Z714,Z4220,Z7409,Z714⟩,⟨(R (R Z1551 u78 78) u126 126),Z5191,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2334,(R (R Z5691 u102 102) u126 126),Z2334,Z2334⟩,⟨(R u57 Z2948 57),Z6594,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3298 128),Z6841,(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4904 u79 79),Z7637,(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),Z5333,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2490 128),Z5798,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z317,Z3581,Z7003,Z317⟩,⟨Z1176,(R Z5009 u79 79),Z1176,Z1176⟩,⟨Z2044,(R Z5470 u91 91),Z2044,Z2044⟩,⟨Z2698,Z5998,Z2698,Z2698⟩⟩,⟨⟨Z546,Z3826,Z7263,Z546⟩,⟨Z1396,(R Z5103 u102 102),Z1396,Z1396⟩,⟨Z2224,Z5568,Z2224,Z2224⟩,⟨(R u117 Z2844 117),Z6316,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z758,(R Z4373 u102 102),Z7436,Z758⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5221 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z5709,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u57 Z3001 57),Z6714,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3352,Z6903,(R u4 Z151 4)⟩,⟨(R u117 Z1062 117),(R Z4930 u79 79),Z7676,(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),Z5383,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2584,(R Z5826 u126 126),Z2584,Z2584⟩⟩,⟨⟨(R u4 Z352 4),Z3635,Z7179,(R u4 Z352 4)⟩,⟨Z1212,(R (R Z5027 u79 79) u126 126),Z1212,Z1212⟩,⟨(R Z2080 u102 102),(R Z5490 u91 91),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u53 Z2729 53),Z6062,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z599,Z3873,Z7300,Z599⟩,⟨Z1450,Z5138,Z1450,Z1450⟩,⟨Z2245,(R Z5658 u102 102),Z2245,Z2245⟩,⟨(R u128 Z2900 128),Z6402,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z859,(R Z4512 u102 102),Z7458,Z859⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5256 u102 102) u126 126),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2407,Z5731,Z2407,Z2407⟩,⟨Z3052,Z6755,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3427,Z6922,(R u68 Z173 68)⟩,⟨Z1108,(R (R Z4957 u79 79) u91 91),Z7760,Z1108⟩,⟨Z1947,(R Z5413 u126 126),Z1947,Z1947⟩,⟨Z2637,Z5849,Z2637,Z2637⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3696,Z7197,(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1271 121),(R Z5046 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z5522 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2751 117),Z6194,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4092 u79 79),Z7363,(R u46 (R u14 Z656 14) 46)⟩,⟨Z1500,Z5165,Z1500,Z1500⟩,⟨Z2278,(R Z5674 u102 102),Z2278,Z2278⟩,⟨(R u121 Z2932 121),Z6494,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z914 u66 66),Z4608,Z7501,(R Z914 u66 66)⟩,⟨Z1729,Z5282,Z1729,Z1729⟩,⟨Z2425,(R Z5759 u126 126),Z2425,Z2425⟩,⟨Z3092,Z6780,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3232 u64 64),Z6813,(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z4704 u126 126),Z7579,(R u4 Z978 4)⟩,⟨Z1799,(R Z5308 u126 126),Z1799,Z1799⟩,⟨Z2461,Z5783,Z2461,Z2461⟩⟩,⟨⟨Z251,Z3542,Z6972,Z251⟩,⟨Z1137,(R (R Z4994 u79 79) u102 102),Z7825,Z1137⟩,⟨Z2021,(R (R (R Z5452 u91 91) u102 102) u126 126),Z2021,Z2021⟩,⟨Z2671,Z5954,Z2671,Z2671⟩⟩,⟨⟨Z500,Z3776,Z7243,Z500⟩,⟨(R u74 Z1334 74),Z5077,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2196,Z5548,Z2196,Z2196⟩,⟨(R u53 Z2810 53),Z6270,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z718,Z4309,Z7418,Z718⟩,⟨Z1566,(R Z5196 u102 102),Z1566,Z1566⟩,⟨(R Z2345 u110 110),(R Z5695 u102 102),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z2953 57),Z6618,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u128 (R u96 Z3308 96) 128),Z6846,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4911 u79 79),Z7645,(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),(R Z5352 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 Z2500 128),(R Z5805 u126 126),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z330,Z3587,Z7011,Z330⟩,⟨Z1180,(R Z5013 u79 79),Z1180,Z1180⟩,⟨Z2055,(R Z5474 u91 91),Z2055,Z2055⟩,⟨Z2705,Z6018,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z563 4),Z3830,Z7278,(R u4 Z563 4)⟩,⟨Z1404,Z5112,Z1404,Z1404⟩,⟨Z2232,Z5576,Z2232,Z2232⟩,⟨(R u117 Z2848 117),Z6330,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z771 14),(R Z4416 u126 126),Z7442,(R u14 Z771 14)⟩,⟨(R u96 Z1637 96),Z5232,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u46 Z2362 46),Z5714,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 Z3011 57),Z6719,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3359,Z6907,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z4936 u79 79),Z7703,(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z5395 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2600,Z5834,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z366 68),Z3644,Z7183,(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),(R Z5032 u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2086 57),(R Z5496 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2737 117),Z6078,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z615,Z3877,Z7305,Z615⟩,⟨Z1472,(R Z5146 u126 126),Z1472,Z1472⟩,⟨Z2264,(R Z5662 u102 102),Z2264,Z2264⟩,⟨(R u128 Z2905 128),Z6418,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z887,(R Z4548 u126 126),Z7466,Z887⟩,⟨Z1659,Z5261,Z1659,Z1659⟩,⟨Z2411,Z5737,Z2411,Z2411⟩,⟨(R Z3073 u64 64),Z6762,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3463,Z6926,(R u1 Z180 1)⟩,⟨Z1116,(R (R Z4963 u79 79) u91 91),Z7779,Z1116⟩,⟨Z1986,(R Z5417 u126 126),Z1986,Z1986⟩,⟨Z2646,Z5854,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z424 65),Z3721,Z7205,(R u65 Z424 65)⟩,⟨Z1288,(R Z5050 u79 79),Z1288,Z1288⟩,⟨Z2131,(R Z5526 u102 102),Z2131,Z2131⟩,⟨(R u53 Z2755 53),Z6210,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4115 u79 79) u126 126),Z7368,(R u14 Z666 14)⟩,⟨(R u14 Z1508 14),Z5171,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2284,(R (R Z5678 u102 102) u126 126),Z2284,Z2284⟩,⟨(R u121 Z2936 121),Z6522,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z935,Z4636,Z7509,Z935⟩,⟨Z1741,Z5289,Z1741,Z1741⟩,⟨Z2432,Z5764,Z2432,Z2432⟩,⟨(R u128 Z3096 128),Z6784,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,Z6821,(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4716 u126 126),Z7591,(R u4 Z986 4)⟩,⟨Z1808,(R Z5312 u126 126),Z1808,Z1808⟩,⟨(R u46 Z2469 46),Z5787,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R (R (R Z280 u66 66) u78 78) u102 102),Z3550,Z6982,(R (R (R Z280 u66 66) u78 78) u102 102)⟩,⟨Z1153,(R (R Z4999 u79 79) u102 102),Z1153,Z1153⟩,⟨Z2026,(R Z5457 u91 91),Z2026,Z2026⟩,⟨Z2678,Z5970,Z2678,Z2678⟩⟩,⟨⟨Z517,Z3786,Z7250,Z517⟩,⟨Z1347,Z5084,Z1347,Z1347⟩,⟨Z2214,Z5555,Z2214,Z2214⟩,⟨(R u53 Z2820 53),Z6286,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z722,(R Z4344 u91 91),Z7425,Z722⟩,⟨Z1570,(R Z5208 u91 91),Z1570,Z1570⟩,⟨(R u46 Z2350 46),(R Z5699 u102 102),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z2975 121),Z6642,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3317,Z6851,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4920 u79 79),Z7650,(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),(R Z5359 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5814 u126 126),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3594,Z7028,(R u4 Z335 4)⟩,⟨Z1189,(R Z5017 u79 79),Z1189,Z1189⟩,⟨Z2064,(R Z5480 u91 91),Z2064,Z2064⟩,⟨Z2715,Z6038,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z577 68),Z3854,Z7285,(R u68 Z577 68)⟩,⟨(R Z1420 u32 32),(R Z5128 u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2236,(R Z5584 u126 126),Z2236,Z2236⟩,⟨(R Z2881 u64 64),Z6350,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4488 u102 102),Z7447,(R (R Z806 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5248 u102 102),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z5719,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R u57 Z3015 57),Z6728,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3378,Z6911,(R u68 Z161 68)⟩,⟨Z1088,(R Z4942 u79 79),Z7736,Z1088⟩,⟨(R u117 Z1913 117),Z5402,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2607,Z5838,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z373 68),Z3675,Z7189,(R u68 Z373 68)⟩,⟨(R u96 Z1228 96),(R Z5037 u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2100 57),(R (R Z5501 u91 91) u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2741 117),Z6094,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3882,Z7334,(R (R Z646 u78 78) u79 79)⟩,⟨Z1481,Z5151,Z1481,Z1481⟩,⟨Z2269,(R Z5666 u102 102),Z2269,Z2269⟩,⟨(R u57 Z2918 57),Z6442,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z895,Z4572,Z7472,Z895⟩,⟨(R u65 Z1692 65),Z5269,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2415,Z5746,Z2415,Z2415⟩,⟨(R u128 Z3084 128),Z6768,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3488,Z6934,(R u65 Z207 65)⟩,⟨Z1120,(R Z4968 u79 79),Z7785,Z1120⟩,⟨Z2002,(R Z5424 u91 91),Z2002,Z2002⟩,⟨Z2656,Z5859,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z431 65),Z3729,Z7220,(R u65 Z431 65)⟩,⟨(R Z1313 u10 10),(R Z5055 u79 79),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u46 Z2147 46),(R (R Z5530 u102 102) u126 126),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u53 Z2759 53),Z6234,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z706,Z4148,Z7395,Z706⟩,⟨Z1518,Z5177,Z1518,Z1518⟩,⟨Z2290,(R Z5683 u102 102),Z2290,Z2290⟩,⟨(R u121 Z2940 121),Z6542,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z942,Z4649,Z7520,Z942⟩,⟨(R (R Z1761 u66 66) u102 102),Z5294,(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨Z2441,Z5769,Z2441,Z2441⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6788,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3245 128),Z6827,(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4725,Z7618,(R u68 Z999 68)⟩,⟨Z1816,(R Z5326 u91 91),Z1816,Z1816⟩,⟨(R u128 Z2486 128),(R Z5794 u126 126),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨Z302,Z3574,Z6995,Z302⟩,⟨Z1161,(R Z5003 u79 79),Z1161,Z1161⟩,⟨Z2030,(R Z5465 u91 91),Z2030,Z2030⟩,⟨Z2691,Z5982,Z2691,Z2691⟩⟩,⟨⟨(R Z541 u79 79),Z3799,Z7255,(R Z541 u79 79)⟩,⟨Z1364,(R (R Z5090 u91 91) u102 102),Z1364,Z1364⟩,⟨Z2220,Z5563,Z2220,Z2220⟩,⟨(R u117 Z2834 117),Z6306,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z728,(R (R Z4364 u91 91) u126 126),Z7431,Z728⟩,⟨(R u96 Z1581 96),(R Z5214 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u46 Z2354 46),(R Z5704 u102 102),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 Z2982 121),Z6666,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3331,Z6871,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4925 u79 79) u102 102),Z7657,(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),Z5369,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2560,Z5819,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z345 4),Z3613,Z7175,(R u4 Z345 4)⟩,⟨(R Z1207 u32 32),(R Z5021 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2076,(R Z5485 u91 91),Z2076,Z2076⟩,⟨(R u53 Z2721 53),Z6046,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z3861,Z7296,(R u74 (R u68 Z586 68) 74)⟩,⟨(R u96 Z1438 96),(R Z5132 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2240,(R Z5654 u102 102),Z2240,Z2240⟩,⟨(R u128 Z2894 128),Z6366,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4500 u102 102),Z7453,(R u65 Z845 65)⟩,⟨(R u96 Z1646 96),(R Z5252 u102 102),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2402,(R Z5723 u126 126),Z2402,Z2402⟩,⟨(R u121 Z3036 121),Z6751,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3386,Z6917,(R u68 Z169 68)⟩,⟨Z1099,(R (R Z4952 u79 79) u91 91),Z7748,Z1099⟩,⟨(R u46 Z1935 46),Z5407,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2613,Z5843,Z2613,Z2613⟩⟩,⟨⟨Z384,Z3689,Z7193,Z384⟩,⟨(R u57 Z1242 57),(R Z5042 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2115 121),(R (R Z5506 u91 91) u126 126),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2745 117),Z6176,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3886,Z7356,(R Z650 u78 78)⟩,⟨Z1496,Z5157,Z1496,Z1496⟩,⟨Z2273,(R (R Z5670 u102 102) u126 126),Z2273,Z2273⟩,⟨(R u57 Z2927 57),Z6458,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z903,Z4593,Z7480,Z903⟩,⟨Z1706,Z5274,Z1706,Z1706⟩,⟨Z2419,Z5753,Z2419,Z2419⟩,⟨Z3088,Z6774,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3498,Z6938,(R u65 Z214 65)⟩,⟨Z1124,(R Z4972 u79 79),Z7803,Z1124⟩,⟨Z2007,(R (R Z5443 u91 91) u102 102),Z2007,Z2007⟩,⟨Z2661,(R Z5864 u126 126),Z2661,Z2661⟩⟩,⟨⟨(R u74 Z482 74),Z3735,Z7228,(R u74 Z482 74)⟩,⟨(R u74 Z1320 74),(R Z5061 u102 102),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2176,Z5538,Z2176,Z2176⟩,⟨(R u53 Z2763 53),Z6246,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z710,(R Z4184 u126 126),Z7402,Z710⟩,⟨(R u96 Z1527 96),Z5186,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2294,(R Z5687 u102 102),Z2294,Z2294⟩,⟨(R u121 Z2944 121),Z6574,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4668 u126 126),Z7528,(R Z964 u91 91)⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨(R Z2451 u79 79),Z5773,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6796,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3180 u64 64),Z6803,(R u1 Z7 1)⟩,⟨Z970,Z4692,Z7568,Z970⟩,⟨Z1789,Z5303,Z1789,Z1789⟩,⟨(R u46 Z2456 46),Z5778,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u14 Z242 14),Z3531,Z6949,(R u14 Z242 14)⟩,⟨Z1129,(R (R Z4991 u79 79) u102 102),Z7820,Z1129⟩,⟨Z2012,(R (R Z5448 u91 91) u102 102),Z2012,Z2012⟩,⟨Z2667,(R Z5869 u126 126),Z2667,Z2667⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u78 78),Z3761,Z7239,(R (R u74 (R Z492 u66 66) 74) u78 78)⟩,⟨Z1329,(R Z5071 u126 126),Z1329,Z1329⟩,⟨Z2189,Z5544,Z2189,Z2189⟩,⟨(R u53 Z2807 53),Z6260,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z715,(R Z4248 u126 126),Z7412,Z715⟩,⟨Z1553,(R Z5192 u126 126),Z1553,Z1553⟩,⟨Z2336,(R Z5692 u102 102),Z2336,Z2336⟩,⟨(R u57 Z2949 57),Z6602,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 (R u96 Z3299 96) 128),Z6842,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z4906 u79 79) u91 91),Z7641,(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),Z5336,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2497 128),(R Z5800 u126 126),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z323,Z3583,Z7004,Z323⟩,⟨Z1177,(R (R Z5010 u79 79) u126 126),Z1177,Z1177⟩,⟨Z2047,(R (R Z5471 u91 91) u126 126),Z2047,Z2047⟩,⟨Z2699,Z6002,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z551 4),Z3827,Z7267,(R u4 Z551 4)⟩,⟨Z1397,Z5104,Z1397,Z1397⟩,⟨Z2225,(R Z5570 u126 126),Z2225,Z2225⟩,⟨(R u117 Z2845 117),Z6318,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z759 14),(R Z4375 u102 102),Z7438,(R u14 Z759 14)⟩,⟨(R u96 Z1634 96),(R Z5223 u102 102),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u46 Z2359 46),Z5710,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u57 Z3002 57),Z6716,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3353,Z6904,(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z4933 u79 79),Z7688,(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),Z5386,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2585,(R Z5830 u126 126),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z353 4),Z3639,Z7180,(R u4 Z353 4)⟩,⟨(R u96 Z1213 96),(R Z5028 u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2081,(R (R Z5492 u91 91) u126 126),Z2081,Z2081⟩,⟨(R u53 Z2732 53),Z6066,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u14 Z602 14),Z3874,Z7301,(R u14 Z602 14)⟩,⟨Z1469,Z5141,Z1469,Z1469⟩,⟨Z2248,(R Z5659 u102 102),Z2248,Z2248⟩,⟨(R u128 Z2902 128),Z6406,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z864,Z4520,Z7459,Z864⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5257 u102 102),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2408,Z5733,Z2408,Z2408⟩,⟨Z3062,Z6758,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3428,Z6923,(R u68 (R Z174 u66 66) 68)⟩,⟨Z1110,(R (R Z4958 u79 79) u91 91),Z7766,Z1110⟩,⟨Z1977,Z5414,Z1977,Z1977⟩,⟨Z2639,(R Z5850 u126 126),Z2639,Z2639⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3706,Z7199,(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1279 121),(R Z5047 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R Z5523 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2752 117),Z6198,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4095 u79 79),Z7364,(R u14 Z660 14)⟩,⟨Z1505,Z5168,Z1505,Z1505⟩,⟨Z2279,(R Z5675 u102 102),Z2279,Z2279⟩,⟨(R u121 Z2933 121),Z6498,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z915 u66 66),Z4612,Z7502,(R Z915 u66 66)⟩,⟨Z1734,(R Z5283 u126 126),Z1734,Z1734⟩,⟨Z2428,Z5761,Z2428,Z2428⟩,⟨Z3093,Z6781,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3233 u64 64),Z6815,(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z4705,Z7582,(R u4 Z980 4)⟩,⟨Z1802,Z5309,Z1802,Z1802⟩,⟨Z2463,(R Z5784 u126 126),Z2463,Z2463⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3545,Z6973,(R (R Z275 u66 66) u78 78)⟩,⟨Z1141,(R (R Z4995 u79 79) u102 102),Z7834,Z1141⟩,⟨Z2023,(R (R Z5453 u91 91) u102 102),Z2023,Z2023⟩,⟨Z2672,Z5962,Z2672,Z2672⟩⟩,⟨⟨Z512,Z3778,Z7245,Z512⟩,⟨Z1336,Z5079,Z1336,Z1336⟩,⟨Z2198,(R Z5549 u126 126),Z2198,Z2198⟩,⟨(R u53 Z2817 53),Z6274,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z719,Z4311,Z7421,Z719⟩,⟨Z1567,Z5200,Z1567,Z1567⟩,⟨(R Z2346 u110 110),(R (R Z5696 u102 102) u126 126),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z2955 57),Z6622,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u128 (R u96 Z3309 96) 128),Z6848,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4912 u79 79),Z7646,(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),(R Z5353 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2502 u110 110),(R Z5809 u126 126),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R Z332 u79 79),Z3589,Z7019,(R Z332 u79 79)⟩,⟨Z1181,(R Z5014 u79 79),Z1181,Z1181⟩,⟨Z2056,(R Z5476 u91 91),Z2056,Z2056⟩,⟨Z2707,Z6022,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z564 4),Z3835,Z7280,(R u4 Z564 4)⟩,⟨(R Z1415 u32 32),(R Z5113 u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2233,(R Z5579 u126 126),Z2233,Z2233⟩,⟨Z2859,Z6338,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z773 14),(R Z4472 u102 102),Z7444,(R u14 Z773 14)⟩,⟨(R u96 Z1638 96),(R Z5233 u126 126),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R Z5715 u126 126),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R u57 Z3012 57),Z6721,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3372,Z6908,(R u4 Z157 4)⟩,⟨Z1070,(R (R Z4937 u79 79) u91 91),Z7721,Z1070⟩,⟨(R u53 Z1885 53),Z5398,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2601,(R Z5835 u126 126),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z367 68),Z3647,Z7185,(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),(R (R Z5034 u79 79) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2089 57),(R (R Z5497 u91 91) u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2738 117),Z6082,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z619,Z3879,Z7311,Z619⟩,⟨Z1473,Z5147,Z1473,Z1473⟩,⟨Z2266,(R Z5663 u102 102),Z2266,Z2266⟩,⟨Z2908,Z6422,Z2908,Z2908⟩⟩,⟨⟨Z888,Z4552,Z7468,Z888⟩,⟨(R u1 Z1663 1),(R Z5266 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,Z5738,Z2412,Z2412⟩,⟨(R Z3074 u64 64),Z6764,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3465,Z6927,(R u1 Z186 1)⟩,⟨Z1117,(R (R (R Z4964 u79 79) u91 91) u126 126),Z7780,Z1117⟩,⟨Z1995,(R (R Z5419 u91 91) u102 102),Z1995,Z1995⟩,⟨Z2647,(R Z5855 u126 126),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z427 65),Z3724,Z7206,(R u65 Z427 65)⟩,⟨Z1310,(R (R Z5052 u79 79) u126 126),Z1310,Z1310⟩,⟨Z2136,(R Z5527 u102 102),Z2136,Z2136⟩,⟨(R u53 Z2756 53),Z6214,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z4116 u79 79) u126 126),Z7380,(R u46 (R u14 Z667 14) 46)⟩,⟨Z1509,Z5173,Z1509,Z1509⟩,⟨Z2285,(R Z5679 u102 102),Z2285,Z2285⟩,⟨(R u121 Z2937 121),Z6526,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z938,Z4637,Z7510,Z938⟩,⟨Z1746,(R Z5290 u126 126),Z1746,Z1746⟩,⟨Z2433,Z5765,Z2433,Z2433⟩,⟨(R u128 Z3097 128),Z6785,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3242 128),Z6823,(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4721 u126 126),Z7594,(R u4 Z987 4)⟩,⟨Z1813,(R (R Z5315 u91 91) u102 102),Z1813,Z1813⟩,⟨Z2472,(R Z5788 u126 126),Z2472,Z2472⟩⟩,⟨⟨Z281,Z3551,Z6983,Z281⟩,⟨Z1155,(R (R (R Z5000 u79 79) u102 102) u126 126),Z1155,Z1155⟩,⟨Z2027,(R Z5461 u91 91),Z2027,Z2027⟩,⟨Z2680,Z5972,Z2680,Z2680⟩⟩,⟨⟨Z519,Z3787,Z7251,Z519⟩,⟨Z1348,(R Z5086 u126 126),Z1348,Z1348⟩,⟨Z2215,(R Z5557 u126 126),Z2215,Z2215⟩,⟨(R u53 Z2821 53),Z6294,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z723,(R Z4356 u91 91),Z7426,Z723⟩,⟨Z1571,(R (R Z5210 u91 91) u102 102),Z1571,Z1571⟩,⟨(R u46 Z2351 46),(R (R Z5700 u102 102) u126 126),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 Z2976 121),Z6646,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3319,Z6853,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4921 u79 79),Z7653,(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R Z5360 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5816 u126 126),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3595,Z7034,(R u4 Z339 4)⟩,⟨Z1192,(R Z5018 u79 79),Z1192,Z1192⟩,⟨Z2065,(R Z5481 u91 91),Z2065,Z2065⟩,⟨Z2716,Z6040,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z580 68),Z3858,Z7290,(R u68 Z580 68)⟩,⟨(R u96 Z1431 96),(R Z5129 u102 102),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2237,Z5585,Z2237,Z2237⟩,⟨(R Z2883 u64 64),Z6354,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4492 u102 102),Z7448,(R u1 Z814 1)⟩,⟨(R u96 Z1643 96),(R Z5249 u102 102),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5720,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u121 Z3026 121),Z6748,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3382,Z6912,(R u68 Z162 68)⟩,⟨Z1090,(R Z4948 u79 79),Z7738,Z1090⟩,⟨(R u117 Z1914 117),Z5403,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2608,Z5839,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z377 68),Z3683,Z7190,(R u68 Z377 68)⟩,⟨Z1231,(R Z5038 u79 79),Z1231,Z1231⟩,⟨(R u57 Z2102 57),(R Z5502 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2742 117),Z6170,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3883,Z7340,(R (R Z647 u78 78) u79 79)⟩,⟨Z1485,Z5153,Z1485,Z1485⟩,⟨Z2270,(R Z5667 u102 102),Z2270,Z2270⟩,⟨(R u57 Z2920 57),Z6450,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z897,Z4580,Z7474,Z897⟩,⟨(R u65 Z1694 65),Z5270,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2416,(R Z5748 u126 126),Z2416,Z2416⟩,⟨(R u128 Z3085 128),Z6769,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3489,Z6935,(R u65 Z208 65)⟩,⟨Z1121,(R Z4969 u79 79),Z7788,Z1121⟩,⟨Z2003,(R Z5428 u91 91),Z2003,Z2003⟩,⟨Z2658,(R Z5860 u126 126),Z2658,Z2658⟩⟩,⟨⟨(R u74 Z469 74),Z3730,Z7221,(R u74 Z469 74)⟩,⟨Z1316,(R (R Z5056 u79 79) u126 126),Z1316,Z1316⟩,⟨(R u46 Z2148 46),(R Z5531 u102 102),(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u53 Z2760 53),Z6236,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z707,Z4152,Z7399,Z707⟩,⟨(R u14 Z1519 14),(R Z5181 u126 126),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2291,(R Z5684 u102 102),Z2291,Z2291⟩,⟨(R u121 Z2941 121),Z6546,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z944,Z4656,Z7522,Z944⟩,⟨(R Z1762 u66 66),Z5295,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2444,Z5770,Z2444,Z2444⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6790,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 Z3247 128),Z6830,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z4727,Z7621,(R u68 Z1002 68)⟩,⟨Z1817,(R Z5328 u102 102),Z1817,Z1817⟩,⟨Z2487,Z5795,Z2487,Z2487⟩⟩,⟨⟨Z303,Z3575,Z6996,Z303⟩,⟨Z1163,(R Z5004 u79 79),Z1163,Z1163⟩,⟨Z2032,(R Z5466 u91 91),Z2032,Z2032⟩,⟨Z2693,Z5986,Z2693,Z2693⟩⟩,⟨⟨(R Z543 u91 91),Z3801,Z7259,(R Z543 u91 91)⟩,⟨Z1366,(R Z5095 u91 91),Z1366,Z1366⟩,⟨Z2221,(R Z5564 u126 126),Z2221,Z2221⟩,⟨(R u117 Z2835 117),Z6310,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z729,(R Z4365 u91 91),Z7432,Z729⟩,⟨(R u96 Z1583 96),(R Z5215 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u46 (R u14 Z2355 14) 46),(R (R Z5705 u102 102) u126 126),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R Z2998 u126 126),Z6678,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3337,Z6875,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4926 u79 79),Z7661,(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),(R Z5371 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2576,(R Z5821 u126 126),Z2576,Z2576⟩⟩,⟨⟨(R u4 Z346 4),Z3620,Z7176,(R u4 Z346 4)⟩,⟨(R Z1208 u32 32),(R Z5022 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2077 u102 102),(R (R Z5486 u91 91) u126 126),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u53 Z2725 53),Z6050,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z3862,Z7297,(R u74 (R u68 Z587 68) 74)⟩,⟨(R u96 Z1439 96),(R Z5134 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2241,(R Z5655 u102 102),Z2241,Z2241⟩,⟨(R u128 Z2896 128),Z6374,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4504 u102 102),Z7454,(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5253 u102 102),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2404,Z5724,Z2404,Z2404⟩,⟨(R u121 Z3037 121),Z6752,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3422,Z6919,(R u68 Z170 68)⟩,⟨Z1100,(R (R (R Z4954 u79 79) u91 91) u102 102),Z7754,Z1100⟩,⟨Z1937,Z5408,Z1937,Z1937⟩,⟨Z2623,(R Z5845 u126 126),Z2623,Z2623⟩⟩,⟨⟨Z387,Z3690,Z7194,Z387⟩,⟨(R u57 Z1248 57),(R Z5043 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z5507 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2747 117),Z6178,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4076 u79 79) u102 102),Z7357,(R Z651 u79 79)⟩,⟨Z1497,Z5158,Z1497,Z1497⟩,⟨Z2274,(R Z5671 u102 102),Z2274,Z2274⟩,⟨(R u57 Z2928 57),Z6470,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z908,Z4596,Z7481,Z908⟩,⟨Z1712,(R Z5275 u126 126),Z1712,Z1712⟩,⟨Z2420,Z5754,Z2420,Z2420⟩,⟨(R u128 Z3089 128),Z6776,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3500,Z6940,(R u65 Z218 65)⟩,⟨Z1125,(R Z4973 u79 79),Z7805,Z1125⟩,⟨Z2008,(R (R Z5444 u91 91) u102 102),Z2008,Z2008⟩,⟨Z2662,Z5865,Z2662,Z2662⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),Z3739,Z7229,(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u74 Z1322 74),Z5063,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u74 Z2177 74),Z5539,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u117 Z2780 117),Z6250,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z711,(R Z4196 u91 91),Z7404,Z711⟩,⟨(R u96 Z1528 96),(R Z5188 u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2295,(R Z5688 u102 102),Z2295,Z2295⟩,⟨(R u121 Z2945 121),Z6582,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z966,Z4676,Z7533,Z966⟩,⟨Z1770,Z5299,Z1770,Z1770⟩,⟨(R Z2452 u79 79),Z5774,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6798,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3211,Z6808,(R u1 Z10 1)⟩,⟨(R u4 Z973 4),Z4696,Z7576,(R u4 Z973 4)⟩,⟨Z1790,Z5304,Z1790,Z1790⟩,⟨(R u46 Z2458 46),Z5779,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u14 Z243 14),Z3536,Z6961,(R u14 Z243 14)⟩,⟨Z1134,(R (R Z4992 u79 79) u102 102),Z7821,Z1134⟩,⟨Z2018,(R (R Z5450 u91 91) u102 102),Z2018,Z2018⟩,⟨Z2668,(R Z5871 u126 126),Z2668,Z2668⟩⟩,⟨⟨Z493,Z3763,Z7240,Z493⟩,⟨(R u74 Z1330 74),Z5072,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2191,Z5545,Z2191,Z2191⟩,⟨(R u53 Z2808 53),Z6262,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z716,Z4252,Z7414,Z716⟩,⟨Z1564,(R Z5193 u91 91),Z1564,Z1564⟩,⟨(R Z2342 u110 110),(R Z5693 u102 102),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z2950 57),Z6606,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u128 (R u96 Z3300 96) 128),Z6843,(R (R u65 Z34 65) u66 66)⟩,⟨(R u68 Z1012 68),(R Z4907 u79 79),Z7643,(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),(R Z5338 u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2498,Z5801,Z2498,Z2498⟩⟩,⟨⟨(R Z328 u79 79),Z3585,Z7006,(R Z328 u79 79)⟩,⟨Z1178,(R Z5011 u79 79),Z1178,Z1178⟩,⟨Z2052,(R Z5472 u91 91),Z2052,Z2052⟩,⟨Z2701,Z6006,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z554 4),Z3828,Z7272,(R u4 Z554 4)⟩,⟨Z1398,Z5108,Z1398,Z1398⟩,⟨Z2226,Z5571,Z2226,Z2226⟩,⟨(R u117 Z2846 117),Z6322,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z760 14),(R Z4413 u126 126),Z7439,(R u14 Z760 14)⟩,⟨(R u96 Z1635 96),Z5228,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u46 Z2360 46),Z5711,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 Z3003 57),Z6717,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3355,Z6905,(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z4934 u79 79),Z7699,(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R Z5388 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2598,Z5831,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z361 68),Z3641,Z7181,(R u68 Z361 68)⟩,⟨(R u96 Z1216 96),(R Z5029 u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2082 u102 102),(R Z5493 u91 91),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 Z2735 53),Z6070,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u14 Z603 14),Z3875,Z7302,(R u14 Z603 14)⟩,⟨Z1470,Z5144,Z1470,Z1470⟩,⟨Z2250,(R Z5660 u102 102),Z2250,Z2250⟩,⟨(R u128 Z2903 128),Z6410,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z882,Z4528,Z7462,Z882⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5259,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2409,Z5734,Z2409,Z2409⟩,⟨Z3068,Z6759,Z3068,Z3068⟩⟩⟩,⟨⟨⟨Z175,Z3430,Z6924,Z175⟩,⟨Z1113,(R (R Z4959 u79 79) u91 91),Z7770,Z1113⟩,⟨Z1982,(R Z5415 u126 126),Z1982,Z1982⟩,⟨Z2644,Z5851,Z2644,Z2644⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3718,Z7200,(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1280 121),(R Z5048 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z5524 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2753,Z6202,Z2753,Z2753⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4104 u79 79),Z7365,(R u46 (R u14 Z661 14) 46)⟩,⟨(R u14 Z1506 14),Z5169,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2280,(R Z5676 u102 102),Z2280,Z2280⟩,⟨(R u121 Z2934 121),Z6506,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z916 u66 66),(R Z4616 u126 126),Z7503,(R Z916 u66 66)⟩,⟨Z1736,Z5284,Z1736,Z1736⟩,⟨Z2429,Z5762,Z2429,Z2429⟩,⟨Z3094,Z6782,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3234 u64 64),Z6819,(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z4707,Z7586,(R u4 Z982 4)⟩,⟨Z1803,(R Z5310 u126 126),Z1803,Z1803⟩,⟨(R u46 Z2465 46),Z5785,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R (R (R Z276 u66 66) u78 78) u102 102),Z3546,Z6976,(R (R (R Z276 u66 66) u78 78) u102 102)⟩,⟨Z1146,(R (R Z4996 u79 79) u102 102),Z7835,Z1146⟩,⟨Z2024,(R Z5454 u91 91),Z2024,Z2024⟩,⟨Z2674,Z5966,Z2674,Z2674⟩⟩,⟨⟨Z514,Z3780,Z7246,Z514⟩,⟨Z1344,Z5080,Z1344,Z1344⟩,⟨Z2207,Z5551,Z2207,Z2207⟩,⟨(R u53 Z2818 53),Z6282,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z720,Z4312,Z7423,Z720⟩,⟨Z1568,(R Z5206 u126 126),Z1568,Z1568⟩,⟨Z2347,(R Z5697 u102 102),Z2347,Z2347⟩,⟨(R u57 Z2956 57),Z6630,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u128 (R u96 Z3310 96) 128),Z6849,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z4913 u79 79),Z7647,Z1023⟩,⟨(R u4 Z1836 4),(R Z5354 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5812 u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z333 u79 79),Z3591,Z7022,(R Z333 u79 79)⟩,⟨Z1182,(R Z5015 u79 79),Z1182,Z1182⟩,⟨Z2061,(R Z5478 u91 91),Z2061,Z2061⟩,⟨Z2713,Z6034,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z566 4),Z3837,Z7281,(R u4 Z566 4)⟩,⟨Z1418,Z5114,Z1418,Z1418⟩,⟨Z2234,(R Z5582 u126 126),Z2234,Z2234⟩,⟨Z2878,Z6340,Z2878,Z2878⟩⟩,⟨⟨(R Z783 u32 32),(R Z4480 u102 102),Z7445,(R Z783 u32 32)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5234,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5717,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u57 Z3013 57),Z6722,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3373,Z6909,(R u4 Z158 4)⟩,⟨Z1076,(R Z4938 u79 79),Z7733,Z1076⟩,⟨(R u117 Z1909 117),Z5399,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2602,Z5836,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z371 68),Z3649,Z7186,(R u68 Z371 68)⟩,⟨(R u96 Z1223 96),(R Z5035 u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2095 57),(R Z5498 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2739 117),Z6090,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z644,Z3880,Z7323,Z644⟩,⟨Z1476,Z5149,Z1476,Z1476⟩,⟨Z2267,(R Z5664 u102 102),Z2267,Z2267⟩,⟨(R u57 Z2914 57),Z6430,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z890,Z4556,Z7469,Z890⟩,⟨(R u1 Z1668 1),Z5267,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2413,(R Z5741 u126 126),Z2413,Z2413⟩,⟨(R Z3075 u64 64),Z6766,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3467,Z6929,(R u65 Z202 65)⟩,⟨Z1118,(R (R Z4965 u79 79) u91 91),Z7782,Z1118⟩,⟨Z1998,(R Z5420 u91 91),Z1998,Z1998⟩,⟨Z2648,Z5856,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z428 65),Z3725,Z7217,(R u65 Z428 65)⟩,⟨(R Z1311 u10 10),(R Z5053 u79 79),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u46 Z2137 46),(R Z5528 u102 102),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u53 Z2757 53),Z6222,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z4117 u79 79),Z7385,(R u46 (R u14 Z668 14) 46)⟩,⟨(R u14 Z1510 14),Z5174,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2287,(R Z5680 u102 102),Z2287,Z2287⟩,⟨(R u121 Z2938 121),Z6534,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z940,(R Z4641 u126 126),Z7512,Z940⟩,⟨Z1752,Z5291,Z1752,Z1752⟩,⟨Z2438,(R Z5766 u126 126),Z2438,Z2438⟩,⟨Z3098,Z6786,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3243 128),Z6824,(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z4723 u126 126),Z7599,(R u4 Z989 4)⟩,⟨Z1814,(R Z5320 u91 91),Z1814,Z1814⟩,⟨(R Z2479 u64 64),Z5789,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z291,Z3564,Z6989,Z291⟩,⟨Z1158,(R (R Z5001 u79 79) u102 102),Z1158,Z1158⟩,⟨Z2028,(R (R Z5462 u91 91) u126 126),Z2028,Z2028⟩,⟨Z2683,Z5974,Z2683,Z2683⟩⟩,⟨⟨Z523,Z3789,Z7252,Z523⟩,⟨Z1349,Z5087,Z1349,Z1349⟩,⟨Z2216,Z5559,Z2216,Z2216⟩,⟨(R u53 Z2822 53),Z6298,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z724,(R (R Z4361 u91 91) u126 126),Z7428,Z724⟩,⟨Z1572,(R Z5212 u91 91),Z1572,Z1572⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z5702 u102 102),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u121 Z2980 121),Z6654,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3325,Z6860,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z4922 u79 79) u91 91),Z7654,(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),(R (R Z5361 u102 102) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5817,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3596,Z7173,(R u4 Z340 4)⟩,⟨Z1198,(R (R Z5019 u79 79) u126 126),Z1198,Z1198⟩,⟨Z2066,(R Z5483 u91 91),Z2066,Z2066⟩,⟨Z2717,Z6042,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z581 68),Z3859,Z7293,(R u68 Z581 68)⟩,⟨(R u96 Z1432 96),(R Z5130 u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2238,(R Z5586 u126 126),Z2238,Z2238⟩,⟨(R u128 Z2890 128),Z6358,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4493 u102 102),Z7450,(R u65 Z840 65)⟩,⟨(R u96 Z1644 96),(R Z5250 u102 102),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z5721,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R u121 Z3027 121),Z6749,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3384,Z6914,(R u68 Z163 68)⟩,⟨Z1093,(R (R Z4950 u79 79) u126 126),Z7739,Z1093⟩,⟨(R u117 Z1917 117),Z5404,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2610,(R Z5841 u126 126),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z378 68),Z3684,Z7191,(R u68 Z378 68)⟩,⟨Z1235,(R (R Z5040 u79 79) u126 126),Z1235,Z1235⟩,⟨Z2105,(R (R Z5504 u91 91) u126 126),Z2105,Z2105⟩,⟨(R u117 Z2743 117),Z6172,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3884,Z7344,(R (R Z648 u78 78) u79 79)⟩,⟨Z1487,Z5154,Z1487,Z1487⟩,⟨Z2271,(R Z5668 u102 102),Z2271,Z2271⟩,⟨(R u57 Z2921 57),Z6454,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z899,(R Z4581 u126 126),Z7476,Z899⟩,⟨(R u65 Z1698 65),Z5271,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2417,(R Z5750 u126 126),Z2417,Z2417⟩,⟨Z3086,Z6770,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3491,Z6936,(R u65 Z212 65)⟩,⟨Z1122,(R Z4970 u79 79),Z7789,Z1122⟩,⟨Z2004,(R (R Z5429 u91 91) u126 126),Z2004,Z2004⟩,⟨Z2659,Z5861,Z2659,Z2659⟩⟩,⟨⟨(R u74 Z470 74),Z3732,Z7224,(R u74 Z470 74)⟩,⟨(R u74 Z1317 74),(R Z5058 u91 91),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u74 Z2166 74),Z5534,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u53 Z2761 53),Z6238,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z708,Z4176,Z7400,Z708⟩,⟨(R u14 Z1520 14),Z5182,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2292,(R (R Z5685 u102 102) u126 126),Z2292,Z2292⟩,⟨(R u121 Z2942 121),Z6558,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z950,(R Z4665 u126 126),Z7525,Z950⟩,⟨(R (R Z1763 u66 66) u102 102),(R Z5296 u126 126),(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R Z2449 u79 79),Z5771,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6791,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3263,Z6834,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z4728,Z7633,(R u68 Z1004 68)⟩,⟨Z1818,Z5329,Z1818,Z1818⟩,⟨(R u128 Z2488 128),Z5796,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨Z304,Z3577,Z6998,Z304⟩,⟨Z1165,(R Z5005 u79 79),Z1165,Z1165⟩,⟨Z2033,(R Z5467 u91 91),Z2033,Z2033⟩,⟨Z2694,Z5990,Z2694,Z2694⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3806,Z7260,(R (R Z544 u79 79) u91 91)⟩,⟨Z1367,(R (R Z5100 u91 91) u126 126),Z1367,Z1367⟩,⟨Z2222,Z5565,Z2222,Z2222⟩,⟨(R u117 Z2836 117),Z6312,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z730,(R Z4367 u91 91),Z7434,Z730⟩,⟨(R u96 Z1588 96),(R Z5219 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u46 Z2356 46),(R Z5706 u102 102),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z2999,Z6682,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3341,Z6901,(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R Z4927 u79 79),Z7673,(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z5378,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2581,Z5822,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z347 4),Z3632,Z7177,(R u4 Z347 4)⟩,⟨Z1209,(R Z5023 u79 79),Z1209,Z1209⟩,⟨(R Z2078 u102 102),(R Z5488 u91 91),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u53 Z2726 53),Z6054,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3866,Z7298,(R u68 Z590 68)⟩,⟨(R Z1444 u91 91),(R Z5135 u102 102),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2242,(R Z5656 u102 102),Z2242,Z2242⟩,⟨Z2897,Z6390,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4505 u102 102) u126 126),Z7455,(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5254 u102 102),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2405,Z5725,Z2405,Z2405⟩,⟨(R u121 Z3039 121),Z6753,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3424,Z6920,(R u68 Z171 68)⟩,⟨Z1104,(R (R Z4955 u79 79) u91 91),Z7756,Z1104⟩,⟨(R u46 Z1939 46),(R Z5410 u126 126),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2634,Z5846,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z398 1),Z3691,Z7195,(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R Z5044 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R (R Z5508 u91 91) u126 126),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2748 117),Z6182,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4080 u79 79),Z7359,(R u14 Z654 14)⟩,⟨Z1498,(R Z5163 u126 126),Z1498,Z1498⟩,⟨Z2275,(R Z5672 u102 102),Z2275,Z2275⟩,⟨(R u57 Z2929 57),Z6474,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z911 u66 66),Z4600,Z7486,(R Z911 u66 66)⟩,⟨Z1715,Z5276,Z1715,Z1715⟩,⟨Z2421,Z5755,Z2421,Z2421⟩,⟨(R u128 Z3090 128),Z6777,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3501,Z6941,(R u65 Z219 65)⟩,⟨Z1126,(R Z4975 u79 79),Z7806,Z1126⟩,⟨Z2009,(R (R Z5445 u91 91) u102 102),Z2009,Z2009⟩,⟨Z2663,(R Z5866 u126 126),Z2663,Z2663⟩⟩,⟨⟨(R (R u74 (R Z488 u66 66) 74) u78 78),Z3741,Z7232,(R (R u74 (R Z488 u66 66) 74) u78 78)⟩,⟨Z1325,Z5065,Z1325,Z1325⟩,⟨(R u74 Z2178 74),(R Z5540 u126 126),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u117 Z2783 117),Z6254,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z712,(R Z4208 u102 102),Z7405,Z712⟩,⟨Z1531,Z5189,Z1531,Z1531⟩,⟨(R u46 Z2299 46),(R Z5689 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z2946,Z6590,Z2946,Z2946⟩⟩,⟨⟨(R Z967 u91 91),(R Z4688 u126 126),Z7534,(R Z967 u91 91)⟩,⟨Z1782,Z5300,Z1782,Z1782⟩,⟨(R Z2453 u79 79),Z5775,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6799,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3231,Z6809,(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z4701 u126 126),Z7578,(R u4 Z976 4)⟩,⟨Z1793,Z5306,Z1793,Z1793⟩,⟨Z2459,Z5780,Z2459,Z2459⟩⟩,⟨⟨(R u14 Z248 14),Z3540,Z6962,(R u14 Z248 14)⟩,⟨Z1135,(R (R Z4993 u79 79) u102 102),Z7824,Z1135⟩,⟨Z2020,(R (R Z5451 u91 91) u102 102),Z2020,Z2020⟩,⟨Z2669,(R Z5872 u126 126),Z2669,Z2669⟩⟩,⟨⟨Z499,Z3775,Z7242,Z499⟩,⟨(R u74 Z1331 74),Z5074,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2194,Z5547,Z2194,Z2194⟩,⟨(R u53 Z2809 53),Z6266,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z717,(R Z4308 u126 126),Z7417,Z717⟩,⟨Z1565,Z5194,Z1565,Z1565⟩,⟨(R Z2344 u110 110),(R Z5694 u102 102),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z2951 57),Z6610,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u128 Z3307 128),Z6845,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4909 u79 79) u102 102),Z7644,(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z5339,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 Z2499 128),Z5802,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R Z329 u79 79),Z3586,Z7007,(R Z329 u79 79)⟩,⟨Z1179,(R Z5012 u79 79),Z1179,Z1179⟩,⟨Z2053,(R Z5473 u91 91),Z2053,Z2053⟩,⟨Z2704,Z6010,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z555 4),Z3829,Z7275,(R u4 Z555 4)⟩,⟨Z1403,Z5111,Z1403,Z1403⟩,⟨Z2230,(R Z5575 u126 126),Z2230,Z2230⟩,⟨(R u117 Z2847 117),Z6326,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z762 14),(R Z4415 u126 126),Z7441,(R u14 Z762 14)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5231,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u46 (R u14 Z2361 14) 46),Z5713,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u57 Z3010 57),Z6718,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3357,Z6906,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R Z4935 u79 79) u126 126),Z7702,(R u117 Z1067 117)⟩,⟨Z1871,Z5390,Z1871,Z1871⟩,⟨Z2599,(R Z5833 u126 126),Z2599,Z2599⟩⟩,⟨⟨(R u68 Z365 68),Z3642,Z7182,(R u68 Z365 68)⟩,⟨(R u96 Z1217 96),(R Z5030 u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2083,(R Z5494 u91 91),Z2083,Z2083⟩,⟨(R u53 Z2736 53),Z6074,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u14 Z609 14),Z3876,Z7304,(R u14 Z609 14)⟩,⟨Z1471,Z5145,Z1471,Z1471⟩,⟨Z2254,(R (R Z5661 u102 102) u126 126),Z2254,Z2254⟩,⟨Z2904,Z6414,Z2904,Z2904⟩⟩,⟨⟨Z885,Z4540,Z7463,Z885⟩,⟨(R u96 Z1653 96),Z5260,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2410,(R Z5736 u126 126),Z2410,Z2410⟩,⟨Z3072,Z6761,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3462,Z6925,(R u1 Z176 1)⟩,⟨Z1114,(R (R Z4960 u79 79) u91 91),Z7773,Z1114⟩,⟨Z1984,Z5416,Z1984,Z1984⟩,⟨Z2645,(R Z5852 u126 126),Z2645,Z2645⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3719,Z7204,(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1282 u91 91),(R (R Z5049 u79 79) u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2128 121),(R Z5525 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2754 53),Z6206,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R (R Z4113 u79 79) u126 126),Z7367,(R u46 (R u14 Z662 14) 46)⟩,⟨Z1507,(R Z5170 u126 126),Z1507,Z1507⟩,⟨Z2282,(R Z5677 u102 102),Z2282,Z2282⟩,⟨(R u121 Z2935 121),Z6514,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z917,Z4620,Z7507,Z917⟩,⟨Z1738,Z5285,Z1738,Z1738⟩,⟨Z2430,Z5763,Z2430,Z2430⟩,⟨(R u128 Z3095 128),Z6783,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3235 u64 64),Z6820,(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z4708,Z7588,(R u4 Z984 4)⟩,⟨Z1805,Z5311,Z1805,Z1805⟩,⟨(R u46 Z2467 46),(R Z5786 u126 126),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R (R (R Z279 u66 66) u78 78) u102 102),Z3547,Z6979,(R (R (R Z279 u66 66) u78 78) u102 102)⟩,⟨Z1151,(R (R Z4998 u79 79) u102 102),Z7840,Z1151⟩,⟨Z2025,(R Z5456 u91 91),Z2025,Z2025⟩,⟨Z2677,Z5968,Z2677,Z2677⟩⟩,⟨⟨Z515,Z3784,Z7248,Z515⟩,⟨Z1346,Z5081,Z1346,Z1346⟩,⟨Z2212,Z5552,Z2212,Z2212⟩,⟨(R u53 Z2819 53),Z6284,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z721,(R Z4328 u91 91),Z7424,Z721⟩,⟨Z1569,Z5207,Z1569,Z1569⟩,⟨(R u46 Z2349 46),(R Z5698 u102 102),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z2974 121),Z6634,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u128 (R Z3311 u126 126) 128),Z6850,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4919 u79 79) u126 126),Z7649,(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),(R Z5356 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5813,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z334,Z3593,Z7024,Z334⟩,⟨Z1186,(R Z5016 u79 79),Z1186,Z1186⟩,⟨Z2062,(R (R Z5479 u91 91) u126 126),Z2062,Z2062⟩,⟨Z2714,Z6036,Z2714,Z2714⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z3841,Z7284,(R u74 (R u68 Z574 68) 74)⟩,⟨(R Z1419 u32 32),(R Z5127 u102 102),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2235,Z5583,Z2235,Z2235⟩,⟨(R Z2880 u64 64),Z6342,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4487 u102 102),Z7446,(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5247 u102 102),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u46 Z2365 46),Z5718,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 Z3014 57),Z6725,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3375,Z6910,(R u68 Z160 68)⟩,⟨Z1087,(R (R Z4940 u79 79) u102 102),Z7735,Z1087⟩,⟨(R u117 Z1911 117),(R Z5401 u126 126),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2605,(R Z5837 u126 126),Z2605,Z2605⟩⟩,⟨⟨(R u68 Z372 68),Z3651,Z7188,(R u68 Z372 68)⟩,⟨(R u96 Z1226 96),(R Z5036 u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2099 57),(R Z5500 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2740 117),Z6092,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z645,Z3881,Z7333,Z645⟩,⟨Z1479,Z5150,Z1479,Z1479⟩,⟨Z2268,(R Z5665 u102 102),Z2268,Z2268⟩,⟨(R u57 Z2917 57),Z6438,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z892,Z4568,Z7471,Z892⟩,⟨(R u65 Z1689 65),Z5268,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2414,(R Z5745 u126 126),Z2414,Z2414⟩,⟨(R u128 Z3083 128),Z6767,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3471,Z6930,(R u65 Z206 65)⟩,⟨Z1119,(R (R Z4967 u79 79) u102 102),Z7784,Z1119⟩,⟨Z2001,(R Z5423 u91 91),Z2001,Z2001⟩,⟨Z2649,(R Z5858 u126 126),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z430 65),Z3727,Z7218,(R u65 Z430 65)⟩,⟨(R Z1312 u10 10),(R (R Z5054 u79 79) u126 126),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2138,(R Z5529 u102 102),Z2138,Z2138⟩,⟨(R u53 Z2758 53),Z6226,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z4120 u79 79),Z7386,(R u46 (R u14 Z672 14) 46)⟩,⟨(R u14 Z1517 14),(R Z5176 u126 126),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2289,(R Z5681 u102 102),Z2289,Z2289⟩,⟨(R u121 Z2939 121),Z6536,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z941,(R Z4643 u126 126),Z7513,Z941⟩,⟨(R (R Z1760 u66 66) u102 102),Z5293,(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,⟨Z2439,Z5768,Z2439,Z2439⟩,⟨Z3102,Z6787,Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3244 128),Z6826,(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z4724 u126 126),Z7602,(R u4 Z990 4)⟩,⟨Z1815,(R (R Z5325 u91 91) u126 126),Z1815,Z1815⟩,⟨Z2485,Z5792,Z2485,Z2485⟩⟩,⟨⟨Z301,Z3566,Z6992,Z301⟩,⟨Z1160,(R Z5002 u79 79),Z1160,Z1160⟩,⟨Z2029,(R Z5463 u91 91),Z2029,Z2029⟩,⟨Z2690,Z5978,Z2690,Z2690⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3793,Z7254,(R (R Z540 u79 79) u91 91)⟩,⟨Z1358,(R Z5088 u91 91),Z1358,Z1358⟩,⟨Z2217,Z5562,Z2217,Z2217⟩,⟨(R u117 Z2833 117),Z6302,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z725,(R (R Z4363 u91 91) u126 126),Z7429,Z725⟩,⟨Z1573,(R Z5213 u91 91),Z1573,Z1573⟩,⟨(R u46 Z2353 46),(R (R Z5703 u102 102) u126 126),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 Z2981 121),Z6662,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3327,Z6869,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4923 u79 79),Z7655,(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),Z5366,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5818,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3599,Z7174,(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),(R Z5020 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2073,(R Z5484 u91 91),Z2073,Z2073⟩,⟨Z2718,Z6044,Z2718,Z2718⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z3860,Z7295,(R u74 (R u68 Z583 68) 74)⟩,⟨(R u96 Z1433 96),(R Z5131 u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2239,(R Z5653 u102 102),Z2239,Z2239⟩,⟨(R u128 Z2893 128),Z6362,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4496 u102 102),Z7451,(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5251 u102 102),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2401,Z5722,Z2401,Z2401⟩,⟨(R u121 Z3028 121),Z6750,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3385,Z6915,(R u68 Z168 68)⟩,⟨Z1098,(R Z4951 u79 79),Z7742,Z1098⟩,⟨(R Z1919 u102 102),(R Z5406 u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2611,Z5842,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z379 68),Z3686,Z7192,(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),(R Z5041 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),(R Z5505 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2744 117),Z6174,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3885,Z7353,(R (R Z649 u78 78) u79 79)⟩,⟨Z1495,(R Z5155 u126 126),Z1495,Z1495⟩,⟨Z2272,(R Z5669 u102 102),Z2272,Z2272⟩,⟨(R u57 Z2922 57),Z6456,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z901,(R Z4583 u126 126),Z7477,Z901⟩,⟨(R u65 Z1700 65),Z5273,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2418,(R Z5752 u126 126),Z2418,Z2418⟩,⟨Z3087,Z6773,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3495,Z6937,(R u65 Z213 65)⟩,⟨Z1123,(R Z4971 u79 79),Z7794,Z1123⟩,⟨Z2005,(R Z5430 u91 91),Z2005,Z2005⟩,⟨Z2660,(R Z5862 u126 126),Z2660,Z2660⟩⟩,⟨⟨(R u74 Z476 74),Z3733,Z7227,(R u74 Z476 74)⟩,⟨Z1319,Z5059,Z1319,Z1319⟩,⟨(R u74 Z2171 74),Z5535,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u53 Z2762 53),Z6242,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z709,(R Z4181 u126 126),Z7401,Z709⟩,⟨(R Z1522 u32 32),(R Z5185 u126 126),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2293,(R Z5686 u102 102),Z2293,Z2293⟩,⟨(R u121 Z2943 121),Z6562,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z956,(R Z4667 u126 126),Z7526,Z956⟩,⟨(R (R Z1764 u66 66) u102 102),Z5297,(R (R Z1764 u66 66) u102 102),(R (R Z1764 u66 66) u102 102)⟩,⟨(R Z2450 u79 79),(R Z5772 u126 126),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6794,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R u96 Z3297 96) 128),Z6839,(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4732 u126 126),Z7634,(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z5332,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2489,Z5797,Z2489,Z2489⟩⟩,⟨⟨Z310,Z3579,Z7001,Z310⟩,⟨Z1172,(R Z5008 u79 79),Z1172,Z1172⟩,⟨Z2038,(R Z5469 u91 91),Z2038,Z2038⟩,⟨Z2696,Z5994,Z2696,Z2696⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3823,Z7262,(R (R Z545 u79 79) u91 91)⟩,⟨Z1394,(R Z5101 u91 91),Z1394,Z1394⟩,⟨Z2223,Z5566,Z2223,Z2223⟩,⟨(R u117 Z2843 117),Z6314,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z731,(R Z4368 u91 91),Z7435,Z731⟩,⟨Z1594,(R (R Z5220 u91 91) u126 126),Z1594,Z1594⟩,⟨(R u46 (R u14 Z2357 14) 46),(R (R Z5707 u102 102) u126 126),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u57 Z3000 57),Z6702,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3351,Z6902,(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),(R Z4929 u79 79),Z7675,(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),(R Z5380 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2582,Z5823,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z351 4),Z3633,Z7178,(R u4 Z351 4)⟩,⟨(R u96 Z1210 96),(R Z5025 u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2079 u102 102),(R Z5489 u91 91),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u53 Z2728 53),Z6058,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3868,Z7299,(R u68 Z592 68)⟩,⟨Z1447,(R (R Z5136 u102 102) u126 126),Z1447,Z1447⟩,⟨Z2243,(R Z5657 u102 102),Z2243,Z2243⟩,⟨(R u128 Z2899 128),Z6394,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4508 u102 102) u126 126),Z7456,(R u65 Z854 65)⟩,⟨(R u96 Z1649 96),(R Z5255 u102 102),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2406,(R Z5730 u126 126),Z2406,Z2406⟩,⟨(R Z3050 u91 91),Z6754,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3425,Z6921,(R u68 Z172 68)⟩,⟨Z1107,(R (R Z4956 u79 79) u91 91),Z7757,Z1107⟩,⟨(R u46 Z1942 46),Z5411,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2635,(R Z5848 u126 126),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z402 1),Z3694,Z7196,(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R (R Z5045 u79 79) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),(R Z5521 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2750 117),Z6190,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4088 u79 79),Z7362,(R u14 Z655 14)⟩,⟨Z1499,Z5164,Z1499,Z1499⟩,⟨Z2276,(R Z5673 u102 102),Z2276,Z2276⟩,⟨(R u121 Z2930 121),Z6486,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z913 u66 66),Z4604,Z7490,(R Z913 u66 66)⟩,⟨Z1726,Z5278,Z1726,Z1726⟩,⟨Z2423,Z5757,Z2423,Z2423⟩,⟨(R u128 Z3091 128),Z6779,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨Z225,Z3503,Z6943,Z225⟩,⟨Z1127,(R (R Z4977 u79 79) u126 126),Z7810,Z1127⟩,⟨Z2010,(R (R Z5446 u91 91) u102 102),Z2010,Z2010⟩,⟨Z2665,Z5867,Z2665,Z2665⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),Z3754,Z7235,(R u74 (R Z490 u66 66) 74)⟩,⟨(R u74 Z1326 74),Z5066,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u74 Z2182 74),Z5541,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u117 Z2786 117),Z6256,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z713,Z4212,Z7406,Z713⟩,⟨(R u96 Z1537 96),(R Z5190 u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2321,(R Z5690 u102 102),Z2321,Z2321⟩,⟨(R u57 Z2947 57),Z6592,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z968 u91 91),Z4689,Z7555,(R Z968 u91 91)⟩,⟨Z1787,(R Z5301 u126 126),Z1787,Z1787⟩,⟨Z2454,Z5776,Z2454,Z2454⟩,⟨(R u46 Z3177 46),Z6800,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36712 ok36712)
