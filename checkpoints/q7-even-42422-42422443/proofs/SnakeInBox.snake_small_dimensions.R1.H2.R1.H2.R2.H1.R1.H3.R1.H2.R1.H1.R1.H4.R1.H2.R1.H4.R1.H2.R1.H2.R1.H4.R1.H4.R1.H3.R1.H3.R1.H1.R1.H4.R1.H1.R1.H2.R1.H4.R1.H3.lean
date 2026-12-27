import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s31652 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 1026913085091496068) (lf 139654083772421) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973352521) (lf 1022435875957178438) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227529) (lf 14765490236) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 139653412601884) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302181903) (lf 87970459942926) (lf 5302181903) (lf 5302181903)) (lf 16175177957)) (node (node (lf 1543675923) (lf 123151744991239) (lf 1543675923) (lf 1543675923)) (node (lf 417827) (lf 1144046259230605370) (lf 417827) (lf 417827)) (node (lf 186922480205844) (lf 990906277163565076) (lf 186922480205844) (lf 186922480205844)) (lf 1859795)) (node (node (lf 10404368996933625331722) (lf 1135009369739460666) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 16980091067) (lf 9298240000213807661152) (lf 16980091067) (lf 16980091067)) (node (lf 6510305367) (lf 101166076067876) (lf 6510305367) (lf 6510305367)) (lf 1139548160517701820))) (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 1116987273641295900) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 5903624713299868942348) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388457) (lf 118761215164496) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 1144027566593130540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843434573) (lf 114358739402766) (lf 62127843434573) (lf 62127843434573)) (lf 7449731119)) (node (node (lf 1946361877) (lf 837764092583575557) (lf 1946361877) (lf 1946361877)) (node (lf 1387141674337452052) (lf 1144052857508429900) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 135804116066455) (lf 118757322850326) (lf 135804116066455) (lf 135804116066455)) (lf 2040055)) (node (node (lf 33537319477269) (lf 139651801792517) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294659) (lf 120955675107340) (lf 4765294659) (lf 4765294659)) (node (lf 123709823844512) (lf 8560118003799113007142) (lf 123709823844512) (lf 123709823844512)) (lf 3211529))) (node (node (node (lf 122887) (lf 3391821) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 927843783054671900) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 87970325725196) (lf 44535388921869) (lf 44535388921869)) (lf 909355)) (node (node (lf 9961448974183116652550) (lf 3408249) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 1144027566727348270) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573321) (lf 738671706910261268) (lf 123709085573321) (lf 123709085573321)) (lf 13577312605488510992464)) (node (node (lf 1237139) (lf 963865986829303854) (lf 1237139) (lf 1237139)) (node (lf 1405189058262794264) (lf 1144052857642647630) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123709622509769) (lf 127553684439066) (lf 123709622509769) (lf 123709622509769)) (lf 1693419987324829752)) (node (node (lf 10335993998) (lf 1080983764853276677) (lf 10335993998) (lf 10335993998)) (node (lf 125907840344261) (lf 1022420480244023328) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598382910851810972958756) (lf 7305793455477668479024) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3227927))) (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 12550791339) (lf 1008923970718318620) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 9395748876) (lf 121510062301325) (lf 121510062301325)) (lf 1859755)) (node (node (lf 3288473613) (lf 126452897726469) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 9298086856935755857978) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906933904) (lf 990893083023835156) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 811091)) (node (node (lf 12416393367) (lf 963872583899070522) (lf 12416393367) (lf 12416393367)) (node (lf 1126003273486450842) (lf 1144046261109653590) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733373595) (lf 8560181050895361425440) (lf 121510733373595) (lf 121510733373595)) (lf 2089211)) (node (node (lf 87650737709102135901454371) (lf 1117018059967332357) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127007486173379) (lf 1044959919931719728) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 103366441533496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277089)))) (node (node (node (node (lf 548875) (lf 3391797) (lf 548875) (lf 548875)) (node (lf 10846892702916925472774) (lf 1135043453861691397) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399367) (lf 120960775381080) (lf 14027399367) (lf 14027399367)) (node (lf 108807751456828358694338600) (lf 7674737355146901635140) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812062219) (lf 3424613) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 139654620708892) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 7674638246268285353998) (lf 114912858267791) (lf 114912858267791)) (lf 16980484325)) (node (node (lf 10403094675) (lf 125353386082332) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 1144027568740614220) (lf 1466515) (lf 1466515)) (node (lf 48934106587207) (lf 1044956069761974292) (lf 48934106587207) (lf 48934106587207)) (lf 16980582645)) (node (node (lf 14698111123) (lf 1026932871938015237) (lf 14698111123) (lf 14698111123)) (node (lf 21341134906) (lf 9150621013826612281444) (lf 21341134906) (lf 21341134906)) (node (lf 192420978016334) (lf 11006361636) (lf 192420978016334) (lf 192420978016334)) (lf 17114808566))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 918829986595848220) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 7969660049559096819724) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803241) (lf 15571058792) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1144034163662995500) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 82473304375316) (lf 62127843434513) (lf 62127843434513)) (lf 16175194287)) (node (node (lf 83572884127876) (lf 981879285827190828) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416508055) (lf 9150548944137946316878) (lf 12416508055) (lf 12416508055)) (node (lf 1108004270018969750) (lf 87971265249306) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16577781975)) (node (node (lf 10478020867438799962124) (lf 981902372551442437) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161584323) (lf 15234875406) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 11140579366) (lf 843875) (lf 843875)) (lf 3326217))) (node (node (node (lf 1171591) (lf 3178833) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123428) (lf 1116994970222805020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12248998395249496195084) (lf 91268860657676) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 614443)) (node (node (lf 13892722831) (lf 3506553) (lf 13892722831) (lf 13892722831)) (node (lf 792729753094504590) (lf 9298122879135705120814) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 132505178595473) (lf 990882087907393556) (lf 132505178595473) (lf 132505178595473)) (lf 132507191877809)) (node (node (lf 1253401) (lf 1035923580733145134) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9298140915524447191126) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 96767761055776) (lf 136903762043033) (lf 136903762043033)) (lf 136904835801273)) (node (node (lf 1297089471455658008) (lf 139652607549530) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1026932878448541828) (lf 1044959918857977888) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474179749) (lf 8560181059691454447664) (lf 128108474179749) (lf 128108474179749)) (lf 3162395))) (node (node (node (lf 1646727) (lf 3277145) (lf 1646727) (lf 1646727)) (node (lf 6862972516324592599178) (lf 139652607197212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 108861046964236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9224444023323630321834)) (node (node (lf 5436219409) (lf 94560953008133) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 9150548933142830039098) (lf 11879702673) (lf 11879702673)) (node (lf 745555) (lf 7674692292762348781588) (lf 745555) (lf 745555)) (lf 2023669)) (node (node (lf 14563877013) (lf 1008908580038639674) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 8412724223781565628506) (lf 1548349) (lf 1548349)) (node (lf 9224362949183415074970) (lf 14765260832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 208915598884972)) (node (node (lf 11476983971) (lf 1135032459483644004) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 1022420481854636088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 118759604551736) (lf 128108608413863) (lf 128108608413863)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 1138821) (lf 1138821)) (node (lf 11745435815) (lf 139654620708871) (lf 11745435815) (lf 11745435815)) (node (lf 14564270277) (lf 1859804) (lf 14564270277) (lf 14564270277)) (node (lf 128108608659625) (lf 14765555780) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11476770955) (lf 3359079) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 7600896322462261133356) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656582) (lf 103363622961166) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16980484269)) (node (node (lf 12013723795) (lf 136348368306204) (lf 12013723795) (lf 12013723795)) (node (lf 3825623077) (lf 8265123241897275113548) (lf 3825623077) (lf 3825623077)) (node (lf 48934106488855) (lf 96767089967126) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 981886983751221386) (lf 1117004865827602437) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416589985) (lf 1144052859119042660) (lf 12416589985) (lf 12416589985)) (node (lf 6510223393) (lf 114360215797796) (lf 6510223393) (lf 6510223393)) (lf 3195139))) (node (node (node (lf 106501) (lf 3195205) (lf 106501) (lf 106501)) (node (lf 7046832169) (lf 1008901980485435420) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 5903651734897633214476) (lf 13893198019) (lf 13893198019)) (lf 9150634525732254580904)) (node (node (lf 95117487743115) (lf 3359091) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 1144039661221216300) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192777) (lf 84672327663636) (lf 62128917192777) (lf 62128917192777)) (lf 17114718415)) (node (node (lf 1252013892092182534) (lf 1116987273641295877) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 101167016493206) (lf 1144034165944696910) (lf 101167016493206) (lf 101167016493206)) (node (lf 5973401673) (lf 101165404979226) (lf 5973401673) (lf 5973401673)) (lf 66528440295513)) (node (node (lf 10805797007) (lf 1135024762163740677) (lf 10805797007) (lf 10805797007)) (node (lf 8338874188302428700867) (lf 1022420479438716948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 7674674293757002055728) (lf 1892579) (lf 1892579)) (lf 3260685))) (node (node (node (lf 139271) (lf 3342673) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 1008918473160097820) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531337228) (lf 990888684440387596) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2056429)) (node (node (lf 13892968591) (lf 3391869) (lf 13892968591) (lf 13892968591)) (node (lf 1071952929991475342) (lf 1144040760867078190) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085556881) (lf 6789194534027151147028) (lf 123709085556881) (lf 123709085556881)) (lf 1085498367919587504)) (node (node (lf 5972893719) (lf 139649654046725) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 8855464093750886432854) (lf 1531963) (lf 1531963)) (node (lf 1008925627905540248) (lf 7969840204539308245024) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 9187586568371679461560)) (node (node (lf 1319065) (lf 1135030259721961477) (lf 1319065) (lf 1319065)) (node (lf 56630687948871) (lf 1022420480512458788) (lf 56630687948871) (lf 56630687948871)) (node (lf 8707908163813707907236) (lf 118759067680816) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326235))) (node (node (node (lf 1646725) (lf 3391835) (lf 1646725) (lf 1646725)) (node (lf 33538393350181) (lf 1135030259721961500) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854107422429315212) (lf 127552744914956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584194637)) (node (node (lf 14026940559) (lf 102258473926661) (lf 14026940559) (lf 14026940559)) (node (lf 11879686289) (lf 1144034164602519610) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 103364025614356) (lf 14430134419) (lf 14430134419)) (lf 2007219)) (node (node (lf 7969822190145161576596) (lf 1026922978682372154) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064438813) (lf 1144040763819868250) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766861) (lf 6936768495413189017636) (lf 139103053766861) (lf 139103053766861)) (lf 208915598770236)) (node (node (lf 3020234789) (lf 1080990361923141637) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 972880880249536572) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 107764756545596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375405)))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 15503515811) (lf 783720896249823260) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 6493893502061884063756) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915977) (lf 1044956073117417542) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624270987) (lf 3260777) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 8855274919476792344620) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074416623758) (lf 7674728318260832927758) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 7584211023)) (node (node (lf 7748434236364146507923) (lf 17046741020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094107669) (lf 1144039663368699980) (lf 4094107669) (lf 4094107669)) (node (lf 119311441748119) (lf 990900779739562006) (lf 119311441748119) (lf 119311441748119)) (lf 1684412239321022550)) (node (node (lf 15944730714125) (lf 139651668025420) (lf 15944730714125) (lf 15944730714125)) (node (lf 12617908384) (lf 1144050660901060720) (lf 12617908384) (lf 12617908384)) (node (lf 123709890961569) (lf 6789194543922755797030) (lf 123709890961569) (lf 123709890961569)) (lf 3449251))) (node (node (node (lf 1155205) (lf 3260743) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 1116988373152940060) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 6493974566855176880140) (lf 14698504331) (lf 14698504331)) (lf 893003)) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 1144050656337657900) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858317001) (lf 990879888884105236) (lf 114912858317001) (lf 114912858317001)) (lf 1974385)) (node (node (lf 118207768879251) (lf 139649520541740) (lf 118207768879251) (lf 118207768879251)) (node (lf 135252279607446) (lf 1144040763014561870) (lf 135252279607446) (lf 135252279607446)) (node (lf 66526426882073) (lf 10335272986) (lf 66526426882073) (lf 66526426882073)) (lf 1693419988264484952)) (node (node (lf 87971266216078) (lf 139652339130454) (lf 87971266216078) (lf 87971266216078)) (node (lf 6778593349) (lf 9932922900) (lf 6778593349) (lf 6778593349)) (node (lf 59930430971941) (lf 103365904662576) (lf 59930430971941) (lf 59930430971941)) (lf 3260687))) (node (node (node (lf 335889) (lf 3473749) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 1008919572671741980) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 7969840193544191967244) (lf 121509793849485) (lf 121509793849485)) (lf 2056431)) (node (node (lf 2214731791) (lf 3506557) (lf 2214731791) (lf 2214731791)) (node (lf 62125695688721) (lf 8265060181606887161914) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855446076609906966728) (lf 96766955749396) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1085497268139327664)) (node (node (lf 3825475609) (lf 918836583665713157) (lf 3825475609) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 9150621006130030886998) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454455960) (lf 10737926176) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1024123)) (node (node (lf 1843361) (lf 139653010219104) (lf 1843361) (lf 1843361)) (node (lf 98531217821735768226848774) (lf 16845668388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65428391796839) (lf 846777889176649784) (lf 65428391796839) (lf 65428391796839)) (lf 3522845))) (node (node (node (lf 1384601) (lf 3539291) (lf 1384601) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 1117018059967332380) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465223) (lf 82472901722126) (lf 5436465223) (lf 5436465223)) (lf 7315693613)) (node (node (lf 11879587985) (lf 119852807454725) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 1144037463137452090) (lf 16174686353) (lf 16174686353)) (node (lf 5973254165) (lf 8560172037099036901396) (lf 5973254165) (lf 5973254165)) (lf 2023603)) (node (node (lf 50031738724379) (lf 1116994971095728186) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107757) (lf 8486529217773582450784) (lf 8389107757) (lf 8389107757)) (node (lf 138553499295962) (lf 96768029491236) (lf 138553499295962) (lf 138553499295962)) (lf 139104127525053)) (node (node (lf 95119098552483) (lf 139653412855910) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047028807) (lf 12617277500) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 114361826410556) (lf 66527500755045) (lf 66527500755045)) (lf 3506477))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 139654083944560) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047094345) (lf 16845946950) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227497) (lf 127555966140476) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 1117024657037197340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300615) (lf 90169483231246) (lf 114912858300615) (lf 114912858300615)) (lf 16980517101)) (node (node (lf 1812111379) (lf 123154362794012) (lf 1812111379) (lf 1812111379)) (node (lf 417811) (lf 1144050657277182010) (lf 417811) (lf 417811)) (node (lf 186922882859028) (lf 114359142055956) (lf 186922882859028) (lf 186922882859028)) (lf 1859763)) (node (node (lf 10404369013426366930962) (lf 139650460065850) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021037) (lf 1144046261780742240) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510305359) (lf 846766894060372004) (lf 6510305359) (lf 6510305359)) (lf 9335178535360133824700))) (node (node (node (lf 1335435) (lf 3522875) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 1135001672419213340) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 6051198665889813790732) (lf 6107521091) (lf 6107521091)) (node (lf 136904835899593) (lf 14765654096) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 24740957888523) (lf 3506539) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488486540) (lf 8265105209906579554348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 118756785979406) (lf 53331750412361) (lf 53331750412361)) (lf 16175194343)) (node (node (lf 204821) (lf 837764097616855084) (lf 204821) (lf 204821)) (node (lf 1387141673934684180) (lf 8043744299713359953998) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1108004270019068102) (lf 14765178902) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17114783975)) (node (node (lf 33537319477261) (lf 139651802243150) (lf 33537319477261) (lf 33537319477261)) (node (lf 97322144410151951708749891) (lf 1044959917515800588) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709823778976) (lf 101166210285606) (lf 123709823778976) (lf 123709823778976)) (lf 3227913))) (node (node (node (lf 188423) (lf 3440973) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 1008908577555300380) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 6936714439023520940044) (lf 42336231399437) (lf 42336231399437)) (lf 811083)) (node (node (lf 9961593089371192508422) (lf 3424633) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 131403519221903) (lf 8486466139891008454702) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595529) (lf 7231862348601457147924) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488510992432)) (node (node (lf 14429642899) (lf 981880385204600878) (lf 14429642899) (lf 14429642899)) (node (lf 1515689) (lf 8486484176279750525014) (lf 1515689) (lf 1515689)) (node (lf 136904298930391) (lf 90170691190816) (lf 136904298930391) (lf 136904298930391)) (lf 136905775456473)) (node (node (lf 1318945) (lf 1117012562409111557) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 891800693793931296) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13134550210374361710628) (lf 990899681972748336) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3277079))) (node (node (node (lf 1187975) (lf 3178841) (lf 1187975) (lf 1187975)) (node (lf 11745452171) (lf 139652338728988) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 7305793435686459179020) (lf 130306155323533) (lf 130306155323533)) (lf 2056395)) (node (node (lf 5435957261) (lf 136348368306183) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 1144027567532654650) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609772716176) (lf 8560117993903508357140) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 811059)) (node (node (lf 14563877015) (lf 981886979388424197) (lf 14563877015) (lf 14563877015)) (node (lf 1126003273486385306) (lf 9298276023513268551766) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1126020867820241098) (lf 108862389141536) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2056411)) (node (node (lf 11208532131) (lf 1117018060839911524) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 11811971120) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 12348538936) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326241)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1135043454465704056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 14496325720) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404901) (lf 108864805060676) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5033385995) (lf 3457381) (lf 5033385995) (lf 5033385995)) (node (lf 103915460059277) (lf 139654889177116) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967695) (lf 990888684574605326) (lf 131405666967695) (lf 131405666967695)) (lf 15906676941)) (node (node (lf 12013707411) (lf 126450682527749) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 8265105227498765598796) (lf 12550824099) (lf 12550824099)) (node (lf 5973401671) (lf 14765162516) (lf 5973401671) (lf 5973401671)) (lf 16712114405)) (node (node (lf 12550627467) (lf 1026932874152804428) (lf 12550627467) (lf 12550627467)) (node (lf 12685090993) (lf 1144040764490956900) (lf 12685090993) (lf 12685090993)) (node (lf 1843297) (lf 7674728330355460833316) (lf 1843297) (lf 1843297)) (lf 17114808558))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 927837185984806940) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 990873291277369356) (lf 13758980291) (lf 13758980291)) (lf 9150666052579048063176)) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189349415) (lf 9298167914032467279916) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 5903651739295679725588) (lf 62127843418185) (lf 62127843418185)) (lf 17114718439)) (node (node (lf 10000416900) (lf 1026915279751708677) (lf 10000416900) (lf 10000416900)) (node (lf 16577405079) (lf 9298122896727891165262) (lf 16577405079) (lf 16577405079)) (node (lf 1108003719927611542) (lf 90170288537626) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023655)) (node (node (lf 10478020865789331144716) (lf 1008923970718318599) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13624729795) (lf 16845488142) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 14765309990) (lf 811075) (lf 811075)) (lf 3178765))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 1135009369000722460) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 6936768482219049484300) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 109412288176133264657432618)) (node (node (lf 11745222795) (lf 3187075) (lf 11745222795) (lf 11745222795)) (node (lf 1071953480082866342) (lf 1144031964773924910) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709085556937) (lf 8560027921910960783380) (lf 123709085556937) (lf 123709085556937)) (lf 132507057660081)) (node (node (lf 1677910037) (lf 1080959577006932014) (lf 1677910037) (lf 1677910037)) (node (lf 16711622809) (lf 1144034166481567830) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 7969822190140798730272) (lf 136904298930377) (lf 136904298930377)) (lf 1121531563521933528)) (node (node (lf 1297089471455658000) (lf 139652607565914) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1026932878649892996) (lf 10738229280) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705543946405) (lf 108863462883376) (lf 134705543946405) (lf 134705543946405)) (lf 3195163))) (node (node (node (lf 1187973) (lf 3293529) (lf 1187973) (lf 1187973)) (node (lf 1417261) (lf 1026943867054456860) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 114358605185036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941613)) (node (node (lf 9731956877) (lf 94566925828124) (lf 9731956877) (lf 9731956877)) (node (lf 16174686383) (lf 9298122885732774887482) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 7969840197942238478356) (lf 6107619411) (lf 6107619411)) (lf 2056437)) (node (node (lf 12416458905) (lf 1008908580172857402) (lf 12416458905) (lf 12416458905)) (node (lf 4094124077) (lf 8855446081551400173658) (lf 4094124077) (lf 4094124077)) (node (lf 1126020317460381850) (lf 127554087092256) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1711436586065690684)) (node (node (lf 8338730055520019054755) (lf 139653278367749) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 16845832248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 14765457464) (lf 131407143297191) (lf 131407143297191)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 139654889177093) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 2056412) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803303) (lf 127556503011396) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3408231) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 8043618180232095678508) (lf 103915728511117) (lf 103915728511117)) (node (lf 936862535504150670) (lf 120955809021966) (lf 936862535504150670) (lf 936862535504150670)) (lf 15906480301)) (node (node (lf 14161207443) (lf 138546786828293) (lf 14161207443) (lf 14161207443)) (node (lf 3825623061) (lf 1144034165810479180) (lf 3825623061) (lf 3825623061)) (node (lf 5839052823) (lf 990895282181341206) (lf 5839052823) (lf 5839052823)) (lf 8121147495)) (node (node (lf 18143888236565) (lf 1117004866700378188) (lf 18143888236565) (lf 18143888236565)) (node (lf 103366442483872) (lf 1144046262183395430) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332287299617) (lf 118758262374436) (lf 53332287299617) (lf 53332287299617)) (lf 3227907))) (node (node (node (lf 172037) (lf 3227973) (lf 172037) (lf 172037)) (node (lf 7046897705) (lf 1026916379263352860) (lf 7046897705) (lf 7046897705)) (node (lf 14698537163) (lf 6936669403027247153164) (lf 14698537163) (lf 14698537163)) (lf 9150666052579047833768)) (node (node (lf 112711552835723) (lf 3391859) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994319) (lf 1144040760732860460) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553310987325458780586000) (lf 6789122476433113088020) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114718383)) (node (node (lf 10256777027746147745798) (lf 1116987274514333740) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135252279705766) (lf 1144037464479629390) (lf 135252279705766) (lf 135252279705766)) (node (lf 8120901719) (lf 7969840201240773361690) (lf 8120901719) (lf 8120901719)) (lf 66528440295481)) (node (node (lf 10805764239) (lf 139652338728965) (lf 10805764239) (lf 10805764239)) (node (lf 1613893) (lf 1130511268542185492) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 8560118009296671146032) (lf 1859779) (lf 1859779)) (lf 3162383))) (node (node (node (lf 204807) (lf 3375445) (lf 204807) (lf 204807)) (node (lf 3959808043) (lf 1026932871938015260) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082885) (lf 8560081960708442816524) (lf 114912724082885) (lf 114912724082885)) (lf 1941707)) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1450033) (lf 1144046258425298990) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 6936768486617095995412) (lf 132505178579089) (lf 132505178579089)) (lf 8892402629997261095088)) (node (node (lf 2214797333) (lf 139649654759470) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 9150611998930776129622) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570648) (lf 990895282852429856) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1121531562716496056)) (node (node (lf 15100813465) (lf 139653009899525) (lf 15100813465) (lf 15100813465)) (node (lf 98530627489893313900199942) (lf 1022424878559035428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003056068993060733092) (lf 1044956071641022512) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375389))) (node (node (node (lf 1253521) (lf 3440987) (lf 1253521) (lf 1253521)) (node (lf 26941055082509) (lf 139653009899548) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 990873291411587086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584194605)) (node (node (lf 10805715085) (lf 102263641554972) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 8412724206189379584058) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 120956211675156) (lf 14698569923) (lf 14698569923)) (lf 2056439)) (node (node (lf 1269787) (lf 1080966172666970117) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 1144046261378089050) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218701) (lf 7674638258362913259556) (lf 139103322218701) (lf 139103322218701)) (lf 139104664527069)) (node (node (lf 6778331173) (lf 1117019159478976517) (lf 6778331173) (lf 6778331173)) (node (lf 4899528773) (lf 1022435875286089788) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 7969885255928744820796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391789)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 837764092583575580) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 990869992742436876) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 14765572166) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3359083) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 9297996777246626889772) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071970524325265550) (lf 107761669537806) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7584210991)) (node (node (lf 1220629) (lf 17045880839) (lf 1220629) (lf 1220629)) (node (lf 3825508373) (lf 1144040762880344140) (lf 3825508373) (lf 3825508373)) (node (lf 119311441649815) (lf 108861718052886) (lf 119311441649815) (lf 119311441649815)) (lf 17114800375)) (node (node (lf 33537051025429) (lf 139651667558407) (lf 33537051025429) (lf 33537051025429)) (node (lf 12349472928) (lf 1144052859924349040) (lf 12349472928) (lf 12349472928)) (node (lf 123709890896033) (lf 990888686185218086) (lf 123709890896033) (lf 123709890896033)) (lf 3514795))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 1135002771930857500) (lf 15637749927) (lf 15637749927)) (node (lf 8043708269824413548682) (lf 6936696424625011425292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 892971)) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510375) (lf 1144052855360946220) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085573325) (lf 87970862596116) (lf 123709085573325) (lf 123709085573325)) (lf 62129856913489)) (node (node (lf 1253527) (lf 139649519812615) (lf 1253527) (lf 1253527)) (node (lf 135251876954262) (lf 1144046260572782670) (lf 135251876954262) (lf 135251876954262)) (node (lf 8120967257) (lf 114359544709146) (lf 8120967257) (lf 8120967257)) (lf 1693419988264484920)) (node (node (lf 10738679958) (lf 1008926169741606917) (lf 10738679958) (lf 10738679958)) (node (lf 6778626117) (lf 16845537300) (lf 6778626117) (lf 6778626117)) (node (lf 57731139018789) (lf 891809487940730928) (lf 57731139018789) (lf 57731139018789)) (lf 3326223))) (node (node (node (lf 598033) (lf 3490133) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 1080977167783411740) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 990895281510252556) (lf 121510062301381) (lf 121510062301381)) (lf 1958091)) (node (node (lf 3288473615) (lf 3539325) (lf 3288473615) (lf 3288473615)) (node (lf 62125695672361) (lf 8412634134196832010298) (lf 62125695672361) (lf 62125695672361)) (node (lf 8265082710607389065360) (lf 828743699457835028) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 974947)) (node (node (lf 5972959257) (lf 918836587625283642) (lf 5972959257) (lf 5972959257)) (node (lf 103916399648923) (lf 9298194958719975735382) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 7305793446681575456800) (lf 1794139) (lf 1794139)) (lf 1007707)) (node (node (lf 15100813465) (lf 1035953265466703877) (lf 15100813465) (lf 15100813465)) (node (lf 118211393167559) (lf 1022420480646676518) (lf 118211393167559) (lf 118211393167559)) (node (lf 65427989127207) (lf 7674692312553558081592) (lf 65427989127207) (lf 65427989127207)) (lf 3178785))) (node (node (node (lf 1646745) (lf 3162463) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 1135032458745249820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 6493974567954688507918) (lf 44535523106831) (lf 44535523106831)) (lf 8389501005)) (node (node (lf 14027071633) (lf 119855693643804) (lf 14027071633) (lf 14027071633)) (node (lf 8855234388183685070992) (lf 8855464078357723643962) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 186922882973764) (lf 107762072190996) (lf 186922882973764) (lf 186922882973764)) (lf 2056419)) (node (node (lf 50031738707987) (lf 1116994971229945914) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389107741) (lf 8855464099248444571744) (lf 8389107741) (lf 8389107741)) (node (lf 1135030266232520908) (lf 828752495550857252) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 1139548161054703836)) (node (node (lf 125905692598437) (lf 139653412601863) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416069) (lf 15235252284) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 990910677894496316) (lf 66528037642343) (lf 66528037642343)) (lf 3522861))))) (node (node (node (node (node (lf 90119) (lf 3326257) (lf 90119) (lf 90119)) (node (lf 1026915284316102788) (lf 139654083772423) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7047159881) (lf 15235416144) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 1802302) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812045835) (lf 3375461) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292645) (lf 1135039055815114780) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300559) (lf 990883187016384526) (lf 114912858300559) (lf 114912858300559)) (lf 16175177933)) (node (node (lf 1812127763) (lf 125351036682245) (lf 1812127763) (lf 1812127763)) (node (lf 1532083) (lf 1144052856300470330) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 990910675210141716) (lf 1761367) (lf 1761367)) (lf 1728691)) (node (node (lf 10404369013426366930954) (lf 139650460082234) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091053) (lf 1144050659827318880) (lf 16980091053) (lf 16980091053)) (node (lf 6510272591) (lf 7674692301558441803812) (lf 6510272591) (lf 6510272591)) (lf 140204511772910))) (node (node (node (lf 1597579) (lf 3277119) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 139649519812636) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 6936642381429482881036) (lf 6107521035) (lf 6107521035)) (node (lf 136904835899561) (lf 127557308317776) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42334217707533) (lf 3539307) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 9298122878036193493036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 14765113358) (lf 62127843434569) (lf 62127843434569)) (lf 17114734831)) (node (node (lf 237589) (lf 918828887084204037) (lf 237589) (lf 237589)) (node (lf 1387141674337337364) (lf 8486466157483194499150) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 972895731106496662) (lf 127553416003606) (lf 972895731106496662) (lf 972895731106496662)) (lf 17114783959)) (node (node (lf 33537050976269) (lf 139651801792519) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277955) (lf 16845471756) (lf 13356277955) (lf 13356277955)) (node (lf 123709555343520) (lf 103365233573926) (lf 123709555343520) (lf 123709555343520)) (lf 3260681))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 1026922976333217820) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 990882087370522636) (lf 44535388872717) (lf 44535388872717)) (lf 811051)) (node (node (lf 9961593105863934074886) (lf 3449251) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 96218744414351) (lf 8855401021365870575662) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353743) (lf 7674584206371291693076) (lf 132506252353743) (lf 132506252353743)) (lf 111225344864161882050265136)) (node (node (lf 14429642899) (lf 1026916381478387758) (lf 14429642899) (lf 14429642899)) (node (lf 1515673) (lf 8855419057754612645974) (lf 1515673) (lf 1515673)) (node (lf 123709622509721) (lf 7674638256163890004000) (lf 123709622509721) (lf 123709622509721)) (lf 136905641238745)) (node (node (lf 1297054836503805968) (lf 1117012563281772634) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8412634141899923931268) (lf 972865487086747680) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134568224772871192612) (lf 8560172052492199690288) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3293463))) (node (node (node (lf 1253511) (lf 3211609) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 1008926169741606940) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 990899679556829196) (lf 121509793800333) (lf 121509793800333)) (lf 2056363)) (node (node (lf 3288604689) (lf 17046757381) (lf 3288604689) (lf 3288604689)) (node (lf 11879702697) (lf 8265105217603160948794) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 101165002326036) (lf 1728595) (lf 1728595)) (lf 679987)) (node (node (lf 10805780629) (lf 981886982408585274) (lf 10805780629) (lf 10805780629)) (node (lf 9224218816401005428890) (lf 1144050659156230230) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020867820241050) (lf 114359947362336) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2056379)) (node (node (lf 11476967587) (lf 1135032458745249797) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 11812167728) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 108863999754296) (lf 131407277777095) (lf 131407277777095)) (lf 3359011)))) (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 10847144907794660253702) (lf 139654620708869) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012103) (lf 14496522328) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 990906280384790596) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9597722763) (lf 3506533) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 1144009974406823980) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813078204559) (lf 96766553096206) (lf 113813078204559) (lf 113813078204559)) (lf 15906676909)) (node (node (lf 14161191059) (lf 131948911755269) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 8855401037858544992332) (lf 12550824083) (lf 12550824083)) (node (lf 7986683991) (lf 127553281785876) (lf 7986683991) (lf 7986683991)) (lf 16980549861)) (node (node (lf 14698111115) (lf 1035940071326973957) (lf 14698111115) (lf 14698111115)) (node (lf 12685090977) (lf 1144046262049177700) (lf 12685090977) (lf 12685090977)) (node (lf 6510288977) (lf 990899681167441956) (lf 6510288977) (lf 6510288977)) (lf 140204511772910))) (node (node (node (lf 7158066364012550996100) (lf 3359043) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 963865983540641820) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 81373255860236) (lf 14698520779) (lf 14698520779)) (lf 9150666052579048063144)) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994347) (lf 1144037462197927980) (lf 34637904994347) (lf 34637904994347)) (node (lf 62128917192781) (lf 6936669407425293664276) (lf 62128917192781) (lf 62128917192781)) (lf 16040911055)) (node (node (lf 10201768068) (lf 1026915281966759980) (lf 10201768068) (lf 10201768068)) (node (lf 12013854871) (lf 1144031966921408590) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 96767358402586) (lf 1777753) (lf 1777753)) (lf 2023639)) (node (node (lf 10478020867438799912972) (lf 1026938371710943318) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14161600707) (lf 1022407285298987028) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 127554489745446) (lf 811043) (lf 811043)) (lf 3195149))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 3154485291) (lf 139650459451420) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386380) (lf 7231916387398939181068) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1958125)) (node (node (lf 13892706443) (lf 3219847) (lf 13892706443) (lf 13892706443)) (node (lf 1071953480082866318) (lf 1144034163797213230) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 132505178579145) (lf 90169885884436) (lf 132505178579145) (lf 132505178579145)) (lf 132506789224625)) (node (node (lf 2214797335) (lf 1116988374025961518) (lf 2214797335) (lf 2214797335)) (node (lf 16711622825) (lf 8855446079352376918102) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930329) (lf 8560118000500578123808) (lf 136904298930329) (lf 136904298930329)) (lf 1121531563521933496)) (node (node (lf 1297089471455625232) (lf 1035951066443415557) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 15235022880) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 990906279042613296) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244315))) (node (node (node (lf 1253509) (lf 3342681) (lf 1253509) (lf 1253509)) (node (lf 26941055131661) (lf 1035951066443415580) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 118756651761676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194661)) (node (node (lf 10805715087) (lf 95666437472284) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849681) (lf 1144031965579231290) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698602707) (lf 990895282047123476) (lf 14698602707) (lf 14698602707)) (lf 2007267)) (node (node (lf 14563942553) (lf 1026922976333217797) (lf 14563942553) (lf 14563942553)) (node (lf 4094124061) (lf 1144037465284935770) (lf 4094124061) (lf 4094124061)) (node (lf 123709890977997) (lf 91270471270436) (lf 123709890977997) (lf 123709890977997)) (lf 208915598884924)) (node (node (lf 1351717) (lf 139653278638180) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 1022425979681292348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 127555697705016) (lf 135805189808295) (lf 135805189808295)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 139654889250940) (lf 11745419427) (lf 11745419427)) (node (lf 14564335817) (lf 15571116136) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404873) (lf 7969930297422576746566) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3424615) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 8264979109117012951084) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781587041621250719886) (lf 9529966606) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1957999)) (node (node (lf 12013756563) (lf 138547391594524) (lf 12013756563) (lf 12013756563)) (node (lf 4094058517) (lf 1144037464345411660) (lf 4094058517) (lf 4094058517)) (node (lf 103367511405016791359471638) (lf 103364159832086) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121147479)) (node (node (lf 18143888236557) (lf 1135019264605519877) (lf 18143888236557) (lf 18143888236557)) (node (lf 12617973936) (lf 1144050660229972070) (lf 12617973936) (lf 12617973936)) (node (lf 1585320401054597152) (lf 14765293604) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260675))) (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 11342766245) (lf 1035923578652311580) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 990876589812301836) (lf 13893197963) (lf 13893197963)) (lf 9150666052578913616040)) (node (node (lf 774698310208405636) (lf 3424627) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770743847) (lf 9298239971626505338924) (lf 34637770743847) (lf 34637770743847)) (node (lf 101553901350691461298454544) (lf 6936696429023057936404) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16040714415)) (node (node (lf 1252047977019793414) (lf 1135001673023848492) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 135252279705750) (lf 1144039663502917710) (lf 135252279705750) (lf 135252279705750)) (node (lf 5973401625) (lf 990895282449776666) (lf 5973401625) (lf 5973401625)) (lf 66528440164409)) (node (node (lf 10403111055) (lf 139652339114070) (lf 10403111055) (lf 10403111055)) (node (lf 6778560579) (lf 120956211978260) (lf 6778560579) (lf 6778560579)) (node (lf 1859747) (lf 101166881374256) (lf 1859747) (lf 1859747)) (lf 3211535))) (node (node (node (lf 335879) (lf 3391829) (lf 335879) (lf 335879)) (node (lf 3959775267) (lf 1080976068271767580) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301387) (lf 96766418878476) (lf 121510062301387) (lf 121510062301387)) (lf 1941675)) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 62125695688749) (lf 1144050656471875630) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353737) (lf 7674638249566820237332) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919390896)) (node (node (lf 3825410069) (lf 139649654046727) (lf 3825410069) (lf 3825410069)) (node (lf 34638576115739) (lf 1144039664039788630) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117012018962432152) (lf 103364830920736) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1121530463204868280)) (node (node (lf 1319057) (lf 139653010202720) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 1130511269615927332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 14765391920) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440925))) (node (node (node (lf 1384593) (lf 3473755) (lf 1384593) (lf 1384593)) (node (lf 33538393350157) (lf 1035953265466703900) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 81373390077966) (lf 1695823) (lf 1695823)) (lf 8389501029)) (node (node (lf 11879456909) (lf 112155286536197) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 8855446063959214129210) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 9932619796) (lf 14698569875) (lf 14698569875)) (lf 2023651)) (node (node (lf 32437539397651) (lf 1080966174210916410) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570860061) (lf 1144050659424665690) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520908) (lf 990888686051000356) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 139104664527037)) (node (node (lf 6778363941) (lf 1135033558256893957) (lf 6778363941) (lf 6778363941)) (node (lf 5436416071) (lf 120958896332860) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 108864268189756) (lf 1908841) (lf 1908841)) (lf 3440941)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 1008900880973791260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 78074720927756) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803301) (lf 127556637229126) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3391851) (lf 13624369291) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 1144016571476688940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 990900779202691086) (lf 1712209) (lf 1712209)) (lf 7449927759)) (node (node (lf 172051) (lf 17046757404) (lf 172051) (lf 172051)) (node (lf 4093943829) (lf 1144046260438564940) (lf 4093943829) (lf 4093943829)) (node (lf 135804250415255) (lf 990906277297782806) (lf 135804250415255) (lf 135804250415255)) (lf 16712130791)) (node (node (lf 33537051025421) (lf 1035941170838618117) (lf 33537051025421) (lf 33537051025421)) (node (lf 103366442483872) (lf 1144052860461219960) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709622460577) (lf 8560081975002093977638) (lf 123709622460577) (lf 123709622460577)) (lf 3383707))) (node (node (node (lf 1351813) (lf 3342667) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 139649654046748) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 7674566187574735667212) (lf 1679437) (lf 1679437)) (lf 909411)) (node (node (lf 918828891648401540) (lf 3309943) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524510351) (lf 1144016571610906670) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178595533) (lf 6493992585651732906004) (lf 132505178595533) (lf 132505178595533)) (lf 62129856716849)) (node (node (lf 14429659287) (lf 918829990421299246) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 9298276019115222040654) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 118757591285786) (lf 6510288921) (lf 6510288921)) (lf 1693419988264353848)) (node (node (lf 10738679950) (lf 1026940568519524357) (lf 10738679950) (lf 10738679950)) (node (lf 97926681079912863791333380) (lf 1022425977131155478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134568226422340206660) (lf 120958090723376) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3162391))) (node (node (node (lf 598057) (lf 3539285) (lf 598057) (lf 598057)) (node (lf 11611234443) (lf 1135020364117164060) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 103363488743436) (lf 114912724033677) (lf 114912724033677)) (lf 1958059)) (node (node (lf 5435957263) (lf 3383707) (lf 5435957263) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 1144026468021010490) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855378520966094717072) (lf 7674674278363839266836) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 974931)) (node (node (lf 5973155865) (lf 927843783054671877) (lf 5973155865) (lf 5973155865)) (node (lf 103916399583387) (lf 1144040763551432790) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388194831515674) (lf 8560172043696106668064) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1007675)) (node (node (lf 2617548835) (lf 1035953267547095140) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 846773493613166640) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273252903) (lf 7969840217733447778360) (lf 57731273252903) (lf 57731273252903)) (lf 3211553))) (node (node (node (lf 1646761) (lf 3318163) (lf 1646761) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 139653278367772) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449747535) (lf 7674566188674247294990) (lf 7449747535) (lf 7449747535)) (lf 8389500973)) (node (node (lf 14027202705) (lf 123151744991237) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1144039662160740410) (lf 1466419) (lf 1466419)) (node (lf 186922882973716) (lf 7674737328758622568468) (lf 186922882973716) (lf 186922882973716)) (lf 2056403)) (node (node (lf 50031738707979) (lf 1135009369000722437) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570745373) (lf 1144039664710877280) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553297944780) (lf 7674674287159932289060) (lf 138553297944780) (lf 138553297944780)) (lf 1139548161054703804)) (node (node (lf 774711505958748292) (lf 139653412872294) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286981) (lf 16845865020) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 118759872987196) (lf 62129454243881) (lf 62129454243881)) (lf 3457327))))) (node (node (node (node (node (lf 155659) (lf 3375413) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 139654083960944) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 16846028880) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 15570108478) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885787659) (lf 3391845) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511147) (lf 139654083772444) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967751) (lf 91268994875406) (lf 131405666967751) (lf 131405666967751)) (lf 16175177901)) (node (node (lf 10134659219) (lf 125353251864604) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 7896134317226884448332) (lf 1466531) (lf 1466531)) (node (lf 5973401683) (lf 118757188632596) (lf 5973401683) (lf 5973401683)) (lf 9224480056518695862450)) (node (node (lf 12550627475) (lf 981896874993221637) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198956) (lf 1144052858850607200) (lf 138551150198956) (lf 138551150198956)) (node (lf 6107619407) (lf 103365099356196) (lf 6107619407) (lf 6107619407)) (lf 140204511772910))) (node (node (node (lf 1335443) (lf 3309887) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 837765192095219740) (lf 7046766631) (lf 7046766631)) (node (lf 99739700883462732043010058) (lf 7231790286609372577804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803273) (lf 14765719640) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 1144031964639707180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 127552879132686) (lf 62128917192783) (lf 62128917192783)) (lf 16175194319)) (node (node (lf 83572884127876) (lf 981879282806915077) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416606359) (lf 8855401038958056620110) (lf 12416606359) (lf 12416606359)) (node (lf 1108004270019068054) (lf 6936696432321592819738) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2089207)) (node (node (lf 10478020867438799962132) (lf 139651802259534) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13624713411) (lf 1044959917650018318) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 120957419634726) (lf 827491) (lf 827491)) (lf 3293449))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 1080966172666970140) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386436) (lf 90169349013516) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1007691)) (node (node (lf 11745239183) (lf 3473785) (lf 11745239183) (lf 11745239183)) (node (lf 131403384938639) (lf 9150548926545760272430) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573265) (lf 7969732111551181389844) (lf 123709085573265) (lf 123709085573265)) (lf 13577312605488510795824)) (node (node (lf 1761431) (lf 1035923578652311557) (lf 1761431) (lf 1761431)) (node (lf 2039993) (lf 9150566962934502342742) (lf 2039993) (lf 2039993)) (node (lf 136903762043081) (lf 990888685782564896) (lf 136903762043081) (lf 136903762043081)) (lf 136905641107641)) (node (node (lf 10625756950164750401552) (lf 1135026961187028997) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026930679425286276) (lf 120957017284640) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644005) (lf 107763951239216) (lf 134705812644005) (lf 134705812644005)) (lf 3326231))) (node (node (node (lf 1384583) (lf 3227993) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 1080983764853276700) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 107761535320076) (lf 130306960629901) (lf 130306960629901)) (lf 1663147)) (node (node (lf 5436088337) (lf 17046740999) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849705) (lf 8855401027962940342330) (lf 132503030849705) (lf 132503030849705)) (node (lf 712787) (lf 846758097967349780) (lf 712787) (lf 712787)) (lf 13651140118577370775602)) (node (node (lf 12416393365) (lf 1008908577555300357) (lf 12416393365) (lf 12416393365)) (node (lf 1126002723126591642) (lf 1144052858179518550) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126020867820175514) (lf 118757993938976) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2072701)) (node (node (lf 12013838499) (lf 1135032459349426276) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 16845766704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 114361557975096) (lf 131407277777063) (lf 131407277777063)) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 139654620815480) (lf 11342766243) (lf 11342766243)) (node (lf 14027399365) (lf 1802339) (lf 14027399365) (lf 14027399365)) (node (lf 128108608659657) (lf 114362363281476) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403029131) (lf 3539301) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 7527109346167288709164) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 101164599672846) (lf 131405532684431) (lf 131405532684431)) (lf 16980484301)) (node (node (lf 10403111059) (lf 136347495137285) (lf 10403111059) (lf 10403111059)) (node (lf 4094107699) (lf 1144031966787190860) (lf 4094107699) (lf 4094107699)) (node (lf 5973401623) (lf 87970996813846) (lf 5973401623) (lf 5973401623)) (lf 138555110105316)) (node (node (lf 14698373275) (lf 1080976068271767557) (lf 14698373275) (lf 14698373275)) (node (lf 12685025441) (lf 1144050660095754340) (lf 12685025441) (lf 12685025441)) (node (lf 6510288929) (lf 108862657576996) (lf 6510288929) (lf 6510288929)) (lf 3162371))) (node (node (node (lf 1089541) (lf 3490115) (lf 1089541) (lf 1089541)) (node (lf 3825606697) (lf 981880382318559260) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 82472767504396) (lf 13758980235) (lf 13758980235)) (lf 8855486620552901755048)) (node (node (lf 81000834017453136398098436) (lf 3482023) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637904994343) (lf 9298185928430976794668) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418129) (lf 990876590349172756) (lf 62127843418129) (lf 62127843418129)) (lf 16040911023)) (node (node (lf 1237015) (lf 1035922479140667397) (lf 1237015) (lf 1237015)) (node (lf 16577257623) (lf 9298140911126400680014) (lf 16577257623) (lf 16577257623)) (node (lf 6510288983) (lf 8560117997202043240474) (lf 6510288983) (lf 6510288983)) (lf 2039929)) (node (node (lf 10805797015) (lf 1035945568885194757) (lf 10805797015) (lf 10805797015)) (node (lf 14161633475) (lf 1022418280415428628) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 6936804530807277813808) (lf 1876195) (lf 1876195)) (lf 3244301))) (node (node (node (lf 1630343) (lf 3260753) (lf 1630343) (lf 1630343)) (node (lf 3020251171) (lf 927853678659469340) (lf 3020251171) (lf 3020251171)) (node (lf 12249124496039062568972) (lf 7674638245168773726220) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1941731)) (node (node (lf 113811198697611) (lf 3375485) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071953480082833550) (lf 1144037462332145710) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 132506252353741) (lf 91269397528596) (lf 132506252353741) (lf 132506252353741)) (lf 1085498367919587536)) (node (node (lf 3825410071) (lf 1135002772535476270) (lf 3825410071) (lf 3825410071)) (node (lf 16711622809) (lf 1144037465016500310) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570696) (lf 101165807632416) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1121531563521802424)) (node (node (lf 10625756950164750401552) (lf 1117015860944044039) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630151028807) (lf 1022418281489170468) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074085041039229092) (lf 114361021104176) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277083))) (node (node (node (lf 1384581) (lf 3359067) (lf 1384581) (lf 1384581)) (node (lf 33538124898317) (lf 1080987063388209180) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132620) (lf 14765096972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389533805)) (node (node (lf 11879456911) (lf 95666571690012) (lf 11879456911) (lf 11879456911)) (node (lf 11879686313) (lf 8265123232001670463546) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 8560136008302017871892) (lf 14430134467) (lf 14430134467)) (lf 2007251)) (node (node (lf 14564139161) (lf 1026922978548154426) (lf 14564139161) (lf 14564139161)) (node (lf 8389107771) (lf 1144039664308224090) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218715) (lf 6789194542823244169252) (lf 139103322218715) (lf 139103322218715)) (lf 1711436586065690684)) (node (node (lf 6778298403) (lf 139653278654564) (lf 6778298403) (lf 6778298403)) (node (lf 8486466157489704943750) (lf 1022431477239513148) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 12616974396) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 139654889267324) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 5903597691702104670220) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404841) (lf 114362497499206) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3457383) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 8412553061706957799468) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416656526) (lf 7305793436785970806798) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 7584211047)) (node (node (lf 14161240211) (lf 17045880837) (lf 14161240211) (lf 14161240211)) (node (lf 4094107685) (lf 8855464088253328293964) (lf 4094107685) (lf 4094107685)) (node (lf 119311441748167) (lf 107762206408726) (lf 119311441748167) (lf 119311441748167)) (lf 7986798679)) (node (node (lf 33537319477275) (lf 139651667558405) (lf 33537319477275) (lf 33537319477275)) (node (lf 12617973920) (lf 1144052859253260390) (lf 12617973920) (lf 12617973920)) (node (lf 123709890961617) (lf 127554355527716) (lf 123709890961617) (lf 123709890961617)) (lf 3416479))) (node (node (node (lf 565253) (lf 3227975) (lf 565253) (lf 565253)) (node (lf 11879653543) (lf 1080959575597105180) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 84671790792716) (lf 14698504387) (lf 14698504387)) (lf 893027)) (node (node (lf 918813498284261508) (lf 3473779) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770711055) (lf 1144046258291081260) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901350691461164236816) (lf 7969714097152671875092) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 9372026984762097385646)) (node (node (lf 1252047976952643590) (lf 139649519812613) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1107986675349635222) (lf 9298194954321929224270) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769431) (lf 103364428267546) (lf 66526963769431) (lf 66526963769431)) (lf 66527500640313)) (node (node (lf 87971266216078) (lf 139652338728967) (lf 87971266216078) (lf 87971266216078)) (node (lf 5167980613) (lf 1044959918052671508) (lf 5167980613) (lf 5167980613)) (node (lf 1876069) (lf 7231970450385677025328) (lf 1876069) (lf 1876069)) (lf 3244303))) (node (node (node (lf 204817) (lf 3424597) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 139651667558428) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 8560117989505461846028) (lf 114912724082829) (lf 114912724082829)) (lf 1958115)) (node (node (lf 1140973581) (lf 3473789) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688745) (lf 1144052855495163950) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353681) (lf 990888684977258516) (lf 132506252353681) (lf 132506252353681)) (lf 1085498367650955440)) (node (node (lf 5972893717) (lf 139649654775854) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 8855473100950141190230) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843141784) (lf 120957016981536) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2056315)) (node (node (lf 15100813457) (lf 139653009899527) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 1044959919126413348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 127555160834096) (lf 1892455) (lf 1892455)) (lf 3490077))) (node (node (node (lf 1646737) (lf 3490139) (lf 1646737) (lf 1646737)) (node (lf 33538124849165) (lf 1080989262411497500) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139655) (lf 990874390923231246) (lf 44535523139655) (lf 44535523139655)) (lf 7315693645)) (node (node (lf 14026940557) (lf 112159112134684) (lf 14026940557) (lf 14026940557)) (node (lf 16174686377) (lf 9298167921729048674362) (lf 16174686377) (lf 16174686377)) (node (lf 981902380672499858) (lf 990899680093700116) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023635)) (node (node (lf 32437539397643) (lf 1116994970222804997) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094009373) (lf 1144052858447954010) (lf 4094009373) (lf 4094009373)) (node (lf 123160135155916) (lf 8560081973902582349860) (lf 123160135155916) (lf 123160135155916)) (lf 139104664395965)) (node (node (lf 88255274378863047984037892) (lf 139653412601861) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 1044959920737026108) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 7969930291925018607676) (lf 62129454243941) (lf 62129454243941)) (lf 3457325)))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 1080958476085461020) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 5682263784414951669772) (lf 6107537483) (lf 6107537483)) (node (lf 132506789388489) (lf 990910679236673616) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7453250302387237781643) (lf 3441003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 1144026467081486380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412365) (lf 108861181181966) (lf 53331750412365) (lf 53331750412365)) (lf 7449927727)) (node (node (lf 1946361877) (lf 783720902088310828) (lf 1946361877) (lf 1946361877)) (node (lf 1387141674337452068) (lf 1144050658485141580) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 118211661586583) (lf 114359276273686) (lf 118211661586583) (lf 118211661586583)) (lf 16712130775)) (node (node (lf 18143888187405) (lf 1135020364117164037) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 972854491970469900) (lf 1597507) (lf 1597507)) (node (lf 1013430876934635680) (lf 96768163708966) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3178761))) (node (node (node (lf 1613957) (lf 3375437) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 918836583665713180) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921925) (lf 990879888347234316) (lf 44535388921925) (lf 44535388921925)) (lf 909387)) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 1144026467215704110) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858316945) (lf 6936714443421567451156) (lf 114912858316945) (lf 114912858316945)) (lf 62129454063665)) (node (node (lf 14429659287) (lf 963865986695086126) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 1144050658619359310) (lf 8120639529) (lf 8120639529)) (node (lf 103972048137830297584074776) (lf 14765211674) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 13872496543862660726840)) (node (node (lf 10738647182) (lf 1035947767908483077) (lf 10738647182) (lf 10738647182)) (node (lf 125907840311491) (lf 1022435872735952918) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134568226422340206628) (lf 11811668016) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3211543))) (node (node (node (lf 79791760605869320014184452) (lf 3359063) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 139651801792540) (lf 11745452195) (lf 11745452195)) (node (lf 130306960662733) (lf 120955674804236) (lf 130306960662733) (lf 130306960662733)) (lf 1859787)) (node (node (lf 2214731789) (lf 117656670355463) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 7896134307331279798330) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609906966672) (lf 7969822183543728963604) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 974899)) (node (node (lf 10805780631) (lf 927843786880041018) (lf 10805780631) (lf 10805780631)) (node (lf 1126003273486450858) (lf 9298239994716249522262) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 121510733439131) (lf 107762877497376) (lf 121510733439131) (lf 121510733439131)) (lf 2072827)) (node (node (lf 2886000675) (lf 1080989263820882020) (lf 2886000675) (lf 2886000675)) (node (lf 118211393151171) (lf 96763667529776) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 990895284463042616) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244321))) (node (node (node (lf 7379454317793767374980) (lf 3342687) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 1117019159478976540) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465167) (lf 990879888481452046) (lf 5436465167) (lf 5436465167)) (lf 7315497005)) (node (node (lf 7674638256168252850316) (lf 123154228576284) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 483379) (lf 1144040761672384570) (lf 483379) (lf 483379)) (node (lf 1531272257321074708) (lf 108861583835156) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 2056371)) (node (node (lf 10404224881745549475850) (lf 1135009369605242938) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107373) (lf 1144040764222521440) (lf 12685107373) (lf 12685107373)) (node (lf 138553499295948) (lf 8560118002699601379364) (lf 138553499295948) (lf 138553499295948)) (lf 1139548161054572732)) (node (node (lf 8412490009117514285188) (lf 1135039055815114757) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 127558583386174) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 1044956072446328892) (lf 66528037642341) (lf 66528037642341)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p31652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e403f49098096013419b46fb8dd61bcc1a3874c803b27a437d86f30cb21bac7b289090c3a1b4436785cd0e9a173c12180fd007e01fc00e824305e607f2484c90913d31bcc32c86eb0c4e1b3c20a874a921324247b289ef152e27a43b28bfd05f23d8254bc90913de199432c87650daa2fac5fe8f6101ee0a8c1b78a969ec33d84749836f12dd3d861b7897097d71d845c84aaf81f601fa484cf6513de1bcc375874d0c52189c48449e993ce27a47aa490997d62ff47b0836b06da0dbc18c8aaf12122eea7b0c6590eca25c44b78f6100fe1b5407d839c921300ec32c82f30daa0e7407d890900fd3d964f786f30dd62ff41a7874f17d605a418c8bba952f0de454b4f5b8f5a23343df49ef8de61bac1a3874f0ec627bc2a68579182527be3b08f5b0dd61bcc1a3874d0c52189c7ae876313de27b43a786591eca3d5436a84d30aea304a7b2c76113de27b432c854d1eba3d5426b86d49ec7214c27e4f6192e225bc7aa4f5f8f4622ec4264f5d93da27bc03f4f5b8de61964375861d0da20e2c3a64f5981e201fa7abc16f00fd3d5617c82f700fd3d4e17186a905993d1e7a385690cd213d4279825d04b200b274dc7611d35208e411882b10f13d463b087230d561e1a798c6550ca21934798878690c323144304f4f82de090c7a6c0fd00fd3a663ae81791d313d2e4158822912f22bc44b4f498d860b4c165478b8ca219343c54ed78b523b5a7a3c65f0e0215a27a2c2611ded3d0e1e885de9e83098471c4f3f8d061df273ac67f014e39d279ec4bd09293cee21484689ccf104c03f477f8eca1dfc3c086f11ccd1f2646587c89e731f843d2c7a500bd3cde3ef88139176204a40bc87d102d3cd62f486309e6704ec03f4f318df20d7a797c6a90da92286450864a8f0b1a943c24f2d8d0e10cc7894f2b8ade1dfc37785629e071c943c248d18eca1c14185830d1e0615aa3cbc79711a13ca625086c69e4f0c147714f2581a2125a437c8dd10dd3c8e1f28ddc91031a943c5479b8f362202721c7651c853c86133818b1ded38e61c08e488aa71d9471c454f8a9e01ec2a943678eca0d9a78fc14703753c76396852a9e371974316c7650c593c663b287250f113c5e3b2878c9dc31d947704f158e5a051c19d4529828e149629486f70a493c4e35386689e2310d4218802c8bc716a42f14f0f8b621ab41f287290be53ade2148eb69e1b19ec3b84f0b847608d42e7489b8b6216d410e41db83b60d141cb479d8f3a226c3254f098ede3c1e32588cf11ba226a782c84711061fe243bc79b10ed21c646988709e0710dc0164f0184b6392277fc42f085600b277ec09d075e045c0164efb86fe392277cc5b30b6a00b277bc765060a0d9a77ac8d7108b22bc4224ef38ae61a3c3c04ef18ce6128420e80a708993bbe3618eed91a2234c4544eb78d263ada775c68b0cd13ba62d7870d0d12173a6accd5919ea067c6304ee781a209841664ee583b20e6a771c72d028e0cd2770c18f1c693b7e19a8edd8e0a14aa76dc30507023b4a44ac8c511290ae612682d50571227644e864a9db30e1474a4ed787a2178a76ac64b10ea22bc4504ed38cba19641af4ed185e60a7a767c66f0ed31d643b44ecd89da1cb40a3852a9d9716640df4ec990de237446747fd915e1ff2763c721068e1d42762c34100be20543d2c8a70f493b0e184870702260cd2760c04d0bce0b0410e4ebf807a08d40f18200816b00e414980b49d7b23343ee418589da15920c1c185000e060a716c0df03890436086810b0e0d37763958e2c861f0c3c18983151bb90c3e675830f19bd3aee2d885eb0cd13ae60f181fe9ac3013c1d5842907cd3576026825704b208726adcd5b1ac20fcc6ae4d5b87f20ffc6ad4eb78eca096c3344eb58d5a3ace2148668824f04240934eb18212059c0934eaf84ae1a4c21686689d5b013c206807e9d5735ac35f8d649d530a647514ea79d4602dc752c693053d3a8e01c80b4906b232c41a4ea18ec21c6c74d4e9f8f3a3a76467876e9d371acc3c34e9986b21b942ae4e9784b60a9414f8365011e03d405b479983ea0ddc3cc4e958ebe1a24386877c9d270d341a7807e9d230d1c1cb4e8f882e01fa746c8b5118a2072745c18f1ce13a26083812a9c9f1d8c72747998776029c2d385c511121e64743c7f51086391c324844e9d0b01cc2a84e83908e192c3cd88a29d031ad424d4e7f831206340164e3789da1d8c71b856b086e0fa273ec8dd1031083e10783329cf7074409d81be9cf3075407f44df836a0cea26cc4d900ee137a73bc147038139d624f841d089939ce1c08e3a9c5f38bc2b54e718eca096c1bf83629c8f19fc7234e6f8d220e141514e418b4e19e47204e6d824a13f2735c3051cd31d941c0877d1ccf19541af4e65828e149a731c5af0b9939863e088bb0f6d397e39687069cbb1d8c21685689cb70ddc0fa8125197d3966208874a9caf0c143834e558e12394e3af877e9ca31d8c2768e4f8866158a726c7631c6d392e33e83790ed539263b2830506bd206e469881a9c8f029c1404e4585fe0d5a721c30504c20d7a720c1f50b8938fe20986329c7b1ecc46588489c771d940c78e39860a0d8271bc4331c6b13b42b5489d91a62272719c7610f1538c61d284070e160f1a717c4f309ea00b2716c5b10d5e086c2f94e2b87560fba316c7270f1918ae315807d0c59) (ReplayFast.packedGroup 6 0x209e43e8826900721f440147ef90fa1fba3c8c8cd0f2120c646688308f9723343e5478f91961e3a41ec8cb10f51fa646587e88e3322f438c46e791721b9a417c8b70dcd20b645886e68c97229432547e59146192a3d4c89f0c95109e41e8426874720bc1d147a7905a0e8a0f0c7e503c1017e3d4805e8f431e9c02f479f8f42017a3cac79f00bd003e3ca800e8f271e4c00747918f22003a7e2c3bb0cee113c05082a503da17121abc75d06ad0d663ae83588abb1d6c2ae45bf8b4e16fa2e1c5a70b8517062d385c08b8b169c2e247998cfe1e627ddc04f1f893e9e2d98fba8ec31d847d34ba58b622e927dbc4bd1f6d3ea63428fa89f3f1a147cf401d8ebe00727a9c2571ea522063b088809e7f1d7c79f47858ec21e12781c7611e053b0611b8ec0816b03d405a4f0b8b5e3c2a773c6b51dcd3bce3af8ef29c6b1d8c71a41858ec6061275cc2351d713ac601d8eb0824f00ec093421d809a08721f5c04f07d50fbe02783ee87d3013c1f443e7809e0f9a1f6c04f07d938ae0278e2a8f131d843c4478d8ec21e320ffc03d03fd159e3b185668acb1d8c2b2456b8ec615aa2b1c7630ac515a63b18568817700e405d40b7807202da0f5c5b503d50ec62d983b0825700ec09540d38092034a2f9c5b10be53a2601d8e88817300e405c40bd807202f2094c03b02513f3e01d812c8b9f16bc2e745d38b5e174a2f8c5b10be117be2d885ee83fb00f40fe4205807a0812100c03d0401080e01e8202878b00fc1e243c3807e0f0a1e4c03f07910f1e01f83c6879700fc1e5435f8eca0d7a1b0c76506c10d8e3b2836286cb1d941b24e4b8eb2392a2e8c5af0ba117562d785d48f071d7c3c147818ebe1e023bec75f0ef91dee3af877a9f7b1d647de46658d0219927c9c6871f25226e026889a9c6300fc718427184ea09c4623478f8f1e003a7e6c0990cd13f2e1f585b3075a1c1a7e4c4ef09e200b27e3cd551bf2164c6fe4fc587560fa2750c5b104363a827e1c70b0c3a1d2a7e0c67903ea09ea7dfc3051e293ef63ad8b769b53013c2924d57992a0ac46d445cd8e1639642e64cf39a5a065462a47558e3e149c377874e8ea71d4c374875498bf317c679819f1aad3eee205841107613df62a58f7c986b064c0cf8c3482c3058c0b0874e9f7315342d24fb78d4e10a424b4fb59ede009c087821d06753ece390862906921d327d4c6a7097a1b527d1c6a709921b521a5c721069604ec19a4f858d4e189c26186ce90331d6440c406180c20bac7c28f93068e3e8a7c2c2eb04c20c1439083471dee0cd46aec1af07351e1e3908f8480c300743c38fa91f6635740304fa3870e0e526aec34704d60e1c7d140619f4e00e40308017007a01bc03889390e420d1c17982a117b22ecc32e86671aba076419c8f85028e06bc0d9870507d615ac24d8ebd13913ece01c803d06d23ec41b7837912453ec617982a69f5f1bbc28c874e9f530184037801500e2005c0368fa89f5b169c44288070b7e0c7c2fa833d0e993a7633a87591d393eae33a876b8eb21daa7d4c721068e0c147c283351136087430986a30d9e1d4c2f7851b0aa213141f34fa78e361e127d2c80d0fef22bc3fb4fa3807600f47d0cd8719e20c6c6f04f9f807200fc26784729f3b1a9c26284988edb1d643b64e4584a639127cdccbb03323102750c6130e3a2e9274fc2870cd1349e65d8c41033234a261dc1f51b0d30ce35384c50da92ece30989e78d461b424a7c88b18760664693488b8326067c61948199d3e20623c3c7871d4228523c3c3470e42253c03780611766184c00a821d1f3617d401f866513ce169c00e833305fa0c144bf875d04a61e1c49a867906d616fc44288891116237446288af10321fd4406835905020c8c0cc89148f0f00e401e87869f3700fc33289e7007200f400e872103ea24d43c3c2f3054219743c38a149f330bac5ec4f97863e3e5644588af10193e4e01c803d05c6095c1504f91911223143fa4f8f8cba1b52746ce8d0dcd3e360fa8bd09f171a9c26286ce9f13048c7624f87897a1b3a7c2c34706652f661a3839a97ab00e401e86d10cba0a825d9c6fb0dd200743c28a14974b1a8c2f847578d520bac36846fb868e1c843a646658b5e1992375c347060a0cca332c70b0c3a173200ec6eb007200f437d87610cca007436682a1127200e401e87568edf22bc445475797ce2f641398ba4803b1bac01c803f0df617d400e87610cc611b450a8761133219d401d803d007e169c3ab83bb0b7a2ecc5ea8889118a235418e876e8f4722ec3d1805e8fc721440e388290fc53d7e25a8f5f00bd3e0e44488c511a93e0628d81be9eff218c3dec8cb0f793df62a6807e93df05ac4f748b391a622cc3734f7b838e3d9e7b387c09ef30dbc54e4f7780be02a47b287a0839f1f7c0e74f7582b23b127b0c10102653af675e85810b062cb275ecb330b0e2d3a4f4cb4b0b0a2cc2375c6fb0c5227a432c8f610daa0d1c37547ad9d7a1eb27b8c54d17d7135c03f46eb8de61bac3a786ff0de63dc47b98beb00fd3dce07d839a9ee31bfc3798f6f8096013419d48b5918a22d4373480991a620227b6c7b710cf22ec4334f6b8fb61ece46587b29ed3071c4338f6791761f7a7b0cf610de61bac1a3874e9ecb23343d64f618df61bcc37f874912121bec4f487490dfe1bcc7aa8beb82c60cd254bc16d13df)) (q (ReplayFast.packedGroup 6 0x44863958307223f0864199511d88521ad487c511b90761eea88cc6af059511ce326865b08d911ae239865308d5445e23384590cd11f8e07387e3096544560b28128858f0b1c87c51138bba082a759c3c707861a2c75951118f7a04c2887c03101c61e52886c6550cce11ba885c027004606442b88386a21305ac0768e66a20f1a04318449990761f1a249c493093144166e584811919440e07e84e2a20301cc2ab50ff88c2138a87ec0f709c143ee326865b08dd43e63499060a1ef01f403a84e0a1eb17dc1de50f38e9218ca777c66f1ddd43c61fc87a2a1df1c9c3c44edd8e5a051c76e8f14a1db1cac357821b0be10ce611580350086053c3d2433186721be419850eb82ae0404874c5110265439e24480d286b70454047835b0321439608a8706a1c7079c10050e18b2e15422e3c5c70401437e282855086570cac1938706a1bb0cb438350db8b920f1a86cc45b0785435e04780b68fcf1fa43f350d5874a233430683c6a1a7020c06180ab21a33d943da50cf861200b2857d0af0f6d4336082818102661f043e650cb810a02a40c087c90f55432604880f7016d431e219856aa18b08f41004eef9dde1da2861c721066543063e081329ccf00fc7334f5f8802164c0738f5ea17f13dc38350bd8a5e42ee6fb85911aa142e641688bea16f3e0c2de50b581b603646a250b38112030a858c0e701ba31ea857c7c1026142b639585f2a1573f2429350a98e0a149a466c40711992ede5db831d17ad429e01f803908d942963b283051cbd428e0b48fcea1430e04839825b0de20d9284fc0a70359427629781252137139c27e4e999d320b3284cc0f30179425e35682190be542562ea81ed1c8d424e07580bca1231de4334508f90160c82846c49f1619422e11687a4a1130e042a9508786fa3fba842c65d0f19420e33b905ca103107c227507f824a140283ec86f0fa541ee384874aa0f31a441c1877ca0ef086c19d50758d221df2839c69120e30e143be506f87021954724506d8d5a1ca41f285eea0d704945434f3183ea16fa1afc37f06bd3b4e1c08ed31e621df2834c3470e121d3a833c71311694196183821ca0c7095c166506184ae19a282fc1f5063d41761dd85c4a0b70d6c38350599e2219a282bc375150d415625d8429204f1ab481350538e361e22828c2e10731413e29984fa91a71a84469504d84ce0d8a825c5f50be141261bd876ca08f20b44674f399e720712822c07d00f21562769c6e90de23b4c3c64ab586f60ddc55a504387c200b2820c07309c540fe34685d4a07b1a2c1e3503b8c721da281cc2ff06b140de35a8668a06b139c27d435f84b60d7a819c25106b140c642b887d116a13f4189873ca05f1e5c3b4502d8cea1da2815c0911d4540a60b5807e9f6310b47d8502787ca1242812c3a90785408e355878ca04320ac426501f83ce07f280ec12506f614043b5901b90b6236280cc3a507cd405e33b852f09ce40561dd84fb088e404e42288589fcf15cc7f35011883217ba807c37b0ed54036344870d0ef5402e45790098e72401e44188be8b9b188c2e643c18d160f047315005912e22ba801c26105a13fa63448fe8a0031c247b084190e9d3ffe3cb88c09e1310747844ffd898e16927fdc5f90e75200e40187a09ff3089c3d14ff782ce04a27fac26106bd3eb60fa8fac9c8b19dc7224ff3897615cc2d14ff19d921daa7f7c67d0ed53fb60998feb8f7a1e527f4c70d1cc53f9e347877a9fcb194c3bd4fe385d20b9403f46b38d6638ca7f0c5bd1fbf13ec7eec85b11193f6e33d87689fb31a3c2b8877a9faf0e0474a4fd5886615bc2b14fd38d1e1df27e8c6b11e05331e29d812503ea331a7dac5f5079a177a7d8c56d0ac53c263ac825306ea3c227d7c31309f93dc611e82049ec31c243a64f47848a18ba7a1c2f105de01fa795c53b0e713a9e3d0880305bd3a66076807e9d2f17d42de4e6589da158a722c3bb0b7938de29b87389c5f091431949ef8e362376358878c91a7093444444938cb6124a466c3a507d5232e2998738918b1d8c7a348c38eca3a5a45ec3091f6922ee26a8f709173107c74c48b78ec638ba458c0391d4d17362d785cc915f1c5c7a148ad8ec63caa453c04f1c6d22963968e6491471bdc7d7488b8342222a450c75d1c89227e0218f6091331a1c7d84891848627ba15cc69b057104b601c812c8b7b169c2de45df8b52177a0fbc03503ed0ef601b83bc815b00c405640a9806202a2055c031015502be01880ae8267010c0994137808604da09ac043026904c602181308183010406040c38082030a062c0410189082e022820a84130114104420d808a08321eac04707a90f5e02383d687a7011c1e943d9808e0f622f0c5a90bc11fce46987f29083234c420485591a62152443c8d3110d20b646e882c8f4f23743d341e191ba0782441c8dd1121217e46e885e801f229c00747ed914e1fb23d8c8a70f61213e45388988f73229c3dc4839914e213a41bc8a710711e4e45d8792906722ec41947eb91761faa3e0c8bb0f8120ae45d8836902320ac40847fb90561fea3ecc82b0fb10e8e44183a290b7220c42d48479106211a3ebc8830fad222645788a090ff22bc456487d918a230a405c8c51015215e46288569053231444444279052109a43dc82910fd21b6414886c90a320a4428483b905220ea38cc87d0e31) (ReplayFast.packedGroup 6 0x62477c4ba9847e08024e7c237043926ae084808f1df1238e03d80790c5d237e07e84e08bd71c343c1432f881a0cba028c04300a231e22e5c64d0caa0b32290cebf23020eb63468e6280ab058c28d805388161552028c045190e0ca46478051008e327c7448c7500aa328c0b1851b081615543858ebf00a501567448c75008e327c27c8c9b080e3a2463a8047193e0e9402a432f84763cd2196c3a5078d01560288045190e0ca464784f90636326c64185cb078d014e18d8c8280a301146438047193e2eac02881630a36102c2aa804b065e0cb4194874d0bd23f2a028c045190e011c64f804b17562ea4028807d065e0cb410980531f9501460228c8700a20ca46474051867a01446408045190e011c64f8bab1752015403b80fb00960cbc1968ec300a61c1c7e583ad09ee17ac1f3851f8866125a02ac0511902057c6518045190e011c64f804b17562ea419689cf00a6015403f88df0a66238a02ac0511902328c0238c9f081232842c681d91355014e28f85210e0d01460228c87008e327c5d58ba900a2147c29090dc80a3328c2c781c3008a321c0238c9f00a2014c02a89ab230617a46538329191e1cdc1a08813230b1f7c0e65183808a321c0238c9f1756012c197832d1f9610242d249cf865e0ca43a749ab994601146438047193e26ac29989cf0bda233464d84f91d1231d22f6c5e90bda1d2a8c0c1e303f945fe07a8ea2a2fb0c143958334a2f717541208e62a2f31a4c152517582d2049a8b6c0f501fa11b251bc6cb0d9219a250cc04b00920702316ca19146e18b451e48d1831e23448b6516f885a15b42b3516d831e45b41b348d18e0a23428b6c66704ca099c45b462d8d4a18b28b5ce9300fe18a43a951638776452a83cc429097a409a811c23f04093c6638490789e2f1a8c30986ce945f1ee43e74a2d8e420cd236ccf550daf1b6432686d694571a1426786ce915f16a44574a19943228ac51786f70e0a28f43c6865d031e0d9a515ca2b145928d63b48ec90ab928b650c86f71e2d286651a8a2d143228bc51e8f190b0e45ba78cc727147928ee3b48fff0e7128ae51a8a2d147a1ac42c38a2a946b3c6451e4a1994321c4451e9175145a1c5c8118a3494731c247ec4a31a2c61b0250cca3b146245d45168a3d143228e48b5858514553c5e78b8a3ca2d71c6c8b64a19a2d628628bbc3cd093a12428b5ca3b146245d45168537147a402c7a88a34a0171a642d485fb201528ee51e9177147645aa8bbc6950d2e1e343918a34947745d45168a3d147628ac802c6b11c6528ee71985c3147619bc3558a350b5217ec80287689107220c4675005a00a235a8baca3d0e4a063c2b591738cb61e328b8c8d710fe1b028b7ca2b22db1ac478b516ba0a628e2468c56b087223428b4c4f309ea063c1b3826504ce00b28b3c2651c91459610c8336839f1e8c0e74a19943228aa8b0cee1031e199c1b35153811e0d8a8a1c21900593ad62d88eb4a06b0da47244efb860a395e1a38ee294671d9472b4a29885a38d2513c25b1df528660c790c6918710cc24847ffa26a16fa3bac0e105ba02a47b287fe8ee744d439c45c38eea170c513877f0b86289c81a870d14661dd47798a29077619dc37887730ade28bc274841f11861714442886f0aba05cc1b048c391da07b40fa88c31431170e3ba91430f02170c348836b1431450e81a82ff0eba1c3451987751de628a41dd86770e1228e48a185a70ee615bc51784e9083e20b444285bd0bfe458451b45c3a06a0bfc3868a330eea3bcc51483bb0e1228e48a185a70dde1e043488683143228dc12881f50bfe459444285c28eeb40d43868a330b4e1c2451c86ef06d21ddc3ba9143070a0e048a98a19144e19e412881f522ca22143f885bf04f617d42ff85f905a628dc4f38a34a2cb1d7473e882d06b213a40b98565145d458e43e88aaa2c317d42d38677077617e44178a35108a1a8c223849d0d9d457e30586a30d9d40d681a8a37110228f27c0cf81092545760e985450b49453e20f84e90cee0eec8a785bca2af1a947815035a06a28e47f38a290ce2455c74a8e53146615bc2ff8a2f077613a420f85bd111a211c42d844709f612842998a2b145a3f4451e51579fce28a4338903514720da48ab86910d12286451985ff0702289c12882ff03ea16fc44787fb102209ec18f82d322b70cf477251438e26450a8acc79d0fe1455e81a8fe7145219c43bd856f145e1d6c274841f22860e1450c915314721c4c8ab82510702289a8abc5a90d2e4556444882ea2a70e0417f8a26a2a31c943c45035a06a15bc5179151145a454c51e4ffd83ae3ff28a9c71f0f1145462c38a3d13de28aa8a1d1431469453e446884710b6111c27d849d0a5a07642d2514d8ede21d28a5c5bd088e4526423888ca2873d4451e4e598796104c72c50359fce1dec33586910d1228a451983bb143207d42e2888d10b61c848a1852d0a8640d45165147848208128a1c74b2286451620983caa2871d2c3a78247040a36328a0c60d0ea144fe19e852d0e9d0d5e1288356a27b1cac383513b89763cea443c887115144e62ff85bf226a1cea89bc5ff0b7944d644388c0a26721fc36151318dee1d42897c36f0ed544b6314806100fd44ae26c84e301e2126a894c4e10c260fb2893c111022644963a287430e0d04e60138021027242aa891c0d90389))) (q (q (ReplayFast.packedGroup 6 0xb2950c21903d54a7e27984370ac5463e3ae918ea53b091c31a529b849a3f027a4c6af21da086c2fa8f48914b13b4452529984ae1a1c33452979bba43b494ac40d07cd45662768fb0915b1e0432988aca2a70b54126915904fd310e05383771885024605d809122a54a4e1bc824d05aa392c948cfc1251f1fec46d4beb89aa2faa946c1d907310d5e17f836b06ad4a2e19e8394a183052c86051bf829a46fa896c627225944a620a91289097038c4254003808e000a7afc15b1ebd3f2e0278fcaa4c310049304f7b820a3dea89ec89b2279217e299885e827301b409c512382b2448a557c04b155d48ce2b89232a35303748d450d981c243628d6c0dd235943a60a890e8a1a7035c8695109848e4422889c227222543ce12390f2a1ab104c86a505186fe41427fdc7131ff51e9e2d587a683c316b40f05289882215521d1c5ab074549ae206926aa4c7090493145c78482171a8d7c413235d46e620891b8a26f19b489b4baf8c9e2eba457c69d115d457e340915ea12f1cac84b50b581ba42d2858c0e92161227e0a5889e8dd71c84375412d82ca04b28d3c08d234d4a1e0b2812680a30104028432d880e0cb28ccc0eb233140662039018803b194400e4eb9807a3ae2942c6b501a20b42941c82110ee1572940cf4b11b61db293fc61f078149f68f785ee9047208c1ac527b8c3a49e638586faa4ef10642ac4f5784863d5a93ac4170d9a49ce1228634a4e310040748794a4df03dc05e526d882a15520fbc2270b7607740fb4fcd8e16173a04bc0ef01a6025c7e65143809a450a935c5e907d149a623f80c4a4cf1a9c36992658ca6125a931c5c9040149862c6847f0965497e34386d2a4bb03d49154e3d9c7a12ca92dc65d0cce126a894c0730a9244a292cc0f708c2435a92bc64d0cba0a7a1d3c3a70785495638f852aa4a703c40694be9848a2fa2928c09d013619a2927c43d23dd493607e82450d9a0bea925c0fb09c549261d28bcea48f03c426d52458d4e10a43428668a48719ec20f8446955f057c5575241883a111a91fceed0d8d48f63848fe6a4771bbc37b874e9147149438f88a30a4548e68598105215d44063d987bd0186001c09842cf80ee4402164c2cf0cba0b2291bc5a90d2e1e7291ac60d21d948ce216868f0ac61bbc3c145eb8d1217aa918c6130ea5488e9118468a07b40f4237522f91ae1dbc2e25229860a48a2916c6f1066948ae0478ea2a0171c5c299900aa2d31c148b45229868e0cd2913c66f225d48960928ceaa4471a4c751846aa3a30fec1d0847923a1212e8e18479109548863d288690a7d487e24988cd23de35843568496a43b0f0c8f783a70921486e1848118a4330f9c8d983eaa1cb045c87252158106485290bc10b1dc5485606b80aaa3cf0e848f3521388f2479a908c3ff0f49483e0ee8208a41b00dc1fd87a4a3134624055520b881601fa8d4c08923514826204848907cd481e3f081c6a33703dc8cd52058b3205b42ac42a78832480214ec29d0caa0a9a901c083033e016c7b283b70155436e01490daa40305b48d2513d804e0874184913ca3ff46148fecf67039947ee0cc91c8878f104c1e351f9881a0faa8fbc0f323eb119405b51f382de1d2420c8554a3e303cc05b51ef874a101c1e151ed88ba136a8f5c4110aa147a607184450155472604280aa90972134425882b1eca47248f3c3f507a53dee0a68f7b02654796123807ea3c7053c11991e182620d048efc8170f894776329849aa3b7035c222847f21a5476604180d70185475e30e86810da13cde0e28f370681475620583e6a3a7023407580b6a3a3144c1e951cf84823ab28e6ce612165472e1fd84b2a393002405550f1808e43c28e3c013003601fa8e2c011003201fa8e1c3f508f212ca8e0c07300ee15628dfc0431e7146f61d383c4a377001c05551b988ca0f0a8dbc2470c6146d62638f7ca3671ab42f851b18122024c33450c1820243028d7c5c9078946b623f80c2a1b7104c86d51ab856e03028c0c235230146a623d80c285eb1a1c17a51a781d63a8a8d2c03901e601fa45fc485091619a242fc71509ce1cf445f885f0a29468e3408f8a858712342478668857b0af41618668a1b309cc0564e8f80560f8410e428380f201ec2f4863284f309e431d82829d0b01dc7424003906e1e9400183d2900703944014c1f8d0a11c204bc097057a034a5f4c0fd1d1d2f3e20790d897630224060488b9116307c0cb8c24975f19845d84bad975a2f3c5f4831d175d41c634886ed20e12ec61528bb1054546860a581010261444688881c4a33f00f401c82a4a18b02140544bb18b5e16d48624bada33e2ec418b8baca33f0c6418d8bd0a33b03c4046919b88c202da5e9c037006a2f4a8ccc08d01a5465e42684b2a32b05bc8c9c40b0ab146463e18132a31f222440f8358a31b05947e74109821204aa53ac5fb0bfe29d28c5c0d70f4926ae0938065135546263d681c6a22344443ed4ba98b5e16d45d451879cfa201a8c2c14d0265460e20c8630a1ff032424b50dd86b219242ae4fe18b5e16d412082009e6b19dc1dd8fe085eb0bd436a48ef8b5e16cc1e348ed91da23bc03f49098dea1c0c48449ab807626aa541c6f50e060cd253fca79150617dc53f416782ce3f3a761c40f01ee11742714c9b81ee43fa401c7a323090b7640182dc991f03dc26d4bab831a) (ReplayFast.packedGroup 6 0x2dfa999c687054530262d4933895df2bbc87793330af22db42748c08a80717e47984c098e5e153c3ac8a73169e289c2998715155a3024843903111a94cce57790ef0af20c145398125277e3b8a577d0ef15de1cbc2a78b4f0a664f32577d0ef15f22bbc877933302f229ca577c57915de29941b782ff2092049446a880b06420cf477183090256342a999d33315f140ee438879720764b42999c36f05fe1db4467886f1cfa4ccc96854019c86459c10e53ff8a4e465429553fd8fd249c29fdc2ff27f3094c1ac4b798bfe2de29fbc2ff10e621e443b885710163d2c27e832106b21cd432286e6a7eb092c7a453f386ea1db29f8c42d1cc922861b788a0a7df0bfc823912ea7db095c1709118a7d719b444453e9a72a23529f3c0f927cb08dc17d50cf860e433a9f1c70d0b9d4f8642d87f8a7bf49bc97486d4a7bb063c0c24fbb8d061dea6a8c52b08163eea699cb1516fa1e645394c59952a2b6452180a718b202f405d92b7213201cc0108d331aa204a40c98ceaa7b705cc72653d981764adc1338ef696d31e645b451458d46451293ec60b20d94516305927d1cc50f2e8a283cb081e1b3a9ebcd0b1c4e13e470853d5831e4aea9e9cd3f0326342a3c1c5710f054f4635384bd0da54f3e0688fb6a79b15e47134ba58e562e929cdc4bd27364eea519c5af0e1a28ca9e5c1bf03764a0604a80d29c0b15e470248a1a50222829e4cdfd1be213e467853c78106035c05652998d524a629e2c4110ab14f0e293852509de0fa29e0c025078d4efe0b38d0aa77b35a4685819f18dd4ae625e92b8a7771a1425e9302a77312f49dbc42908d94ed620783caa1bb21c440d90dca64b49449924c31834a30c2548d00515214ece93b841926454ec6097833d10bd42e638a90b911954186348907120c13a6e20883ca9d073a0c92047258e4a3a6a9d7c70d0d121752998c53b266217fc9d5876f0dba231c39c53ad807e00f42ea53ab87763f7c998530f89ce4c3a9d4c1e305414e9e2d4869d084222229d2c72b0665419e2d49066a74714cc4659385a70a13ea9d0c76d273f204446d539d8dfa1c049224ef98dea0c1477b818b1ede061c77c539ba34e1252980d30106b14c862b69320a73305e42ae53978d5a17ba9cac7592727139c98953918f1e1eaa9c7c50d11694e362dd83bca7171c2c95f51318dde44c29c4c4030f454e1e3778568a70b17d41d98e62a5d712ec97553838e3a17ba9c0c52d09f91be637886f90ea14dfe2fa937d8d163f329bdc41d11113c2633d86a11e114de63508888a6ef05e49855375832613f29b9c04d009e17ca9b8c66705414be634b92f8a6df23543b6536d883e11329b5c1731e893c6e0c78f1aa6d3078c10e53678d2e17ec38985e0a6cb1a342e844af895e037c363863f08994d8e01b803108a14d867b581c6a313021406f819523114d7e01980370a014d76426883307794d6e2fd87130e754d6634585d09093162441e88489e370c1478d53138b524c4a9abc71722a90436086812aa55f0c1c95753558866159a9a9c85b101d4d462509240a69f10cc792534d9fba17129a5c67125de39129a4c63f0ab903fe06380fea68f1c4c2ef5345828e06e2799c1bd0376031c7995343a29242029a0c4fb267f216c373533d8b521a74444533b89da1c1a99cc69d0f390efe01583bf257d4cde0b98358a66b46041838f14a09f139c827531f8d324c7a999c64906b14cc61dd9136a65f023c0c8532d84360cca995c17925ed4ca64378e7d21b94c9e42691c291971c544655325a1ca0642991c0790c694c868b7929f1cfd41f697b907d0355209e41387c4a63f1284360531d8d3217fc33683bb094244dc443c8870d814c6e41192f6a633157432188b4a62f463408493159d1206ea989c7171169412e103904aa623081c19e83328f5320a43d452c38b521c4c961530f8a6613f2986c41107854c2e27484210ab933b620f8ceca61300f401c829ca60f0ea4982c41307854c0e214846ea6031b8c44452ff814e19fc13f4ed5883a113a05cc0f5017133b676a92f698b733b462d819f1aa54bf633f8888a5f706946a94f298d323ca297cc5fb0d853c6e78d8366a29b0eec8a692f789d24bd27e2c76f108a3f1289cc66d22714bd620f855ca5e746c405b52f187063c02977c8870d854bb64168884a29b45342e252eb88523c92974c0f501794b9e326865b08d14b9633685ff09d20eec20f85bd229a1572971c69b0d854b8638e85f0a58f4afc96383c2a5bf017c42884b28ba7173c2e98407074a1a2c1e152dd8e2a14cc39e52db809e0f8c01652d984720872808c55500a6404296bc65b0ad54b562fb8b96a233086c88c50778e5641da969c5fb17154b46274855ca59f012c966c049037d45ee8f78e63081a45ea1d7c3af09ed4b2e2c38b64a2f745ec3198e62a59315540b1816f06614b1e95f807d08264b1a785cf0b04394b1e0fe85cea00f1c4c34b85fb0bc2401c39d52c58ce609fa961c75b09d222ca71fc5cf1c7e1752960c0d103794afe2ea917b03f94af634286a708523edc24891a7065a11b2792c6b51e494aee1308366a57310a43428fb7234e11ba325c41f0c9622247a5887511714ade04780baa56b0bcc959c6870da94ac60648492a55f097c10a81eaa55b17d4955c2d30dad4aa633a85bea54f10b42b352a58aca159c27a92a38872)) (q (ReplayFast.packedGroup 6 0x41629bdc67b26f5519e3438c32a8cb1d7412886731111518e0b990c6a8c3039479c4af38ebe2bcaa2fc4c50b45432634390c8a8bb0dac1b68a1ea1930bcc14e9257053e432495a48ad8ade22b2831c0d105c21ad4831545b83b24b02a2cc2eb1dc9515e12b86a905c60b2aa20c4cf288151563418c32a8a705e497a54518f7a461298cc1792631513e129931aa89b0f942954f878d4e1a147c34fe58d061d5a2b3c5650ace1bbc7f2544b99e232ec0cb81a31962435c61654498ada50f2a23c29102de1682a22c6530cb61b42a21c7290d5e17c2a20c6851e5d0a462d0926d0b450a1614282910cd14a36170928ca87f133c36b515da2ba16942a08f54a87b133c2d1543b85d64a329a0c5a707764d02752c25b1d4950e61bb9437849a0b5497f4af38d6a418256cca4315b22bca82ed05d0ef550a6092836d0641006e00d9428a86b1a1c36853a38d464e8a3b9c3bb0ee550b63488780a857202c18f542980ca04a2a13c07305f5506e1ef83b0a75709cc63752fd809601240db508fa11e23525e2c4e70a664eaa0e5c125105a4bf20e4c5ab0b5a2f1400787e10392015c0e553f789da15ac0c2842d0afd40be81788c0a7471a04a0d53358d4e1b523b9c5ff0ee644da980c10902560c341b052fd900e0c82955c75d04a24aaa95ec42d0ae23992955c41d25f941e62fd85de9467051c39686ef0de2509a3bfc70d0baa4cd495f464190b613f22f5c5eb0efe41e4320872d024a4af471c8ed3144e0c141c0826704ca27544ec8aad1f9228cc9558b7ca57b17ac396878915f14aae1b0916702122dea83cc5eb0c82290c7698a728bd717ac86e907921de1d6c5a787151d1943768778a72a0f317ac95590ef02f213a43ad82ff06da3a3486e92bd0e2622a4985932b0aba2dfc5998b150c72106c31f906d204e41e42fa849d0d822e0a95ec17909d21d6c09293f6a5571cb43c48a7299df0bcc7d44aa3897a4af2530c37104a219cc98045eba55617ac3bfd0ef14e62be451394388bd71d74955877f0bd617fc33685b70b4e1ae4320872f14c204941b682ff286242e45a78aa3070a33ba530c75d14c20bfc85cc4e721714e5e2d8862b18294aae95585eb0b6e454453981250efe17fc3979428a62f33c40848d36a51719b416a8f311db33e447e045eba86e17ac76c864098b31cac9cb4b0b89ce4e8a572c08f23e129b617f83228bd74aac3208a6d285a4aac320872f2856153c94585eb07022b942998125262e341a2f5d42b0c8217ac2b88b0b1ce62a52585c1250e5e153c3208377161614cc62c8ceb02124222585cae516164224053809102123092945d28b0c8150ae320870d0d1216bca159434a8731cbc2a7864115f22ab45a7812506ee42241c08533021233aa536ca6d286f43bc5be54298e5a13b44528ecd028e4ffc8518331065e34328bdc2d3173f0cf41cd4a6da86e0da432086890e1a4aac3bf86b90e5e29b48bd942921de2ab458a8b4f04a2049427385330e2a2e7a8bdc6411c2b1c347ec4a6d8c821a2438692ab0efe1ae43978a730e4e23747ec91511ea2296426c8a510a9e2984536917b09420f442998e14a86f3a543204cef9ea218ac6778167231a0e5aa18c1f51e624cde7ca8322a55743bc5b64ad9952a1e6456c528b9ce6290a8c3c571085a3f6482ec6ef0ac51e0e34787829a670bfc12881f506b2461c1914cbf893a4aaa5bdc20316d707d41bb8cbe8eff2dec2db864116d641743bf8b831da62bd23bfc88115f2289c1c0877f155a15c4699505d8c8250c42db888114e604941b682ff20ba0e14556825103ea34cc191842d0ae23f6440386ef1cfa4cdc2b4505d8d060bfc539836d024a16dca108571162a34cc55682f320ba223c408928b06413cbe1758f2ea86b2a5452186410e1a3f6456c80a7024a16bc3af872d09da1c1c184830702564b1c01280bb185950ce8e981bc973f029c27e885910ba216c3fb87d91192391c97f81ad03da0b4c0e185cf073617d419e873e96f719045bd838507022dac5cf9431a1de2e0a5cfc6410ebe1cbc440868314e62df457c900d0e1a1d7409282ff0ae250c42a78b4f0a662e7c7b1c7151ec52e7e5568a73162a029c2d48b9f16fe1a8c9ef54318b5e1cb42768707060e4afca17d1ef1d992dae5b6888116d550b67398af2a85713b48524b7b96f61902a14c8a51d9a051c8f7917b232a398c2f483309ec7139c299882d1ec52dee74a8b7d11022deaa13d3ff1dc50c462df83110e75509641c84b2a8473c9433382cca0bb19dc82e8e4503da17d492b86d0a8431a0c3c0541f86b239f4442541d84c60b42a0dc60b0da15066350841d0f39505e3ab85f50bc150560e1839aa6f310849bc541385e60e62746c4e9024a0bfc0bc836d27ee157432486431d1a0d62a08c0d1037d190632090ef170d503e7b38134a81b1974151540b8d0e0a82a04c705219e10dc2b5540791aa215c27e540585c20a82951d29f2546158a577c38707251906877864115f2289c5568a73210e235442b8aef169e39b627385331cd92bbe8778aef0c822be418291608c8343bc3208b4f09ce14cc53983750eda235499cc8571cd9190687789d515de1cbc3968a7306ea1db446b88d5119e225c42b8e7d1d9a22940a383cd0a5a465420583350662156417e83070612081c0e88125037613f40b9818d0dba0d6496d86410bc6) (ReplayFast.packedGroup 6 0x257c4b08a350b0e259251ac96100c63c744b5856d146a01240278f1d12d6018c4f7895f298231da51ac049009e3c744b5806313de257c2cb8a3512c226143558aff07a2386a51acf1d12d61674025804900c6013c4f7895f037205cc4c084cf12ea19bc8ac896509d2108451a49ef8976124a031c985130254944ba895b00c601a44f7895f09ba128402780492a7f32842408e1693df1aac57f952512ea14b44f78a3b12f5549644089849e3b013c025952512ca54fc2768f1caa7f162c79e5525809e0124a92895b0b0626144af86b10852126aa92c04f00925494249858312bd549621e858b00ca018c03484e3130a1d842ac4f3d80d201942a84d1d8d4e013c02484291e793466389898515fe1aae355872326e531de02780490096346468e847b18ed5206205841509214186792952529010eae357821b07564182952d29f1cfe4a929c1c613270554f61bd9294aa771604578553986f64124a9bd39f0645473e01e91ceaa6b289c55b55338096013c29555318e5a0c1c383552f816e02f434391b0aa5b11fc869520b809e482aa95c3851de554a617f931a83971d6c27481ca99ef0eec0928cf6aa4f1bdc38294bea8fb168c148841528f92e668778b98a25713cc1f0912a970b43bc5c253e38c164f8aa92c40907d53b5e38b8ed6aa470864856552189d222d2a8fc435019a126a81cc36d02f240e29f5c2d51e513c1e2d393ea9033169c33a8f071f55114640c83588893114431c8448aa3b16c42d78630a52b19bc3b5503382f240ca3f2c6770ed517ce2d38677083a1f921d5c5f30be20eac94a551b82e64fe2a8cc24103fd0c2e185826506cd0c961bb9087024a235440583249daf1a7476b5517886e0ec2a8ac1250645544e33d900ea6771d8c99d542d870a50b2a88d4f7170a14bc5b2504b837602540df49e9897e43fa3fecebd13d10ae634d866f0ed2235c3fe82d50572412c777550f82e621bc985548f8852523a71bc7151c6d53d62d394f4a8ff19dca3f8e449e5739143b788c70a763cac36e8f34a93719d4a4d85bcaa1b1a14267842d0ada11a2a85c58716cd5426571858715d95406a808e44aa0f1b3c36880fd09b554161258ef69ac301dc6b0916caa07161452f48a7914a3b3420588a6aa033e0c7ed54ff8502038413d54fd81d2038c13f54fb83b20e5aa7cc42d1cfe38d2991c62b08321ab49919010a9ef14ec2f554f58cf2234aa79c6f10dd20ccaa3fd14928fd426e297909aa9e303d486b502787ca51348139097028a3c42a77c667091a0b42a76c3bb1d0553ae1299378a9d340b446a885711ae211427483bb2486163427d54e78c621b5aa6fc4e729bd539627483bb0a01538e37786e90a5553866778aa2a9bf14bc27d534387764d0c8415021a3ce40848e154dd89b212b4a6dc57f1c4553662978b62a9af15fc7274ef58cda0eec7ed8ef526a153567228f830ed551e62fb9478a5af14bc6e850438d5a086424b8491019a410a719d2d71c654c4646a887d11ae225c38986f10dd21784988873aa9a710b42b54ec9a5ee3b247ed532d8de21ba499654d1a0ee01546ee54cf87be14aa7ffcfff1fb528ee389866f0bf628ea441c66f26ce220c3b454cd8d321a6c56054cb80f601e43178752a993049429d84fca02f127c20e9016a98f150c83454c588160faa999c2f326653d3e340861d23ae3f0c2e686cf1e9e1d328f2c41723c9530e2199480a12b216442287f708a211341d98649212953062898e1aa97f04ec1a28334a97b0eec67d54bb870a3cfa895c3b1081e44aaa5ac1910375508e0a3872d0d6a034473b81bf284652d410a8211297242ac294852701360f6c38282cd11220cd2a5cc16d00fe102ca5bc415092552d676e8f15250a0f7c13190cea847034435a80fb01f2508aa59c2d317b12bfe8778afea96313c40c854af8046009c0c8502f8cde40bc46554ad89da3f52060c083018152ae149925ca9531c243bd54a78e8e146438354a59ba2336427c8dc6a9470b4c13c54a19c8a0eec9a14e87814e19fc74346418c82203aa4fc61f0785099e05d92b704ce0d92a4ec00f0f9e05faa15ce4b06f207d4a1588d4a06f098481b52a9a552526e7c1902ca9271a14a495499883e2222a01c67928054e5e2d79396a71b0ffc9c652fb833e4bea1dfc68b077d498606e9260a4d30374934413980ca04e2891c19722454ee634293b8a0c31d7c8304ef98cc23be2950c30725413cc633c8f30a213012488450f3883243ca834c72120d1525e756807f0092124a7cbc6791e6207d47cb51358d0a1b427fdc6790bf23cc489a8ffaa92b4f2c07781bea2e719dca3f51558ade45543bd905d0dd245ca8aac64d0ca61e3437b856294571a7c8aa446f899e11bc23590fb08560f1c5155493899e1b52a48c87310f222d47a5864506b1523e25e8490a91b0dac55d44af81ca12baa45d013089d52262c28b40a8db14ec459946ca90f13a42738b4aa90b1a249d6547f877651faa41c60b0ba152060688e809d071074741547f893e4902a3ec07309b928c634b85fb146151ee34c84a70d8151e634b86c0a8ef17fc53e547584a24c6aa39c81d06b151c61d985f51fd128c65188f2aa8df12742d2546d905a23044299385a70a3caa794c6711e515136394944c878b0e941e2546b8afe4d52757c7630b621abc75754698cf619d452950598d4e)))) (q (q (q (ReplayFast.packedGroup 6 0x2aea08fc11f1d32281208fc11f053f1bb437d411f853e047a74cc11f068e0a7e14f9396982b1a5c34c8b3897ff0bfc4164be18476226a5e4c4ad15590a7e2d8829e939f16045b7429f853e17fc2fb8b94853f16bc2d892d3171d07fe32b86611fc22a0a096c2ff04a207d47e08fa5063d047e2d78b8d0b622e4c330864f0b6a04b408f8e49160207fc1ce834317c2080414f41ff939e198408f8e49160216bc5c685b505ca0b840ff8ab706d63e324e7c661023e392458085af171a16c45c986f50e0616d45e48ab717c2273c1994be1867a0d1c5cc85f906d60bfc7cb4bc99792198408f8e49160216bc5c685b117261bd4381907105de2e6c44d8333068e2e641b785f917ed2f262d885af0c5604b408f83470b6216bc31586f50dda0e745d3c74f08323d1a08fc5b10b5e047c3158347140b1bd43818bff0665047e1b485af171a280450285b117261c0c5d3833d068e2f241c58b9917521c4c2fc8bd703e62f840fa80e5156e0d7c8388b01150e2e6c17f86750ed625c446b88d5023e1dbc43e8ea70b7a0ff439f4ba78b5e2e342d88b930dea1bb43a68b990bf23052503c7130bf240242f0412d8b5e2e345038a030b622e4c37a87030dda070c5e4812d071e0cd4199815f17fe1d345cc85f9200e3a641088ad303662e9a74cc6570cc23a6444d5007871e195c330807d11363f860d982cc97ff1bd42d785b10dda18ac11d8baf8e9e2eb620c862e825b070c5e486611c922c045ff90071fc22ebc0968baca00f17d42d78b8d0b6a2adca8c8679175a0bfc1b5811b28612ffe0e18bc917fe2e6437a86ed0e992ffe3308e49160216bc5c685b11726193c376872f0bf218ac5fb877d20ae2e6a5e4c5af171a16c45c986610c9e0d1c3158b99175217e45eb8bc903ea0e341c8829f853e2ada5d3cba717fe0acc5f04ffba3823fae20a84e09f7f17ac5c24f27824a246277dc24d25153be61a183470c9e198432b8e4907161b4436a8ec9882e547263ac12515112fd65448a7d0bf22a024bac54320f5209e0928a8a90072a0454485fb150d18fe06f8153033e07120e5cf21060a3c9c0e5897483e30e3478f41cb8396061c0f845e399ea33641598c7483e30cbc77c8fbf04321cb41828f6f1f9242940a392db29c5072e7df8f27047250041c081f11e4e3efc11c9401060a2fd4758817306ba0da41978ef9067a081c3968f6f22c21d94513838b039643bc3b688d90fae178c5548a69024a0c9466c82730355178e467886f21de3b2498592d10c7e178c5408b3916360494a11924519b22b445c982d51565178e46a887d11ae225c38985e30e7a0f34296852883973efc7938239280243bc0f8830517ea3ac41b4833d22c2051c2828351172e2ddc54585a90e2604940e58ca919ea0c0c09b8827071107c677d81f121de2e720f8c3051f7e3c9c11c8bf502e6500477d832f22c2051c39681f1144e52fc1c690ef16ea2ae472588cf10de4c2c59f85270a5606fc064920a83e33efc19783051e4e08e45fa818b0e5a3dbc7e4821509ca5004758817306d23bec19e820722c2051c513838b071a43bc5068ad5172a2a245088b7515720494192869f207619f49df89711952336465d81f1112640742bc86df029a17841ff858b10053d662bc8e5e9e8310545f585589e3b10547ac4e6b9a8631041398d489cbf35a42c88e229a3335a471385931c4533b60928a8098ef04940fa8ccc97eb4aec185821c9303032495880fb037d25ee3269264865f0cbc721837f12f6051c182832f20ee390c3928f27067a3efc103834707163b9c49c89f9141e28544d187131ff6392c34e89ed200e235c50188970d02505a4bdcf41065f00547df8f27047208747a8832f12a523ee036806b007600f403889191cb63d7247bc1d927950cbe7938a27002a3efc11c821d1ea224e479380151f7e08e410e8f51065e0ddc48c432f849a289c00a8fbf1e4e08e410e8f51113625ec0b9830522c20cbc7de89c9142a392c467886f11f6429447b84e5269123ee1a3814711f50cbe7938347144e00547df8239043a00fc0a38505070238e432a877f1cd6538c19783e500d600ec01c802f002200f401f80d300a232446788d151b0e37c462e8e0301ae052c44f822d122b0ffc7f548fb802a08e410e806b007a00fc38794e30bd2174434586810afa0bec48a48f7802a3efc7938239043a01ac1829161028e31dc47b838b122a15e447d857c922b00e401e8d952756375247dd055279523de7df8f2704720d1c00a821d12f605cc0358071060a45840a38e490caa199c4c093ad253a23dc2bc857d099e429a47bc03b007200fc62d847117ea245447d88f728d233b263bc38d03b228d62bc8e0093df1a343068fcc930341b49e5497b9e4e0c144bac14706c20e340dd4971a11e1daa4b2d0cf1cbd25860ea80fe92bf19ec2fd91711fb5256e313862900fd1aae37486ef2a65018e0318f1d12d6013c02486ab0a8625844ad895f0b0e26148aa896492b71c24249859712b51aae03280690d5615524adc77b0c9a4772355c97b12b61aac4af495b9a32018c78e896b009e012429684931f3a27bc2cb897512b640343b989708d5726144bd804f0092019c03486ab22ae2bfc31989750bf6329c2408e1c80c73c744b5852d1302018c2a1897b130a1aac8ab8aff147625d2031c049009e3c744b5806313de) (ReplayFast.packedGroup 6 0x217c0688e770576437c03f832f238a471c50387010d6600fc332899913da401c3cc89188e03034435a84e30a3e064215dc85f0e5a437c03f832f028e00e401f91c5238e0aec06893b925d63c8c73b87010c5e281c1a383350de237ce396874c940f156445281908e0300f401f868b1c110aee42f814721be01fc00b803d007e0aec34593ad0ba21bc4a71926b1e290aee8e391c521be01fc42f82bb19fa14b400b86b30e02150c31a90ed07d23b7410389ed1406268c50789f90d32281a380ccfd028e005c2ac8a0b07d21c02505d0ed04361d2419847018e5a051c29587051cad0aee67e872d065e051c00b803f0d521a145058df30ab23a841f4852b1dba1bbc37e87050e023b8c3a4913500c21b3c15d877b08aa28da6f9cf9f0b3252d267ec72d028e149c9e1870520ed282e766950d114a0fa4750855890bf437c03f8039007e1acc42f8cfd141626649dc8f9d134627242c2950d13a9282e86f807f10be1acc4cc90df00fe282c67e80170d6637cc94b83e71f3a18bc7ae8e19140617dc4fc4e19934627e44e4858507a227542b68e189be7437c03f80170d66034421492eb20c21544876821b0bea18d494282c90496095c13082d320d224e47ae81f518c64aa44bf4cfd8d6626d2631cf3106d63b62505d0df00fe1acc4da90df00fe217c01c803d007e1acc4cc868b275a1744377870b141e282c31993b91f3a268c4e485851f622752505c6f11bba4cb483b83cd2761217e86f807f002e1acc21e8c6322ba3de467e80d108664d3ca619061079a43b410d92350c164a1416484e30496195412b82d3275a076499681bf067a04bc4da8df310be282a6f9cfdb10be235c48889330fee0dec97f4cfd8d6626d400b83e7252e10f401d86b3134627e41e88df309ba280c2508f2719f937ce8ae8a15007e3e4c80386810cca4eb42aa8a0f0de214cc1bc93d5070e37ca7bcc6b31ef227247cec9b50b0e268a7bcc6b3136a45743598a15139216044ea8f7921da48d430585f5141e40bc5014f7981a2005c01e803f07d641847ce86531c134eb42e8870b0c65318e86f807f0d66462c00b83eb007200fc4da89f913da0eec7bc89c92986268c1e88c631c12401c05389189c13268c21e803f09ba280c2508e089ef319dc1dd841f0b0e16044d189d501a2124c262849d1ef2280a8c5c43d002e1acc39590ed0d5e377410d929729de03449428f250592092c13086cd220649d4a2d878703b20d1c0b986f105fa1c14748874f06d2165c2b189c92636260a7ffcfff1195458e1dd8e40a2c31e6449c515d8e1a5212896c04d00961c1437b833aa223013402486670cb60b4286fc04d0092012c1648331072206fa868c3a100be20ec86f83d2a14f03bc9f2507b81e241ea852c23b081a17a431743c5880e0f12847c187061a4aea83dc4090912137282bc0310082462a82ac237066140ee0a691109f1b3d9c0e24ecb9ca2051c45280d11d953dee374878914993de62fb914a9ebf076434084c522ba30ca768c67722c53b2637883329d4f15fca6985789803120423f8e0897e710547c641198072046237ac16d0dd9195e37a86570f1a047a02bc05700b62fcc0994bf787420f4a5f9c7c3106e0f4a5f7c3f90f492fb60ca8f7a8e071e7c7b285b3832a472208cc5b50b660124046802d0e021c0c0d981b102312efe2738500977b2efc285850f17792efe6008513177d2e9e86880a8945f28bc0c046ed882a1542327c64f0dd91fb60a78ba706821fb440a4be188c249ba376c6ed0ef52f6e03c812697af3d948624bd3a9ee14fa5e8c08501c202a25e0c8c10e712ede33b914a97530a648d34ba7844a08225d1c5f90bee2e62502c6c31dda4a524d5c6f50b5e16c43768ba70e99242633786751719226e3ed81c486cb0d941bd836d16090d96545836f14990a7e768948d160907fe33a922f2059047e376811f053e3cfc1b281ff048e0d1c76489aa83ff047c14f86ed1e7e0d9437a870311360e6c19981ff17c119863fd828086cb195c32786d106ca226a152c0f5238a3a8a14fc909053e091c08f86b90cae19842d7864f0b620d1c3188ec920762ea4206841917a626ac5d18e49054a3b445e88bef17e62fb40238f2f0daa2f841c88bdb1782088423c8f5e9357195c327838b0da90a964848ba9023e19842d78ba31c923a9a14fc909053e047c1528365176e2fda152c909023e0a941b2c6570c9e0e2c36842a592120a7c08f86610e0616bc5fb8ba917ae0a944d5836517462814768c3791ef12e8e330864f1da10a9614f890917522f5c5fb86610c9e2e8c1528277157639247bc4bb797522eda81dc5af0b62091c2098630a01319d4a6a50079f2624e27f0c23b0439242608f889b12113a9e7538b0492133f84484811f0dea1c0c19a833302be195c2d7864f0b621b54368841701f608ec89686309fc316c408f86f50e0616d4199839b05ee0bac10e4bfb85d60e6a14fc29f17f6047c44dc6f50e060bdc175889b06653e3637a87031dc652fc2ab4ef9957217e4559429f853e2fee2fa864f023e195c368429f867a3e3408f85af0b620b4c14f838b05e63be47f08ab106f22fea7f0d0070bf22bfc7f08ab2a00f2ae45818fe186f204b214fc5f5053d3e3637685f50b5e2e442d88b970bf21bec5ce4f47a5aa2e42753ca0515760dac5e84e9985aa2b5a502cb9103ea)) (q (ReplayFast.packedGroup 6 0x5c44089ed0d0247242e893ad13f217d44408a0f002a1a7c0088a1506d24c443b6401791020054009801113060e1c12982ff0022285433a8759141e0da401c803d0d0e0bcc48c82a10cce1dac46a88cf1cfa0d640b98179139238d44da871509ce22d200ac2bb1102254a009c01300220184342803f0cca00e401e8899110224e44f6899903ea310c48c40138026220450740139102004c01c803d113200fc0378939002a392432a85d511f5005601c803d113224e40088a1506f2260c17f82bb12a609340088a1500da00ec0388fef119e39f41ac8173174e07642ac94f71e4e33aa009c8810026260c01c803d113224e448c82ff002228541bc867d0de21c3c8e48f27210e27e44b888d5272a0cf477189b4802700e401e8899110224e40088a150576254c036806b007e01bc0388e490caa004c7ae91c90ba227e42fa869f12324c448434013807200f444c8939002228541bc8c3a8023004c139915d057601ac0088015007a00fc0378071002e1b446c38df10e4e220431a8f511bde1e34701821d0d6216ec6d280d3128a0adc64846d18da2005c009827322ba0aec03580390022005401e806f00e20c7462387271102069431a8f510f1a36246cb821d0c9a19743588d6d233e034c11382fb190635e4159808325b61dd2368c017002609cc8ae803b007200f401f806f00e233ec6668c2d19e209dc39388810c6a1e34686864d0cba16ec8cf892c8027004c00bc2730e12457403780710ec23d4431786fa80270e1400b915d00da00f403885590026241c48888ff11d614ec0fa8d928027005c0368071070a15641398ed30ece00ec01e801312de25a44bc8cc71245004e009801700da01c41c285590da2005c2f5803b0e4523b62ff8efa8e47049429d8d068da345744f18933138a1e647c98992802709cc769803b0072004c008803d0ab605e40c88d2b196230dc18d819f1a620e34694443b824a14ec682427384e6283c00b89d500da00ec03885590a763c9c68342738e1241cc67e8938802f1d7c15d8011002e09cc91e87230b4e247c34194a90ade23b408f8953133230944e486770eb624f47c589a308761a8449a849d1d06092c1268a370da124d678b8934927b1c8c139923d11da266448f8683295215bc4e485f51c8a223442d8f2729c924d615d806b0022005c01f807101a6268c1f48c01193211e464b491f8e4609cc91e82bb00d601bc47689531332280c48c891f12720bec16a8c4c923f23b448f856f139209cc78c8f271c11247e15d88ed12a6280c3918273247a2664384806b00de1dec348893905f60b54626891891db414c1394723a2ba01b4035806f00e243bc7ae4273a2ba1d9c036806b00de01c41398f5d13c6241c3918f9f22ae262c4d685550a6623b405392d3126923b601d8039024a30a2391d15d04e601bc036806b00e23d744838723131618d44ef89e30576251401c88ed05f624b47a882d5014e27742fd8c5291db01bc036806b00e245747ae869120e60e143749085233d1c8e139915d13be01bc03589070576251401d85732a560bec496812505aa335a139d15d057601b4035803b00de01c45ea894d11da1c8c31a893f127a15cca9582fb123e04941398cd6927f0aec391894b12a645544a185ff0cda00ec01f92e529420eec0cc8cf88e470aec4a9915512863e7c8ab893d127e1e1427485330e463cd42fc894897ab2f54507888117aa244401d803f1a120494a9594bd132534265ea8911173201bc038915d0c6a0aec035803d007e0bec49982d5189a264c2b98dd31b8616ec6ba4c4d807200fc6264bd5a1de24645ea8f9f25a645844cc4bd5a2ba00ec01f806f00e218d450185ff17aa30947938cf897ab00ec2b98f271a11192e3ad864a8da31b445ea86a512714c2634186d48e0319e438048c38d4e13144614f9f8ae63e7a969c2f325a54bae349846ca5b700e401e8270a5ab1a0c384877ca5a70e1498452bb8e1241ca94ec03d007e4d62945d37108d945e601c803d04b60dfc8bc52759c964a3ca1c526586fe0a72917c4ad1c4547763519382a3931a0401e803f2905110e2218888a3170d1c3a94f9d87763e7286fc70b21bd44d60a38330926b24d48ae892ca1bf00f401f868b0ba940fe34194a8a00f098488c4cb5807a00fc65a4f9d9c963e0c7204f938d1e00e401f842d0ae211c27bcc0a7024a30aa76cc3bb03ea363215dc06d00d601bc03882ba9d97010c7f64ea183ea4aa270cc26104364a12656ccad08e122d62d388b49c13260c48c803b002600442ad8179032232c267ecf27123245744f6803b007a01bc0fa88fb0f32266466485711392337c1c0898299bf0ddc0bc8d3284e700ec01c803d185609cc6644cb58e1640fa626c3bb014e3132656c42909c130961dd8998974f00ec01c89191e4e281e6128cb5032a32b24bfc15919bd25be4b7915d12fd0cbe46a8857261e0cbc4da485f8106035c5d380c0859b034435a82cd0592199c10d90608e03169c3ce87f11f810aee86f807f002e1acc8e291c710be051c15d8cfd0e02156450583e91d9a268c4ea858313911c060a38cfd065e1acc0ec81bb032205cc2a1832f028e005c01e803f1d9a0fa483b86f127da1c04732856f070e3c9c1b293168e0343b432986670baa446417586348577437c03f885f065e47148e380d11cee0aec76581908577) (ReplayFast.packedGroup 6 0x324e0088f3297d700445f54aaf80222aba645c011228532160088f5698c700448da4c53802245a25f4c01117d13136008916a975700445d54c4b802242aa621c0111f9130ee0088fe2985300447a14c2580223bf2600c0111ef92a5e0088a969123004444848bb802222ea462c01111892fde0088f5497ab00447884ba780223bfa45bc011116d2dae0088eac805b0044016407f802201fa530c0111d2528de1f990d094630044a114a1583a63ee2507c4f309da0fba501c011082a3d324fcc14f026127b638f94a6895f19c425749698d3625a201dc401007527a63ad95208577056415d49e7820a40ea3f6c2250fd90eae39583aa90331d6440c47fd8b161ff24f1c75b29d5277e33c9430929b1a9c4a649dd8eca40da4eac25118c504b61b5812c92c30ba44b045b58b6a54c24e4c42913d1271635a94ee936b19dca5049ad8cee4d0a4d1c36b1a65266633b914c93270fcc5fb406f886a01ba4c5c2bf214d0886110920e930713bca0d40c181ae03024bcc2e504220b224b7c75d14c11dfe344877e92d319cc8a949538e2628c2237c68508dd2536214939a91df23bc759494b8eb24dea4a4c2ff285125163ad8e8c92871d6c9bc493f8d02451249ec54d225124e63389350926b004420c8245152d24ce8d6859126c10ea61d483c6925b11142d94009829604042898009232100ee2c6803a92470d841b186f10caa1df248fcc7515722a245b58b8e92330f8c47d4911809e012c2769254920f23349dc48ff9ed22f4a47dc011219e3c52475c61713cd239e04691f0917300448f2470380621c0a004c7b9106e030c00483d28f1b0fec01b80e702b21e7a3bac03101ae1e523b0c43d073e0f0a1a4c349218518ce03b80750c651c9e00886f70e9648ec12390288e470cc483283348e1f034435a90028da345bc8e945b381be16ca358c0330062308231ac34123be04d2158c2b30562369a221cc8b190a0abc649427b8ce6093416a827a888333c40cf8c5c876f009401481908577065471640cf81e2439a059c69304ba02cc150409f806a422a017c195005d01c60a8813280df098c067809e80db37549748c6e80d72cb45538e7514c50186348829d05460794100403f802201fc7ab82450e9900f6340861d1f9900ee0ab850f17a63dfc44f40399fe24b42017c03101be46fa009cca71c0e0adc6d64011a1de00bc0098011057601b4035806f00e2254c50a8a0313461a6c3ac866f0076275427084a70072266420e8fdb11ae21fca3d86c7076e0b540308a0f1272260c65a82531e0e3d7201cc011142a19bc15d89530d3600e401e803f1d9e235c43f86c705a60b5449c869325150cbe333846c84e70b5494d403b8026280c01789a304e6235c4678e7d10fe004450a866f00da01ac01d803d00de01c419783b7141e1104221899921be15b47ae89c912323c9c274901d0b763332221c011142a0aec4a98f291dea0b544f68cb5127111060098a03005e268c03580710882266426e84a11c4511060098a03005e268c13988d710fe233c73e832f076e283c036806b007a00fc037807121be3d7470885bb1b290cbe0088a150cde0aec4a9869b007200fc360832f093a12842358998876f0aec4a9803d007e17d42ff89ed253a17444cc868d1e520b5449c432f8022285433782bb12a61a6c77786c100c212844c1899905fe0dbc12983590ada24640bc89c884e7004c5018011142a54f448c402f802600448028a15140609cc4c19227057640144a982731306094c0098a03005e24e416a832f13aa004450a88cf1cfa0dbc17f835902e607641c38ba6805f0aec802895304e6260c1298011142a0dbc17f8013140619bc48c802f13aa44bc46a88cf10ae39f41ac817302f2272472689b51e4e426a017d0050882246415d89530026280c16b82d904e6260c1298011142a0dbc17f866f11ce00bc22189990d6223544678857101621bc73e88b906b227240b990c71c9a13944da8f272852407427e930f02ba0edc7624441857640144a982731306094c0088a1506de0bfc0098a0300da01ac03780710c6a275422189990d62235446788571cfa0d640b981d908823c7c34689b51eba30947938bbe888318d44ea844313321104358c011142a544c48c44418c6a275422189990576254c12988d710fe004450a866f0eb20aec4a9869b00da01ac01c803d007e01bc03886c70d8617d42e88f5d1e0e110421f8c66888700e401f84bb088518d60088a150cde0aec4a9869b007200fc89788d710fe1b1c24e84ad1332110e21492ea84e7004c8028a030022285433782bb12a61a6c030827313aa0cbc49c917913323f6c256923e865f004450a866f0576254c34d8e4b2526235c4f6887f0d8e1b0c25685f5253a2662030c2bb12a60b4c16a8061127109ce0089005142a0aec4a9806d00d600e401f806f00e209cc4cc84bb085245e423689390d160de41268e4b25223d72139c013200a280c1398a270026280c0088a150cde1d6415d89530d3601ac01c803f00de0bec49c8379049a392c5ee8db71896110c46b42738022285415d895306fe24e493a891880c300e401e9264802f17d49b2401589d61572009c01100da01ac01f806f00e2004c33280610d0a1a1c4408a1512723d747ce89988027004c00a837f110224e448c8a0f00222854793832f210d0056009803d007e))) (q (q (ReplayFast.packedGroup 6 0x202c19145c182e617040bc89b11452271a2e0c2ff0eba11262d4871711c109f61b1844b0b8211242bf827c889327444b387f111f909f61b1844b0b8211241c38369105222bc13e88e50fb227fa414c03524f220a414c8d94905300c401a8037188a17246324449870e0da41798687089249ec4574449806200dc33b88e5111a20a442388d508923a347d5849d266a267a457c905115e25b2472c6771c0d22be4f287f1aa264e7c35245c1806a00cc4ca88f51d5a2562225c3690702112c95d8035006e17044ac88f11242187474345c1806a00dc01982ff0646203c42d85030a5a41a2225d2bb0e123f6422585c1006200d401b803309d2140430e885d0faa1fd4408832305fe23c449081ad04f2070ca5945c1806200d44938963138219cc12882810c3a1fd2225c44b0b521fc445788f912c617044d4875d05fe1c44470d09d09ce4cfa457c031006a00dc01984e90a02187442e87f51022160c19182ff12ba2484a518fa88897259c47e844b13751fc638f85c10fe2259c22588fc8b8300d401b8033124e258c17f8323101a203c3b7885b1c82140c2e089bc8fe300dc01a803309d2140442e858310220c8c17f895d24f6538213ec27d229200c401b8e928fb33e0c7d547d39b2e363c2ee8d6c8cd73b5480d8ece8cc3103c26e461d806a00cc70445c18a5a3f0a27fc031006e107c338948b1da9112e018803302f23bf213ec66d0b81074e0e981d700fd07fe0a393c2807b0d8c33087d90fa61f640ff8363007a414c4f588e504fa26cc2a188dc84fb414c38586fb04fa19bc2fa905303b2112c4d0866b0b4a216424e84bb108a4d8c4cb444b806e00cc457889310aa2efa13ec5f50d2e1d642d48037006614b42a187491366139c27f871710b2214c44b882d0bc20bf410390c2807b0d8c2d490530eb200c401a803713d62394500861d0d0200f4470875711d224dc4d08951132e19f4126841d28321fc441f827d197e112a474c70b0c3a50fc93f8bf70a9a39fa470c61d2345237639083470e9e1bc43a981d917b252fc5f485a4918b17d437d47d9a1de2832335c03700662efa0ffc3630cc219ac0ff87d3a0a6284a3c1c347072907fe01a803703fd1a9601a803306de29b2335c3630cc2282433a8e07105223547d583630cc2282433a8e07105223543358931144e25dc1ba890e8cd719847258a088cc300c401a80370d4a19ac4f08783132215cc779942d06d20e044988e4112ee19e444782510cc11e0e352866b13c21e0c4e1856f285a24c43cc890e8f0719ac3ec89e08cd71c348068fe720e615bc4c8866b13851a9601a803700664aec35287830fa6231447c8927137a3a541b483811d0e258c4058a6c918b1a943c187d325761c24335c41f006200dc76a885910a62114437844f0cd619fc3be88e907024cac49047d3a47a00d4019898713123a541b4838112b20bfc3e94783a57648f43c186770cf224923c1c6a5257600c401a8783118a26b449348c58f061a9401880350f3226b447c47d9806200d44d647838d4a4aec91e88f5130e24943c192d5131e17047ee8ed48f0700cc1c08cdf12b11a9695d923d0e1200cc2b79155201a40fca548e530cd60da41c087d90d4a25644c48783131d1f6601a80331256248417f93371c0d1a9601987d90d4a28043c189ea8fb300cc48688f1120a1e0e2fb82ff13bd170601a80370bee1702352c79912d90d8e4fb836320a627ca1b1c363137e251c4fa91550d4a26343c18037006653dc2814783928e27d4485878306d200d401b88571d0e0e1449746a5928e27d435289db0e1a0d8c7ec89be8d4b1e0c1b48363137e251c4fa9155139a242c4708031006a00dc0198eff13e21a0c3528f03135e426c42c885d0ede1f642e29083035619e44c68173125e10b42b888c48f070d8c4df894713ea45544e68a3913e61e0c4f886830d4a3a543be92331e06276c374898d135e237480b899c94730d8c4df894713ea45544e6870914721c6c3be8e95131a237432689db133a3c0c80b89ae8f070d8c4df894713ea45544e6803700663bfc4ed870d0f06263433884ad29ee4d8c80985029dff0d8c4df894713ea45544e68031006e44dc2ff888d0ede211c4638e37135e4af44c68e93895a11221b1c36312151f4e274935f26a60c8a372d1491c810d8e1b186e506ee24ba372c36306da3a4a1b1c03100660d8c31d86391dfe2bfc0bc81ab0fa621bc73e855d0dca0d6277fc3631dfe24bc4a389f50cf23f5c4ed4eff928e27d40188033214205cc77e4363806200cc1b18efd83561f5442b8ed589d24d7a1b1c17302f22bfc4a389f5006200d4019838106c239c41b182fd125e092c759c3231f4a0a024a3ceb3125e19f4485837d006200d43b588d70fee0a04126894704a22bfc46c87d700664dac0d54e0990ae202c704935e9d67242c5138aff006a00cc756c2ff2a713a4e5138afe9d1b00c401b8ed4807b0bcc01e861d03f61b5c45dc8bb17d639fe1a787529c131b941914e07806a00dc2e24dd38ae25082008c0111ebd370e0088f1c9b6f00447a0495b8022256a6d6c0112415259600889649b4f00449524d93802253e26bac011204d34ce00890429a5700447a746d980221b62684c01129713416008949699fb004482c4cf98022433a663c0111cfd32d600892a299330044a044c9780224c82468c01111a1) (ReplayFast.packedGroup 6 0x23e67398ed315622aa447c8aad075e2a7c512812529ca214c43792f702e6422247cced31ce62aa42c081cb154d23d6384906f0ef91e1632586e326351c6e38d87851ea22ebc3a648e980f64102472cd1f088a30ba46dcc2d088a340a44ed0610cce2f5410a928490e30bfc45a47d98fb22f6212fc21b04bd2106042819d02fd208e06f819513cd0a76121823f0539208601880e10f4920260e68f6713f11c1e0a8853f1efe01c20a2c4ed028918762d7870b0e0d174e43a88791e9625ba2d6c68d1f9916ae0b491ea85a3035c9b080c084bf1ab485683e101a20b44131825f19f200b40a090768a531c74306870b0e99148e2048489248d13be3848f610e9e24d41cb4435a5aa1a0c38e861317660e2c7b043db90a6201c0928949227e13f218ac5a7063a0c5497685c4875f0e0477940b1884200e4985863b1045026e87785830b02187415480b116ba27f459c872d0396051c57f84ef086a2e2c04d833d06860d141a3807f172a0f6c294852b0a5a106420a84e5075e2e5c2918b930bfe1d04460880912922a02291c6a703531a0c367409b8552072c57f8253086a2e2c17f81470e5a27f4771872306621c1411b852b07be33e4066904b0382070c0b9809b011e2a041b68359103e20847a5876f0fee1f5c46d81a91f562e5c7378ab31f82390405382d507662c6c9dc8b9289df03240ea81be886b072c57f81470e5a047c2c584e9086a2e541d78b970ebe1c3434485231dc63c5438383431e1613bc0f181e91dd2175471f939d293d148e3968705060e4ffc7858330886b051c39683470e163b8c39183310e0a08ec11a85d30a550ebe1b7853b0eda235442b8ced09f9069e29d9384816708d49b440b18c3a02c42c1858b1d7a1cac0e58ae301660bfc129855b075e0d644108877034e18e496843af86da297a0d3c1cb15c60bfc4d3811f0b160d644108f4b0fae236c8978b4114be0ebc0e18125034d0ebe3af81470396412c0dd83b7032233e427890e51dc61c249ff40b382f2297a058c72b0c3a16042c586ad07ca0ebc1ee83e1086a2d8434d80b3161e12b43388523154e289c57682530b562d9c05885f10bea1b04776912e8163289c576872b0d5a4dcc3f88c29161e156c10c821300fe03240ea81bf02820ca4016839301620da45318e890af6192c5e38ba1033e2ed22d5c581154e289c576872b0d5a4dcc1f087f107ba30a45878671095a107c4d989b7070a4aec5b288e50b5622a436085f50bfe2d548f78fe88b57107c3ad8871108222749b686e10b5616b42ae9453010a2f440bd939091cb1d6c36388a910e222743708bdf17ba0d4c2ae452387ca1a6c16a8671095a160436388a91082148c9b640b38c3a0f942c0843516c20ebc1f083dd0d5a272439593730fe201fc1a182130be20ccc2fa82450482184467c830501662d545768aa7115f0b544ea47f1a97e39ec0668cf8886b0ebc1f083dd0e561ab49b98483086a3edc4e480cd0fe201fa21ac483075e0f841ee872b0d5a4dcc21a84c900fe04eca5f81d10c2f412c67c44c9899243fa291c0a714c5123673091d88907084c30b8ba4886b0ebc1f083dd0e561ab49b98483091a10d467c852324ce1f66a5f8bf68a470f9458785f50c26182c5b28f2b16a90ebe1f2872b0d5a4dcc62c90ad2a3e08ec1d785230c1618545aa948f161e107c3ec843119f222bc95894bf1a0922be24284c91cf601fa3ecd48f161e19dc2fa951f09361244064849d00fe452c1d983b10fe1148e62c86ad215a08eca8f872b26e6148c21489c90922105c03f813b0ab652fc0e88cf9060a0edc0dd45238b160f945878c590d5a42b411d85f52a3e548c395937309d2148c0648829092210c467c94bf00fe183c30c87d89053105c27145238936124c5ea84170282260427143af8d5a548c62c858b07ca1cac9b9855b09ca148c24d8493184a0ebc214841702822c3c0dc88292495148e2c583e50d5a1cac9b9870509ca3164856823b0192148c2488429161e20a45b084ad297e01fc30c84192a2215dc70f48298bea184c30587d9aa223cd45aa45238192316435690ad04761cac9b98417297e01fa1f2c72b0d5a4dcc4144145a0da3c3c11d821907ca1cac35693731aea148ca26814502c62f546e1849a8c3b160c2c0861d0e561f6435693730ffe2b2c414cf0f07ca051c10c951f188614aa3ffc72b0ff31ab49b990ed1bba086c79183e1059a034494289c5092e098c5f487f199f252fa3ecc5830b163af44d38ac10fab051c6ee821b0d5e41dc1f18cf90196507230ecad116ba27f45188b38835b1ffc39f406b8d121c3417f89b925762a9ca54825106d6298c092861d169615c4587806b0ff2203c97f8e4712920b4c0f6833d1f9a17541cd84130c4a06ae0ea81d100fd01ae5538a630d1252a417f870d04a20dac092861d169615c458780a70ade2d3c3eb884710b606ac0d6806b02e6431c272858f09f918760bc84e926360d64587881d10423f9c42b87d7169e13f42c781a688970b5497143638eb6526213ec363007a112c13e837f006e00c401a8033068e1c8418286eb23020cd47448cc91846330c232857e8b8305cc77b427d86c6112c1b4827d0b821f5447887d9201e187446a47d98cea19bc4b6927b12e51f561b1844b04fa17041b493a10d4917061b48031006a00cc4e8891312fa0bfc2e081ab0faa)) (q (ReplayFast.packedGroup 6 0x428c20c89bb133a139c1ed84fd171a2dcc73e8859201a14a43128fd90ade0d644228b1d170615440b98e7502da058c39192c1167526765a88b45201a3f642b78b0d1d0a029c05e8c2c930310d4543496f886a2a1c4b682ff09de0da421a92bb0e12049437d85f513be2ada4b6c435130125ae2b7856692c3216c84e492b85a64462494caa91207160455348f38b2634ea462d53b15d905c60e88170901f03bc03f4789a09606423bfcd4f1bd2164c6f345e78b92451a2e6c0ed01de0e6a1a6c04b009a0cc2031ca19038206ec076807e803f1dfc2c585e712521c7c2778369086a1c24031801f1cb217341a68789118a12b447984d9101e07d41dd8d8a901f007c3c4880e91e71c7c72c82ff04a23f444798e4d02e60d6473e892b14f923ce2c585771db229f2462c7890e3e007c1a685cd12521dfc2f3843514a607d44628fd114ad23162c584d9149e129c6c8480fa1de29f23c4c71f003e0d3449485cd0efe179c95d8709024a1e2405384ad118a1d3c851896a8faf0944406880f0fee1f5c97f8961213d2316053816712d50d3695d8205228e0d347b047898e121c7c2f3892922a226c400f8c771631173627783690efe179c21a806305fe24a4384801f0b9a04943c488c5162d1e2638484ef06d21c7c031877f0bce10d4494801f0b9a1e643c48b8c8b9b0bfc128871f14aa29dc33f81f51256420c4828e7d111a299c1ac884702e645cc7268a5a803f1dfc2c585e70e3e4aec384875f0d1240342e689730aee13b483483470df616d42a48625258e007c4b640638efe179c494871f09de0e043848063147e23cc48189c11489240e0fa9083111a211c8b98a411fa22932031c1250efe018c2f3892909de0e0421a92bb0e1241a437d90a3228e240c3cc80a715f612b44b5cc2d24de340a481cc7715b5018e38f84ef07021c2434485cd12e641a41a386fb0a92018c4df477f8bce1c7c277838125761c243bf94c715b225ac4e0477fa98e1dfa35ec0a70ce6094420f932b02f221d443c88450fee3d2c22692ff0d7a25ba3bfc9290bce1c7c2778369086a4aec384877f120626744e08a5105fe094438f870914d639640fa892b077639f43178359067a05cc7b08e4d228e13643c18d8a933b294495d87090aee299480684e914d639640fa83bb11fa3634296899c8eff179c494871f09de0da4384877f0aee40344dd8b691621231646289de8eff179c21a92bb0e121dfa4e0c6890b9a25cc83483470df615244dfc62512d9179e34784ef07024aec384875f20d20d1c37d81471dc6151c2a48a8306620c24183804d04762e9c4b6807f0436179c30681d50cd22f6413493c122d926f6026823b00fd26c685181670e9d25b603f81d50e3e051c5ec8c3b0e452586169941492534aec4949151144924a638492bb09de0e04494890f298e41a429686fb0bea258438f8369136221643b78e4512d926c60928709257613bc1c08929121e531c834852d0df617d44b0871f06d226c44b6c96d1fb226ec8778aa893630eec281496194362a54092896109fa140c27483bb15263f64547496190b21dbc7228a8f1fb22a4c2c18a91153924a62778381257624a48a88a9c92534034344871f0b9a13bc95d87090ebe26c47ec9069068e1bec2a485290c4a26f42da938b08b6119449490ef144924a61a3871f06d226ec494807f12c2051c39149bd8e0a146419a49bb85fe13a40bc932907b526c6806868925761c243af89b109da16d4a17938a9363531c2bb49af9be24ed46fc49a98e3a3d824d0c4e7267e2efa4cfc10d02ce3f3c38e94ca933b08148a3834d0ea51b968b983bb0dc926560d883989323131c260807e92fb12b424f8a5a8f0729bc52884a114b118be82f8f951c8113be38486fb0f061c243be864d1d2a10d412284ef0c5e1c749b9897c89df1e0c95d843509de263e03b807d05f526362878706931334b469d86bf1a81261e0d7856a930306b4580427784ee217a497c5910b1e3882277ce95086a1c248348721068e1bec80084ef009624ba4bec34709dd25de8c0820505ca0b2a4b9c3470a5124ae33c8fac8eff3b341a386fb125647bc3bf496da576414c54f49279d7a249a4b3c1630e45258e8e291c70321257603e80790aa1249e3fe8b6c8fdb07743f644358d0610d438490690e420d1c37d8fb312ba1c8c025892692bb10641a38f2f1f3203ec557816d066201344ad4959824a337a4a3c17913d251ca498c6a70a3d24be1988a0b047618ba495cecd028e429419849278e420d1c80087090df641a421a8fb3124a3e645ec872305f204ec01f492583a207544ad49219b06376418d8ce6923f342c8518e269227215c84e490fa1de2ac2486c4c50b4922562fb8f308a131c5444a887d20ce177c284873892170ddc54e48f983423102186c30d030e0d8247acab717922a7a0d6c3811d2a0e0447a81ac89df13bc1ca42658d361e720d6ca271ce63b4c47c81ad16de29a409283811c7209949808b7a920b13a420f83bb210623f4446858d108e111a0d6c4e9035923f61dd8fdf210506b647c83811da6422471c8265040605cc47e89051f7e1d6c980891f29ee026c33c81f50b4e1c4c2fc9403035a2214446882d10b63eba482cb8f29ee4c0453e8377024a33ac0e5854e91fb3b4c1c083af260223f458c8a7d06ee0494053907c91fb07d44cc8e5b14ad) (q (ReplayFast.packedGroup 6 0xac61588443187236f2639ccd9032634b2632ceab1a913146628819c98b70afc1984c51a056445a627c433085215d2477c46b221a10a420888ef074a1242197c655065d31162358025085e40f261fc30703d2430a61ecc3d1a8d306e60d8c72987b31440cf8cd693d7459c18689ea98730adc6cd4c3584b2369a618c259116d30ae60b831d063235ba613c19f12f92e2603e8b88984b01dc0398554971301e42aa4b7987ea100c6e44a7794ee11aa4a7c2951d3d08b65bc8b891ade08b46d9488b986a32bc0ca8c2a833b222c4a7819d186232aa407c245101d290e538836f14850ac6158844298472da41984a7f8c9a503253aca7f14ea32e25e0c8b3178129fe62d81a3034230aa53ad2fb187d293e35c8a7492fb1ae43c1897d094e293a53aca7514fd308620583ec9837067c60d4c198b4e16a45c5420383ca080a24acbd50929305e6b88daf0636334a5f7c65326e12f7e0a98f38977f2f7c5df8ce9063636125efcbbf06320c5c6624bdd8f5e48525e8ccd51b620c6c6b94bc98cde45c494a4bc782b23cda5dfcd7d19ba0c746ed4bb58d124afa5d3c033006e00c46134afb95f62e9a5a8c6b90c562d425d7cbd509212d465c48b511b662de65c48b7895f7039457d4ba795f603a40708c3c94ef105453b4ba581ce010c0a6920d240d2e86289810500ad2ac60728ab094cf299c5584b8d829a503c0e24a6781d2299a5c4c231045208bc2908d7e96f72dec6e283f31b912dee1ff83f91b812de62908b7893ff04148f14521843e14844ff4b79845608cc6bb4b69809a08dc03f497f928e25fa549ca9317092d4630386030bfa2e22407c049101d24b66968c55125a371a58ec04d00fd2c6658c8e2507f2385a58cc40307ea387258bc0d701c63222588cc8d21a63152586cc8d2352372a57dcafb01be039c6274afb9872038c6a24adb97aa3a02548ca9118f6035c61c4ad9809203ac03f4ab1a16a42c46444a938bf62de2548c0df01b23062547c4190aad28163378a04950710748c74a77995a138a536d0b71f55299e06d8c7c94cb11748d74407809e101c03f4a5b82a6071252cc0db01c2305a44dc0c30f66226a529c04717dd29466838cbb0b3a340a520c0f709c51a3634687578e16398a2e5c75705d6172a51fc58114d128e602180330f2a1ef42a88505113d284e205851b02c6155a379c6ff0de60cd2506c16d23d5282e3de91a0941314ac1a18dac940f010c0748fec940311ec8d4911b13250a3e07187950f461ecc3d791d9093e02aa083c107222902e614780b893ff27fc500823104463682500c9ff1b32089c6d949ff844a08cc1178d9c93fb368c1118db493ef0c6418e8d7a93eb058c6d649f384664e224f8c51121d212641ec49eba09a00b24f2c5fb0895222e4a781a3111527861c2928c93bf377494b901913b700ac95f49d585fe0dac4ea917b1f2d06760cd819d1841253e4a78a0693a306540c98c2c8013120400449cd87ea11e400449c7991a11ec6e549c588fe11e464f49c3845608bc6bc426584a609924e0c40f09c526ee0da8c3b059125be2a5896e93630644a8b802c8be317c484b49a98e1634aa2f8c3dd043201fc2f8824706652686338887f108a111ca3886c0917305ac07d88b8933b354462548338092370a1eac3a1105620cc87a83d483fb07940fe4981820a1004a7b870692d308cc019815521e1251e0ab815b02ba32ca161c287052a0b0a3ebc0f7081e47b226ec0fd0d9a105c26e45c983c63b0402684130b923ae41428ba72379190608091848b8705b42a844ef8eb24fba21ad09d203641221edc079284d079e17f81250c825452035c5af0baa4e2c01381e7217d007e82984ef07020da495d870907b6170c092806b003e10d43eb8a9d15ba19cc3cc80a715fa1a24806856f15f2426c25690948faf10d400f806b0b8604941ed834709de0e041b492bb153a2b745788799014e1d6c20f8afd20fa403429481730aee2bfc2d48969157a516c2c38ae2886b48f44ce401f89de0e04035801f15d901ae384899d1fce0bfc3ae85c3024a0f6c1a3801f257601ac5538a9f09ce19c421a890f0b4e0eec4d085010e2221647b0876f1d2d10d627387091fce2a7c3ae900d0a5215bc5598aa9262621cc995406b8e1226747f382ff0b860f6c1a384ef06d210d4128806b13522604344900d0a5215bc3eb8b13163616a438b89468faf0bfc3ae81250d7a1f5c5b895150b521c5c0f689ba9303047c3848fe7024a1d7c4c08b190d7a2dbc2b78d0a9353139c17f81250f32277c4d885f513522c6a035c709133a3f9c2e1801f00d626fe5aa8799161d26ee2ea83b31341170e2e1899c9363169c17f875d0e2e4bb444a45c389de0e0452692bb144a0bfc3ae87091fce0f6c1a3801f0ce609442e1856f0e12295c531948714d2107c4d88a810e3a14a43a78f6114fa14b42fa8f34936316a434b9356925707d47e08f912105170e12882ff0eba1c247f383db003e13bc1b4877b201a195452b8a6314fa0eec27385a71c822214447882d0ff61c5c1398fc1150224ac2e1499f9322168a4ced069068e1c84800801f0aa2058c0b6843500f23a1495d8bd906620bec15f8e7a9303428c4cf496f8a9a30ec77243db886a4aec1ed8ab692db258437343db92da0944384843512de260409282ff068e007c2778369257641a439086fb0a5a) (ReplayFast.packedGroup 6 0x7ea252c4311305095e12b9404885f037c38143278d2e257a158c32713d90a6e8d88d8c80d349ac295402f805e05bc034802f056201242a38a6101e20a6a158c02f071a368a14dc749193d06e60df92cf021e00b208cc1471a4501a693b8559082a327a017d0a3085e01a40c28119005e36c4017811900d2141463e8d691a1634fc64f857519ca040c93b81c502c61f6ca288d22805f06e401786b9082a290422b87ed21f909f60238f3883730464217802f00d2061435c81b91b621ae4034802f023212940dcc41521fa15640b681b8823310bc0178069030a1ae42a385490e3e1964079827d0366023408c8ad9234e474c3d6829b05160ac465e8d8b25ce26f41659198856335b424488bf0dfa14aa13ec659005e10bc034818501e615242a3872f04fa32f44de82b11c46342c6f58dd51a7e32946938155045e2ec43db8813068109f632c802f00d215242a3872f0d723b0c5208d6d08c611d450c81c1234a146c10f925b09623ad413e87251a1637ac6ea8ca51c36193c7084659805e19643b885470a922b646de8c9e8ee301a432c84a598fa299c6b48ce10fb61ecc0288e231a1637ac6ea8ce50ee200cc11784a51e7119662a3802f0d72290422b90fd0cb21fb624591a71826304466a47719a7e42cc6524725808e010464e464f82aa036c51b442f8c9e1d7c017801f23820e6c0b68559070a1054208902b1d464264973842f0d1e19a20dccdc10371196603493448aeb03940738dcc849302340758ad92332469c75482c7049112c632c8663093500be851802e8577501c3b8402f80d20aec0178fd109621fb44458e5f14e512c601784b10192012415d88ef00d206142a3854900fe007c6de857489630aec01784750a0a124c28d8d5c805f0aec034818514ee221c4be802f1a7649dc0b68c2a805f470423584110ab231140b6816301a6222c3928a731ad2388c6f58dd518de34fc69184b1045e00ba4bec2bb00d232fc4be4dbd8482337a65fc5490a8e29dc15d806908d60e6c0d987ad00c529de15d806912fa0aec034843d1c4632946378d2b2a59221e15d86b9201a007c443497d9c4634ac4be4887a766327a15dc0690d72105415d8a19073605b407d855900fe31ec38f88870366033424487ad0a5629dc3778705188619543a689bd048207aa443c06905761ae41cd80fb18f610f423a8d2b197d1eb638f88870e9a18941d48dbc85771ae46e2852109b210f452c8d3f1ad2342c6f58c6f23f61eb415d4dc9a04a47bc2954dc5882a370e07d84e09b67104490e406980d206c41cd41f9a77a3682034c06927e207e4572839a83f301a472886b927e213640c4917503f21ae426c8c270fdb05b493b8c9e83f33994333865327ba13b42a38549122252a465a8387054207e473c807e80d345d43f691c100d2023c7548cde80d31fb48e08db31b8605b42ac806900fa34226e1c7ed1b6606fc6e0c13d0a3652dc2ac4dbd865a14aa6d9c6b90fda36cc80693b31ff6327a6d9d1750a0a36cc23a839b035e35726d9c7ed0d723fec1cd8db182da49dc65e47ed9b621fb45ec81af08ea45d42828d5d98de342c6528d23091a227a443c71f0dde38c429547ed9aba007c6d985490a8e1cbc8ba8bd903aa32f44de87ed239e221a588d105162136ce35c8f731fd514860788fea845b14841164db186b63b8a6d7c76520b5338652d81c502b23382000c00123090306060889e9b57227c3de87db14b503063df87c31eca1ee49e382d50181368e0a381be9b4329cc52f858314d1339e7098ce71b8d36760728d9a91df4c0c87d865111dd366e1178bc696f32de43f14d99a1ae4ef26c8cdcf1b1f11e46e54cdf9a16337c6f54d8d99aa3a8a6c5c4292445361619889bd0df5360e55682d5159d32fe65f8ca4910f388c6858ca51c36375469180db139916fe44385be9aff298c534858714bd273e5aa89cf16f935f63268655059535ee67c93a48b5b29cc51f8a6283f707ec2d64d7780663e226bac66d0ce6243a458c02303d222c26b9cd6918de065469f4d71883238ba639cc731a9127164e2953e9adf0db457b4d6d882a167487e4d1f9632328470b8d1f1b9e036c0044d2781ba03a46464ab183f22ac2656c415195933b607080e31b9d2c5e0708b16888311046aa4cc599da3192654cd2713a233146584a91985e067c6544a5994b22a426a8c41f0071068e0d181a11859351e2cb84d89a8b054c0a68ca89a830ffc1fc8e0a99cb054c0ac8ce49a771ae426c85749a5734fc685819918dd30ae35c84d9184d305e6158c169a0731c46b5819f1a1933b6659819f195533a6674839699d7067c62a4ce9a9560e6a635cd6518d6067c6814c279ad231bc7118c271a15339e35f8e0e99bf0c6c6ca4cdd8d7e329a66bc193034234da66ac693051619a2668c7ad0b6517762ee8dd6997b15e464f4c2b9856334418b8cbc94b3039452c4cd38332066c62e4cc98d260a8a662c19f186d330e6928d110d7e347a2eecd9f0bba372a558c69304b20a82533cab114cd1fb61588d951bd636ac3f68d228aeb15d464f4cbfa1a631ba65cc0f5007d32ce62a8c710d7e31aa657c97d149e3892655ccab19b132b647485569957343435f8d02993f388c6ea86bf1c513226614838685270a4c9744c7da7a635a263dc41509c531de00f857e987303bc01f488b911635a2221c61b00fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3612158c007045a05b453b927684931944331846c80173724005422d800e2f644be927680171ddc3bc838500161752105c4ed0aed07160448886818303c463d409f99d63362017c56b08723262006ccbb1a9e0c6c6a1400ba03e4cea003c007001600bc20a855902de48141cd400b801a001c01791c1013e32cc060804b0a3214740b18e8914264f142ac8cab00fa15dc2bf8fe9001606bc0d989871a12262432d81990bde32ba005ccab196600c46328afb198a054c0058fbe813f435c04f8576818300bc66180430a0a32cc2bf8777018248141c6807d07e210441c2822d1fd208148518cab0296227c3e187bd1042443c5e840c19966330c2828c6515f629748ba8cab0c8202be3de87db0c7d002e2c88dcf00163892006c147198602bc01780072382030463292050816428c0908385001904868d3922b038100362828cc31956227c3e1814b00660fc41c68465008615e40068a290dd21ca40d883c116a2347c69387a4818300bc0218505029a428c6558033113e1f0c3de87db188a03946088e250b220732057c007005e32cc661843d0a0a0304902840b08220cbc23980af22ea06c46558b17138a227c68f81c50f861afc3dc91d9191902be877802f131228a465e875f0ef2428c3348cab085202ba060ccb3198614146328afb14ba05348ba8cab198a02b65d8863e801b14ac2768578800f00bc35c85470e3e1524003800d193603ec6e2924b071a116c00f874d094a15e43558d931c9a234403f8ab1221500360178c77005e001c0068519015902be0cc8da0815b007c0d78ea6801b0034003871f0a561bbc1c6874c801b330c0178007001a428c65585490a8e1414027814b008600cc0568dcf1bae323423f8d270806227c3e187b90f4a476410f91a5196502b60a58043087a00cc05680db0182227c65987c31822119c71240ad99ba3282006c01f036228a42bc40078a921c7c2a3802f0d72141400385190a360034632824921461ae46328c9b087a116c0568a591ab61ac46208cbb1ad635246b18d5f190208c4240820b07aa04845ee40ad98ca20cc10f86b90a4211d46ad86b1188232ec6b58d491ac6357c07083d5015a1ebc0aa81211a9e02bc11f8e6a849331ec26c80f1096215fc384832b1ec1082e023879f00be20c441d8248815b011c51b400d8d7200bc00680070a361c7c0568c7b09b203c425882b11ec215fa0e2cc711c3a384c65389930106446c06140ad8d72151c017800d1936428c22d8ba7087a001c28d8549015a336462a8dcb1b8e2dec0a9819f01be011c5888521106611d410f90d0815b428c22d8ba70a3615240568c711a1a38747098153033e011c1f99461043e0b5c16d883310be329a056c0e508b6428c5d3843d0a3614146a08231038a02b410580470f2a1e7c41a8831049209f6633819f19f509261d090f507ad082e67f819f18d1071628c815319ca2eec0e240ad8462039413e851b0a321cbc60180ad038b1d1c19540ad81ca366c6f2400d800e146c017871f214615242a38505001a15dc2bf876305623d8204fc0b7012638d2005cb190015003658c8cab02a600cc21e800d08ca1164673809f1b9e36446eb8dcb01ce16441ea9326813f10f4072809f1c4a38742c884792041027e21e8b1904621afc6038e17008e43441d087950f3e11d44e288351062092456c83d7271a08fc11c87d2801b2c646558153006632cc57d8cc5001a002c6e78d910b222de2006ce251c3a1644425400b84621afc13e8e16800f00bc85185470d7214140038c651a1e326c617845b0d62010c6208cbb1ad635246af814b113e08c40708914800f2fb401786b9185e117c22d87570a8e326c85185490a0a2a44003814d0086336462a8dd71b8e227c06f83ff0f86027c51c8d79044e3afc6cf400788be116c3ab85472146152428280e5029a10f435c8c9b000e31c4686819f0389001e072814d00861ae464d845b174e10f41188c2b18f230b467d83ff0f421e7c3ca87ef1eca20c43de8133000e002c00680ad21b20ef413582d5199a17dc75c820b199d31e60a68043113e067c3e1921118cd30be63d80f1037d30ae072814d0d72326c21e845b185607146164c2b846203940a6889f14721ef41ff87db1c5a319a548d0a31a8a30bc68880df21461ae46928a91046230ac3f08e2c985700c43dc8a531a3630ac26c852308ea476463c4c2b8f6200c421e845b0156345c002921097db428c6558033198605340218505113e1f0c3de8bed185631166e78dd701ce100c3ca809f044e35e46cf8299230130ae5f68cc30a0a428c655889f0f7a1f6c0a68afb198a071c609c5911b9d2fb66618505005e428c655889f0f7a1f6c3e18033029a03945f68cc300863044712846723a606fa233c46508ce1d5c709920d045e08a46f68d970532408a608c2310d7e294c3d28e1707fe339c23291ee97db05346598cc51c5907160e28bb18fb61f743de8f65237604ca53bc02f14db007c533d3f70af12976632850513120654661814d020a3e3409949ed820a46124c1c4a714b925fe6688e2c92fb05bc1cd497589da39724afccf9066924ce06c81c6910f039c49947ed82a625fa3d6c75b274d1dd633a8a6c8ee3037c5f644c98d4e1322392c14d0269112e339844a8e0701043ba46fd8686415232cc68327c5193e353948e8aeb1c7c4ba41fb8c4a) (ReplayFast.packedGroup 6 0x428c1cb8ce90e9a32241c3840b08220a5417089b114e600ac89086b714fe15849de40d381de06d462d80d2941b0d1c50645cd8b5a2b3c62f8c3d05661732547c1630aa128362e5839a88574b3c21546f582c6504437a48879b5a124c62c81b5110d1bd60b187f10e460f8462c45cb8a9e0d1c37a85ca9313084c8d945cb82da07544c488810b9627fc54784190c5234124ffc6a705da196ca4086d88b97172c2a7465b8ca6196c36745cb931207540b689ff036206bc58b816d0dae172c17b8dad23ba221a4ffc989003e07540b68a1912b62de24c4c9ff131210642e149ffa0a6153a4c4c54f141a2e0c0b68989071e27fc0d88493081615424ffc74d003e3a9c64f498993122dec2a949898a9e28344ff838f0e9a0bb40ea8b11218e16b45c18b19131127fe50682ed03aa0e544ff81b1035e1bf468449ff941a1d3400f872f05da07544ae8ea71a1206cc4e789fe962306c44ae8d08941b153c5888a0d16f706bc4944a0d8a9e170c2058a0d16223cf45bd4bb1803e2de25bdc927035e1d340c4818d14ee26c2588cb110a9e2de63a68ea70aca249a3a6c6ef0dee1d325a8c97900fd27fe6ff8d351bbe27fc6894b1996da05e457c4b178e8a10646c24b11803e153a57bc7630ca6196c21692f2956314ec5944aab869a257a411cd67104634f254cc225045e367a2e3c1e50b8d2a5617994348507103414189bc93b714eca6c49ab80f601cc270492f925e2a52035c9db00d523ce4798d28925f24bc4d54a95925e359a30fc6210c3e01fa549c40f20490e9e20783a6952302140448c1c94ff49443348c3f005929de1838a2c840329fc8eb820094bb104c4de4a5986621c8451689bd0de21d42525c2af04460b72414c0fd0d9a20a2509c51f218e124c35684f323f244c24d5c58d1ac9208e690882318d919063b18433186219024c3c987142626aa523c3472461290e28583f70a7d28e600f8fbe946f3dac85949c58cc62712509c37b130d282e505837d06ea2a52505caab06e22bda4e7ca431ade0dec52149c5872e0d1c7df49ab86f228724c3caab06ee29c2494c7212451226617f845085b7273c0fa8928853b0b6c545420185e61a1c44c82a3053a0964100497d94960dac51141a19ad206846854915a8ba291a488c6e9245923bea2e83771531237e33786731445229e545837914490d2607e924d05f61be411b8348913703dc86b48878e421c8a438c21b0661217e67c91649097036444d482194161f6a3e9c40f08120ec23bac6cd07391ca61a2834300fd1c962d3875d05fe4bb472046d38eba21c2358c52f1bf51aae3b18433186a1902269cdfb0b1e354a266c4d3099a01fa331cd690b1e389a328c2310f49192e3b18f2c8c831a1c78946178ca6196c36a4093a34e02ec9378093092d173660d8c7e8b5f2c540538aac8a3b1a8c25894e68a332e1c3ba8b7c8993106420a86d289371a9c24d44b18832105436b44a5828e0844198447386860e6a233c65f175638d2176c049009e124a08cc219005900fe0e59151007e04642a4854707160b9e1a68bf684930b9c176807e807f007c08c803f1222092201fc00716e604641c7838b0a921c7c2a3800706d214b49678c29007e4b3c2748b9b156e3fbc46a885709f60ecc25281470857185c19a403f8232151c2a4838f259e30ec01f43d78d0a4f421eac4c90ca63e8a1decfab0cea278c46b432fa10e3eac48742db944a295c7ce8a7c85872354405951483f324945ec41198a92151c5ec838d03aa051c77186f11b09002e3a4839a800f001c00586b907160e3c4d581190b5e16c435c8bcd272e30142c88a9282331ae44d58bf28133094c325403f828e5252005c119007e001c1c7801f0016397c7df400b8232007c35c8007070a0b6c3af877903f2262c15e80990aee002c2b09443114d026608c801f03f2001c3bc875f0d720e1416d82bd0132262c024842b11f5002e2bb80070d72046400f838505b60b9420c92771ae249cc0b18729001505260248c388233001c1c7838b007e05242bf85051ad237ac7118e5f01ce05640e687db0f7a1c9408c4149829210a4003838f007e1ae47c092cf1e4a033405a88ef0af21d8c770824905b60b0c76642db931e0f6c2ac42498a8e15246444149800e0e3c01f8149052609240b48e89024e06ea124c57f184d07e6003838f1b450526003838b071e052487785cd03f206d462d93ca83f3299c51481bb1b423a2463e4149807e05242088007071e06f4a55847308d609242bc842d129e07e20a4c007071e06fc003804b02c630a40a493f703f3063c1c34149800e45441c781bd29563a242bc81f8815b19bc91f9294807f1ae4003841511be440c1c7803f015a007c2ac80790ebe10a41de40ad807e001c16d94ab0d7210541c79103087a14141978079029205a41ea93bd1a46342c6378d6901be02b21eac6b92206237c21485790ec60ef607e81bf091603444a782fa865f001c20a803f071603f4611403f800e058c20a80fd0ab2058c5b4804b0a3a0e2c764803e85b70b6c003838f03750b6e744800702c6012c501823d05b60e2c66f42db8d72001c20a88df071e440c214845f05b61d7c1c2801f0ab20f6c15e81bc85b71ae4003841511be39342bc40078cae001a158c31b1af108b66ab82af0566321a003c22d000e05b493b82b10e8a1d2420c81af03aa)) (q (ReplayFast.packedGroup 6 0x2762039c1d9079e01cc09d93ca879f1a8c395937309060f3a254c1d928920dd459f8b0908ef19ec50c43cfa0222fac2d24255a1de01b4298851516c22d9c57689b3136e2cb45ae8c1506ea09544218b6484ab16a43ac866f0bf61c4c94a8a0511ae235444b887f10fa4d9c2ef86c126b61ce411183cf095211dc0ae87a111121fbc1298255041114562988515172e2d045cd87d320162e7228ac06d0a6222ac4218b9916762e4c1e887171602139c9f9853311ae235444b886110fa3b5c28a92dd040e04bc19e8330915722ac5718aff1086402c58148ab908613be45587170b5219bc27748ab86ea19bc50c8b94909f0bfc5e044ef89ce13ba3e9c84300d90fbe61083ef1c560fb450787d30b49210e0ec8e9117b24b3c46e854d0a963222298c06d0a62210c7de8b6116ce2bb45968b4b0cde1a641ba817908421db446b88cf10fe21bc2ae86e113c622249fa8aca90872d845b38aed165a1cac33783750ed6235440588d710fe21144dc82ff024a2524191833d03da005c5878fb1192e1c1488f40178d3219bc2508ef512723bc43608b550766005c55345318a6201b240ad295173116be467886f11aa1d6427593188a6314c42d781d916822c144138b9b173a0d9438a894516ee14cc34c82ff0c12207442188ab102a4fe41ac8ad7049618ec7a4481582e645bc0dd8b211d12107433884a1089a0654528460990ae4c3a188c87d0cda17fc18888b48a6316bc2988b010a6b2c0c1bd8a468a6316bc1ba8acf0a6241ac5cc93f320364c3a298c375252a235440588570d3219bc2eb82ff0d4a2be42db84e7024a2524a8a930f057608ac50885310a6a3b141a084a9102a2f244278608962b46646544af986ea4a5446a880b0d4a0bfc42b86990cde139c092907f1292545498782bb045628445c785310a6a16ec76284a917912b3e59d8b3f148f19bc50cc4e7024a14cc15d49d9824a3d8a313d3fb15810ef62d383bc8b970e5c644839a8b5f1c740ec83471d222f641a6838705e20bbc600874f0ea61bc430c8333297e2da2238d3b9119a193a1bec2d5140901b6877806c82eb1ab4970406d94e605d40d68b870c4e2ab433e806d169e05d42e585af16da13ac80788d70ede161c59984712a0a0df45c18aad1f0e17d47988b7d24f63efa238cb6d170e2ab433e900f119e21bc2c38b3309d605cc00a864906fa291c5c1437d88522e1c556867d201e235c3fb837d16f64b147e080a116fa1a2c2bc8471130f0ecc80e45af970e0df47df908711ae1fdc0c789d918a616bc1978b828b5f1d941828f450e422b3c30e827316f901b603685cb065e3efa151c68704b63a2c73882f306fe2864151406d82ea06b40ba89870af6289c2d78b83124e2dec0364987835a063c5c18b15170e51ac4c38b331d162ab4778884511ae4a5257ac38106c21bc479f4ae587063922557c5792775291e2bc92b8943315ec57289c49417037471e90b286774b6419d49d38bfe3cc24ddc439086e26ea4e7d12d18a526ee888802c924b063c3ecca1911a11be66fe850f1a29189e5138175947205d22e3c6a7297641c41c28a952192171c325425f84be22722e6c2ff0acb1d74a48451989d6514a197c721068e1d3c3a9834d0de2189c49287d882eb2be45c38b4f02ea0cbc5bf417582ea172c5238fbe877317ec502417582ea3efa114c75909ce411c9f94175939e05d41148b4d17022bd45c9832f85fe4e5446a904884532e1c5a78af916fe0bfc9f4929482eb0d1c1a689bb02ea21c48768ddd0276186430d8b6b03aa324a0bacb4f139e172c1a38bd102ea08a42fa8b83065e2b3a114c1751376172c1a3834d0df244c41c3878706963a9c4e282130aca0754493807f02ef0f7462c41758b960d1c5e88b830b9a17d457c8acf0d362eec0bb817513a6275c5c38b7d0a3219bc95484e71dde0ed41dc8125045207bc16c8791057614d43cf45cd9376172c1a3834d0df244c43c38a2d06963a9c10c82131d1205042b2892718b22f541ee83e11a6601fc61480f724122abc2e649bb868e2f34876861913750cbe5c3869b1aea282c19788d71b0644ca5e6c9cf159e2e0c0b98bcc97a31c743859140979b2be45ddcb871763094c337889893770d34438821b027626ea2e5c5cb0a9d261e738898693a327447cd4bab86520b2247cc1a511f12dee1698ee71b052de66788d55032634da58cc4e7162f049415d4b1199e6352253fc14d0399172e82985ca941b15c495346b792ba1ada4b3c09f1a9106860d08e008e8710b460f46f5939201fa35bce850aa236b4a5b45cb8b964b3c50686b70e8610643a482450dea0bac309896717ed1bd635b8749141a1d0c00f86f50b96058c0dd8073072e09149678a7f28220bec1bf8295050e1c8c3f895270de63ad4a6b83b694ff172c0dd80d3037d221e2f48e8f29891bd635b86ed8832154235bc5cb0d6e0d1c39086f50dda1adc2e58887037a033450681bb02820d1c39086f502520e5c00f80b50e9a29fc53948878d6e172c1a387210dea221c58889288deb4b3c03c86f4910f1c841a386b70b96221c1db842b16233a144ae81b51b5a124a443c6b7068e4d3c742895d110d1ade1a386b694ff3a9c44546b7976228342e592cf003e1adc1798397070e234449346b78d6e249a069c09501a51ade50685cb259e007c3b188d1031206345d580d31cf6) (ReplayFast.packedGroup 6 0x7c1e481d91fe61ae423b8269295e0edc1e887790eee2dd458992c70a2909a60ec8ff3003e0f2405e875f28b632a48518e8902563f3c0b381bd0b4a009c01083db091612242428269073a2ef48484477803e0f240ec8ff320e60e1437483d108ed14565e28b6e88ef0764a19819d02563f3c00d80290fe10f4608490d7098d0f266128ffc875715bc2199355230e4174084864d0d22024c0ec93bc85db4ef48ba8d7280e743bc039801500da2b8c57682ed0ade4a7c8c38567201a0f2456e818915fa04ac67b42ed8b0e2bc213fc67305aa093413f4073a1de005403682ed00e60eac00f83d1165a2d945a59487128a4ddc092887310ae202c27e873512910f4623b89e106da0f440bc93770842159443c8f4b0eba0bfc1e7835904a22ae21e8cb7313961a0c7f294591e5e091c1e843ab85da007c2b781d90b62511ca2c407385da191400f8073165a2d945a58699128a05e49bb84210e26174c5ae83ab154d01ce0ec89e108ee1b6c3ae858700e61a2438689df0a2a2dc21b8c3710d791b6e9658b7480e72dd45b7807315510bb637182ed15962b3400f851f15a90bb637186db05da15cc91e8ef3201a0da423b942d04a61e140bc937710f23d2c9fd478596e62dbc554846f05fe04940fa867901423aca23bcb2d0f0a2cc2176c2530f421a841b6847702f254a41764477803e521c3ae8b7316962c4c5ba853308ee2dbc1b683cf03ce16a40f6865916e11e865968b31003e1e1628f8b3e8dc7007c2b781d90b620a447dd86e90de252fa36dc6450dc648f436d8acb15aa147c56646db8f0a15cc3d0923d02f250b48068d750fa605e412982ff128a4fe436d8715103e250c59647d395722e3c63a89a28f4348f42b98b7506da50b48068aa911da2dba3c2c3691de51b8e322801f0dc62b04565858715991b8ea66836d04a61d7417686710dc62cc45a58b7508ee2dbc3869073155250e47828ef085db0bb458746e382f21e12322c6b90b6117c62d394ec8b6315bc0ec801f0b42461ca3e42ed9612161c58940738bfe275200ac015200a01cc5828015200a0bb2263d44b11f21102176c01505da01b412ac7ff04a910fe6378e01034a342a176c01500da0bb425d87d300e6146403681d900da00543e982ed0982131c9678729073613141cb85b1097601cc56b83ef087d16c621987630b621ab42f842ed85da01cc3e98b67173a2ddc28fc71512890bb603681d9002a01b403987d305da169221fc75d04a62d9c5ce8b9716422e6c28f85a90d3e19c446388c110fe222442a86c1087e413a28fc8cb16cd0fbe5ce8b970bf62e6a176c2ed0eba2d9c1f78b9c85db10cc17686ad0e56404428f8491027605bc06683e110be1732313c1af1459083e7278da70e0a083a30ac6ad0e3a4dcc29a81d30bbf0f7430c8c588b9b331c45b45358e3a186c4c44519973a2ddc0bc8b6716421c54275851906ca17321bacb9b172e2c842d4867106c501ce00a900500e505de30a817680e700541ba807300d913be26281d90b4a0bb450a895b13fd12a632794e11f6e457c8d3890680e713140ec85a509520b9c5c480730c9e3e1c2058887259101ce17384c503b216945c4945f05da1a9c2be8db31186102c02992c900e63a3c1f5437580da0dd44218b010a6a2bb2039c72b068a1fc4a938e7b00e610c41d8437580da1f4c313875906ea2e4c2ef8b6086eb07641ba866f0c8a4a5427788d711aa2d7443f887d26b645ec97c464589de2d9231cc52d28dd09560ec92cf01a21ad412a89791cf6264428f462780da00543e983750eb20764114906b16c22e642738533079e18dc15d45f1929e0e1a277c75909de2e4c2efc515173116be1ba881516ea14c646782ff02f239f49fc425583b24b3ca2d9411076e043c44e42298e561fe41ba93f3119e39f41148acb05fe4fe40b9817904aa2d2a114d3f3119e39f446a88570cde1cac3fc837505fe14c422893f90c8a2b5438a82288a6305cc0bc82551cda2dd212ac1bb0276431c2798254877b1c5417f85af20910956356872b259e431c0de870509ea033406485f1005901ce06480cd0e560f841ee87f11af6084c03f401584aa220412a806d09520054036825500e62d9c5a0858716ed0056036825500e614c400a950915e100561ba85df02f200545658b2d16ca10841de8b550aca3c243138b0e8acb1b8436d86e30aca1572313c4cf22be2d742f9c713128900562c384eb02f20dd459f87150be61dac31c85cd002917ce0bc8375119e39f431345df80e60dd43b688cf1cfa0764566825305fe0d640b981bb037a3a2458a453180da0954173c1d9065e0d1c5ec854d0a960b9a039c4a900e511de1dd85f310b6413a15ac4830c2622ec78b4073856a2c143ae8b6710862e7403983ef8a2a2e5a15ac4a908ee0764421944900e62bfc1f7837b056a2bb21e8c34517d50ad62d48759157a2b8c56e869f083a0f4433d876b11ae225c4a588d31dae2a7415582b505e636ea23bc47709531aa40ec943b05d6516496781d908e60d141c38beb256911de23b884315960764a248b2d161e3c242d4807316b911de254884306ea0764a248ad508ee2afa254c84303b25124254807307de14c41ba867b083a139c784876b0b521b8c46b88d5119e2e5442288571cfa14cc98793f903324dd42268479178514c63ac8b1f163614562d483cf85fe))) (q (q (ReplayFast.packedGroup 6 0x15fc727820f06061d3491d862317590d8e10c86ad0bbe1c749b981b9060702442c5857f0212535c13f86631d0a366213fc6ef03aa170c3934219886602442c5856b0dde1bdc1a386fb2a4e1bb43a7419f972e139c38b819e84270d1c390818d0b1615fca6b929f0e0a549c5558627036a1adc26941b98d2606340c484330ec61ab475a82591b4e331c2af83e11362116c248419f960a1d7417f896c830f096c81a40bb81460e0400a40b5817602f4937829327be0094011807700ea1b5c35192c70c61024603680a3002a076400f8381075e4bc498080910792131a051c03d200a0132049c6a7234e3edc049406b8b521a7c1b1403d80da013400a803d00d638640dc406b80d62e6c5138abb0ce60eac79080a3124a2ddc0ec92cf15ae1a6c16a818707de02d419e839b07b6263c0cf849d09761b1459088a90fe650e20cfc5550b4902d65cd8ad707562aec1f78efb1722084c1cd839707b6263c05a8e2f18ae35340ca819f1a5e049c671421387de09345cd869b16ce2e7438a8343068a26442d2852d25121cfc46387f706ea09fc34580a1276d061e5138abb060a0764967872b297e061c2fa8efb1722184430783c900fd028e0358a27124a0764967848b11ba2f6405186eb0a9608dc4c5821d18c6124c01583ea807b01b400a804d00d600f20dcc1d9259e0862035c92503b21314035945f095215f201ec2b9002a01b402681d9259e0c14513803d0ffe1caca5f81870bea06e45658b6106f62a9c34d837c83730054513806d009a06e45cc8ab50e2a084c3b6403d802a01b40ec92cf007a086684780d11dce1ad444e82e51cf610c44c884968373013400a806d0372086215cc06d009a0ae427782f907a90ae60368015124a01340ec92cf060a3c84513848b11ba0d2c5ec86eb131e428c8bf898b16d24ef415c849312f6487c6b0857c8573165c176421797aa253a051c6ad0e3a4dcc2ef8305069614d437a86ad0e3a4dcc1828615069614d42be899e807b01b400a8925042e289c82488d710fe00f45b08acb16ca2d74553866f13c900f682488d710fe225c46a837b0eb213ac01e8ad515a62544568895520ce19bc9b392f90d2e17ec51d8301044608245e4853927f900f6275904911aa215c46b887f0fee1d6423a82b926260c0c180803d014641ac98740a38bf640ba01ec69f2092235c43f87f7119e0dec3ac8b99007a284455c866f049a0b54a1b827f089648dc36380a301c6100c211837085730dec5c98ab30cde4a4c13d943708962e2c0f68b1b0bea1a2c4c385d0842f1d645a58b7316ea2dc456686970bf60deca9e8a0511aa0b542848aa905fa0d7a0dcc1d9259e423c068870f2582085c0c581b907c22b6a10cc06d0cde013400a8a2705721c543b4821391aa21f40ec92cf0d5a0c1439594bf030e17d439d833d06660cd410982190bd205044c88bae830f1cac7908c59236604641ee8213030e050403141198e5631648d983e102310ae6356847505722b521b8c793232d0ae61a8869b0e5619bc55c837b2a7a0ae412682d5015a235c1c48eef0fee2094201943929fa5092026d0ef009a0dc4a858b4080d70764242404d802a01ac1b8804d00d90b2e8e98ebf17dd01361e8804d0b0e2a9c72588cf10de07642ad9487084215740b981bd0376469c74489d084c348d45aa42559c96544c54f404d87a207641308b2d04aa2a842758e4b119e21bc0268acf0d525104175945916120b2c97a832902e606ea026c305091601343c343d183b24142035c371002a01b408f875b0eca0764035848507a22cb45658aa7084219f4725824d11ae233c4a187ad29ea21bc3708b5d16aa15743518681274605cc04b81bc87a3161c5508e4b11aa215c1738e6d167d01ae0ec875b00d62cb45658b6106f61084337876b11ae233c3fb886f144e0f4413f88d30dc22f2c0ca855c80d7156c275858700d5137e46c8e4b201e19bca9a406b96760dec337900f11ae1fdc5678ac109be19bc1bd8765144e1c845508273203a2cd41d9868b0e1601aa26fcac109be2c24a1c8aa08a2b07b49bf44df83b20dfc748448586fe504a1b8c01506e224945bb4371802a01b4492837b13962d2c5138aa90cfa392c46a885709ce0dc4092848516e9130617186a92925122e1a3896f11b9121627e852d11b911de9578215051a137c16443d18b0e2a9a1d5c37715750dc650c8b7684d30ddc552425596820de4550419d96263de4554401580e640141348073002a01b412a819d15d909560ec8ff2833b2b740ce8a9d003e09545818abd049a0dc45809455024a0ddc169930f27c24bfa1b8c01f160650e409286090fe906760ec801f20e60e147f986e90de21c34456906303b23dbc0ed839707323f3c614834305e613042d2840b2646124c62c80cd23a6067445e819084d301cc8028073002a01b4134817903b2007c7f98371098a1a0c79785a50a5a0db427483ab090a4cac99c887287570bfc1d54371803e09a41b88b990a3e2d821b8c1d91fe6007c13483d108ee12141b8851f154d121628f8b0e88ef2ae41b88b1e87a305e41c2836d024a4c5a1d5cb1f289e2b52134c3ab04d21d740ec801f16962dcc5ba84c50b4a04941e790a317710eae2b7935503b2007c7f985a105da226c86b8c250b3d09a613483ab169509a600f83c903b23fcc134942d0b4202f417642698756) (ReplayFast.packedGroup 6 0x74048858b05e6418c0c3836503f20f5c2fa81b903f62d9c5768acb169614c482441fb86ca09e438a85370e7223043cb876d069106e625e8d1d023e162c32589310a9e544412e8641037206c4238828b217507e6048858b023e061c1b2906303f22d9c5878aed159619ec17f825308a205cc0bc946b169507e6048858b023e061c83182f303f602441b2821904d2162c2bd86a72092235446788d910fa39f43cd82790a6e38dc2fa925f093a165446281c305fe4fe40b981bb03f206f20fdc11f0b1610cc107857f0d55061e353876504b63adc151837f26660b3ca974099813210a400e80910b1608a4513818715e607ec5a58aed159605e41b682ff27f20956a88881d290e4ce20fdc3850b1654442a788c50eba0db417f8bf104f21c544704187944e08a400e809106ca418c0fd8219030e2e6c5cc8b73077a2c020c3c3650b16061c12a830f8a6e153c9e642558b5e2e720c3cb030a6e061a114c099003a3a2c1148385246508a6048858b2a22153c605822916c20c9c58042298122162c2a795111816303412a8b6716ca2bb451d812516ba341c8c6822884ab0d9412a83cf030d09565ce8c750cde139c15d4187960a19bc58c4099803a02440c3809904aa418c1878b4b16c22c3c5768acb06da0bfc0bc841f0ce2094c34d8565231d0c3ea9d836d070a162c13c85370a9e15dc6fd42798b022dd212ac0990d221d7c0c3811f003a02442c5854f2a220e1412a8b6513722d845878aed095a19c41b689531bee09e45ae425588662bcc12a836d17e20c9c187834b8eba0f3c58f43278eba0f3c5cc430f8b1612b46fb88e91f9e489213cc4330d5a19a412e82592256173212ac75f023e2c0456e8abd16061a6c25686710e2a1dcc4a9909d15fa2bfc42c885b0e1a268446486430c8e1cf4470872b067a0434187421798160f3a04cc187003a02442c5836520c6085c2bd8c0f04d209545a58b61161e2bb4565866f0d36026212ac2690b1615ec12a821884d3146458242558b1654ec2d78537077a389c5b98b13195a48ba10bc3650122162ca3581730312063410b8b6716c22bb45d88aca842f0d9410b8b05142e2e6c5908ad705fe12b4338869b27f2207c43f86c10bea04641f74217a0922354467887d1cfa085c17f93f915aa255c56985371c6e28ec2fa811915a1085e4c28b0115ba2c0c2568e37064e17d408c8afe830f096c5728e8b0122162c2bd837f030e38020cec6a708521d7c96a9071129e3ea20b0c37b04d101de1bb836d06f62a6a00ec0910b16047c0b08077003e067400e82171f52491417c902b155d085e0cf821716ce2d2c5538b0f04aa19f420f80a711ae1dbc42287f7089a113c24e83b30cca09e45aa42178122085c1a4c58116ed09e60fa8f31255a09e210bc36304a906760b0801f033e024403b819d042e0d245b38b4b154e2d8472588d7119e1fdc43f8e7d04fe2b2c7218aed05fe40ca1a4c01f0b022ddc1098aa8842f10a400f819f0122047c2c58387042e2d9c5538b611c96235c3fb887f04fe2b2c38789dd23021a2c5aa81f50af2365213fd29304f6112c28a8b54842f02442c0801f01222ddc5548b4b04270d8c725419d82c2007c0488077033a067c2c5857b1c010676048816100ee007c109819d070d084e5b38b4b154e2d84587866f04aa029c25688d7108a4db20cfc37b075506760488077003e05842c5857b033e160408492b70339067e2c5857b033e42648c68d2a833f15ec9ec8d7280ef058408f80910b161d8c219801f124a0e1c14f821704262bb45b38aa705fe094433e845102e651ac2b5935509ea13cc095819f20c201da10bc01f124a0e1c0498217097a12a210bc6a7003e10cc2c5946b042e130ca40893103623f1a10bc58b0866083c00f946b0afe535c084827f14e9084e00f8925070e02442c5821301a21ad4a61934f009e102410b89c91cf62d4210bd24b22060e62109c01f124a0a7c1c380910b161c841a38213042e01dc1a4807d131e1c8c0d7839886930d1c2c5834903aa07440d785c314b10d261a3858b07320f6c2a88349217901de10b8347069a10cc3b1856b0dde1c14a938787145a0d2c03b807d131e12e41cc81b31a12284a1a5c7211f96154476389bd097e4ac210bc347069a1ab42ef8535139206ac17d83988427007c492829f070e162c109946a84031c2c31183c0833f1bdc35685df26e627245308c510dee1bbc2e181ab0c361d420b0c01f144e047c8318161033e1a9c3438cef05e62a547d18f85003a2ecc314952f04021c8410b420185e60d3c1008a6112c60e3497e419f944e0d940b09063033e07ee5768b6716962b2c5b082530cde0bfc0bc8450833f0244513816120c6047c390834703f60d2c1a38721033e085a146c2b11b69085e1a68723035604ec2e541fb868e0d3439086ad0bbe14d40d58bd9072e172c1468287297e4a8437f8309042d067e0fd819e8697067c38586230d1a10443a8419f86ca30641a5819f252a0d8e48988d4869716045b943038cda16fa10cc581159907e68e98e891115058621981610d4e0bcc54a81f9041f0124027849a82c310cc51390630122162c10c818d06c61c841a3834d041e0c0c3788cf9060e1bec3a78fe11d0a257419881610e0a3e9c03f4303868e0d342c5834b145a189c0da85cb0d6e12e4497420f868e0d3439080910b16)) (q (ReplayFast.packedGroup 6 0x5bc2a840738a0e4e3a026c1f50cf20a0200ec7a5002f1f0c4fc4015802e0054026806d01763bcc00e807325e21a0c3be86f104ce07641cc930105f2131a026c015110200743fe8017002a024c8c3804c8127063c57a404d809a007400b8015003e162c2a7868301262ac456f812506da247c6838dfd0eee3a248c68109070a02d44114093802e007c2c5801d009a00542a78aed2a2204340498dfd070a2a9a049c75d161e10742c589bf0cfe39d41288093107e30245ae40918a9e02b200ac0910029029e07e8c250b49024600b801f014e013400e8091168e160c5944091802e029c026801d023e3b4c7a88187012205820c3cb2315be17cc5924091803e162c2a7818713563f3ca7b8090830f129c00f858b0a9e05e6a7b8e2082c3160c5a2411f814e00743fe410d835a0db457640a7a1de0434053804d002e007c5b2410d803a249403940a78e5e162c2a7804d002e00740538b271562043471084ad02c22c1a086c58b135613647e785710875029e397858b0a9e013400b810d02c2029a086c72f0b16153c00b801d02c21cbc2c5854f09b202b629d8e20814f129c846409984a21d74604404d802a161402640938d461a0c305915f0e1a541c2078e62809b43bc02680150b1600744938017230e0074584801d002e005400f852f0126427442e8811167e1c542738ae30eba0bfc1b683cf268254542d48b3503da196459c40938b16136459d858b0a9e12b42978e20802b0054026c1ad002f007400b8093014e013405680990b062d2204cd05316c63c6c4408f5115d62d7c5ad836d0b5217ec38986b31592276c17f875d0e72213c46084e510360262056c017003a024c053804d015a160c086811f11022d1208fc37b0eb23c6c4408f5115ce2e648248b5705fe235446790671cfa13943598e332a362b12086c37b0d32129c5e4810d168e17ec7a88b42821b0dec34c84a7179217d4a9e88cf1cfa19bc35c8f1b1ea204342fd8ba315d22d4c17f878b0d662b1c9fc81731c661bbc27289871cc5043678d953d119e39f446a885706f62d6457f82ff0d662b0c9fc81731c661394a6440ada0a6005a053c04d1656414c0538881164d029e594837b1ea22c942fd8697147616345e44093803a05e400b801d012601340538581165d029e78d8f5120a62b8459b8b3d0eba0bfc2d4871311c10266a8d8e32802f029c5b3801d002e029c04c804d15da0bfc056810d0d0a2d9482488d510fa202c42b837b0b165444092951509fa140c0f686dd07661ce42fa85bb0ba22d52086cb2d0b162d84253854f2a22388409289ab1f9e341a056c04d20922cb4576858316961d8c17f89b9023e235c4228b0f093e107433d8e75089a2a9c05080ad0d0e04345658f532532515c12b80cb086e07b40f18cc7005a54e427a811b0282486a086c2ff209223643cd88cf1cfa0dec2c593f9032a54442ca40ad961e162ca6e8b60814f007402680932911005e00e804d0b16249c00e804d021a2d9c59680a715da0d942c58763015a2d742d4869d002e2d840c38aed05fe2d9c4dc8365024a06e41c38aa70cfa421c4b888d5067a202c1ca83972a2a0bdc0d581f504022d520dcc2f3065e2f6425885c2830f047c58795131e12235c56592ab030e2a9a00bc69d05fe129c5e485f50bee2d54385953d11aa202c46b887f108a54540f685cf002e1a2c58740ad85fe26e438e80ad16c21a8c30989a9152a2d545538fab03ea0b0a056c01d165a54f446a880b10ae235c43f87f7108a1a642538bc9015a0bfc09289492a2a07b400b8b0f03722a9c13f81f504c22b2a0dcc1ed046226cc4db872f1d5e27bc5658b5505b218042dd8ec50a7a140a086c01d021a05e45a0418785e61aa47a994572532475c16541798b0a0132086c01d009a1614053801d15c60bfc3ac8365009a043459d817908922ce20bcc9a70e3a1a8c30989a9152a2cd455081f50a5e139c0f3410d814e0074571804d06c6489a053c01d013301342c58925124d024e00e8435009902460928d06803b401404c801d01260434048858b154e06b410c8aed05fe09440538b4b02f209541ac40a796ca2a9c08f80910b16153ca888161014e2c3a0b0ca0d0ae2042421d410d803a026404981610122162c5538b670cfa0434a889487162d0436048858b124a54440864093813200740c380910b02024404981ad04f214dc2c58af10eba153c10b41878122007404c8093030e0e1c0cf858b1469061e048801d013206e40c38091003a0264049858b061e2e744b084de830f3e1c2fa81f9030e38da0fccb9d04262ae20dcc01d0132024c048858b0a9e09e429b858b0aee389a049c091124a024c2979187021b162c2a7819f070e37f2049c0910b1606e42a78092814f029c08640938a5e24940fc81fb012630346058c6d0452029c1074229879e2a7210cc36d1215083e1a58adc83f707e4297811f021a07ec56e8c0b069507ee05381fa821b043495b8c6c821b10cc3b1856b0dde1bdc0868c6d1a7a341c84c81931acd07ee2c58ab711ea2a7484e93310eba0f3c42c890f0c8618f44d041f9963e2c0c55c8c75014e0db412882ff213a1e6433f8eb310a62e3c0f68e7d0d121c3477485d506b24c1ca3141b98122067c49283870b16153c2bf86b0830f230442a909c81330264048858b030e0bcc7d4942d0b8e15da0c3c11f0132) (ReplayFast.packedGroup 6 0xa1632b82848657195c19544378cae54ba21ac65712c910c632b933a8857195c88e44238cae4a6204bc657012d103632b92448813195c45f42bd8cae0af2163c657058d0fbe32b90f887d7195c89343dd8cae449219ac6570cd10cce2ad857c827f0c14394872d07360ccc19a813f16d10f560e58d7e87a3392c512414382863c7a1e7c66f0cf629521e4c84909690f06012802b086e22da12fc43104bd0ef61bc836f1435034e8b380d2875f1c4c1d542b98b160ae21d5c69720f10e9e2d485fb109d0df6022888313f50dc61f18c8a86bf3bb498f434f95122a2c5318fff14ad0d3614b92e883cf0d340f3434b869e0d2a1adc36f11310cee0a68808866f065486942ed88a60e9a16fc03721a10a3e020828e852754cc4ce427f82b623fa101c20312ed019603287f084fb0fdc4f8425d802a16b2114cf3f0c55085e07e8415190900fe2a1803e8427162c01e420b81ee1184a97420588b615fa0fdca9913f903e607c82fa83d31a0495f41a386760cd20cbc33122fa08720c8c8f31a79006601180190042097467e418b96f2068c0cb8cba82734e1c3bd412b88c2323a07fc6d7220e1b5205ac54f1389023e396833680d307f47758204802b09f400a8069016a0e340478167087d005603481d503b202d41c6816b002a03fc0a3872d015a4ffc7e9820a81ff01a40ec80b5002a08a41b840d393d6062c016408f80d203cc05a8015071a07641c881470e5a072c9ff870509da13c48968f15265e04e40e0808d188501a6069808f05da01a404780b503d20052069c015016a023c034835b0ebe05bc06985410b2e15bc2b981fb028e072c1a18f1f2096258c9678399076e52bc0c88c4301fe1ddc09541fba3a6368a069c08f2146005405a8069003e034c1c081470e5a06ec825827f29624ffa069c015016a023c03480d303d30d6c1cc8385234e368a034c27d002a02d4047835b05260d7c03485a302de0d0c419406986be012400a808f016a0d6c149854106fa051c0e587290376412c1cc80c9070e0b7c034857d1d9a07ec35c8015016a023c1ad829306be01241be81470376412c2a087290192072c1cc838705be01a42be8ecd03f6165c063834302ce1cb46e4858b174e2bec4b38d5918d607a410941fba1e6085c48c41e987f609ac34392b303f614742f2802b073e16dc96c81e911ca236c22280430296292c62441e987f64d7425b406983961cb40a391590d260edc0f4806911f50b7e00a80b5011e0d6c1be81cb07320e1c13582930a82051c396859702ce162c6628afb0a0a259c6818c6b0462100c16f8801100a1f0442884b7087a372410988e5113e236a1bec08f002a02d41ad829306be01242a080eb0e510d7e6d1801486b705bc12181470e5a072c0dd81bf209603bc6d68ecd296214aa149c015028e023c14982ed052606fc02480b5011e05bc00a91a701d6474c04693f1037626541ad835f295e310c3968a088527023c05a8015045309fc2bc408f802a023c1498095064d023e114801506fa023c193c1470e5a072c452832686fb3c7c00a4371914a15e2149c29300290c9ea5782668527072c9a288a5028508a61148ca884fb0d1c05a41e98e0a310c0f48f1484c33a54030422982ce02d2109c27d1abd07ee36b86d5081a1a8c1f441e78e5a257a0d2c0e72419061e92c80d2816b0c9c00a80b503b2061c0d2810929f652ac1c093bd0ade08a20d2d315195231f407a85730526512c5bc81a399ae066c6944187816a0764193801529f64b3c10785410a8a072c64440d38346110205ac1fb01a607540e8801506fa034c0d281b1035e4634193838f03aa074400a80b506e210fc2bc857f09da15840c382ef0d26083c6d68212830f00542828077075502d60d2832701a607540e8801524ba0bbc396834d030e079c05a41a581a64634193838f03aa074400a837d034902b613080ad29c50696533837681a700540a38015064e3c7c967904b037e1cb47718307061209a406941a3834631040d28cba875737846488d1518ba33c406b8083113e1f0c3dc831b2356361c8c08da4871308941ba4197832e32c21bec01f01690c9e193839b03b200541ca837d0e3e00fc1a588a30e9e06bc7188a6d27ad0df61cd81d9002a07540e880b486ef342c69f819b1c010dd60a78eca864f00541cd81d1064d084e295871f04264f14236437199ea31840d28dee86c715cca1e434f8a861d521a5c03f0ea90d266e58c8d1b8e28046964327a42e04a218bc6551f1d0a361468cd883d307a49d4430f8bd23f8216cc7370c69047e38f811e859f1cdc8f142cb9c6a119c57b42c38e5a1c8a151c04f074a331a145c72d03964c92141c14f0c6909fe8ca8ecc84f3197c57b4269805a310ca6742678a4a013c62540b5828e02d2130c6e90dde149a12bce1f1a0213e4706400180861f6c3ef87bd00021e8a12ac403140d0806078820084530edc10cc1470e5a10aa0a1d2cf028e1cb40a14217850617a431941f98fda251c0fc4143a096050a109c4152409083e39681868403122405d40b58e5a3b8c0c38705016907ee0e5801483f3352c0aa8159196d050ea578c4b028606420f3c5490a8e01fa0dcc6190885061e0a390a91dc505864fb8cc1062e336a09cc1e3116104ae89e88fa823f3f3c09590a302710436200853e8177102427040b58a5602b68228dac8127)))) (q (q (q (ReplayFast.packedGroup 6 0x4b5a24fc21f041103de00d87d71d861a9c07b44079a92027c7588b1084430d0c6da4131a1463362064c04b1a2203240828101090a34b2064c04b1a2201e403e80fb137a367c1208d7903ba00c40a7804302621f143df87ef04420c6c1548cd9250e04a46968021010a36fc3c882b7074232340678dca8097006c025815f020e03246e780fb035e0f0c03f84071baa114e4ae8a6d0ab1101e1e18dd50036529422d84db1526431c2bb43c3882a103ca5243498482375a0cdc03f0b85055601f85588193041c66c819b071a36d40aa81af1a5a00cc0af804b03aa06cc0288c8d1a4e11fc85987b713e6375c064807f1cce2dac20c83491b96142c6e8419b835e34b46dc8dbf06a6041c66c819b0aa60bd68778a4c8563036451b893283af28bc06141999d123362097c4171379006e00d8dd48193090415840538786371a00dc01b1a22014c6e885990b2e3a246e78cd9019231cc0da812f191903260cc80531ba216646a4801b1a223a2466c81530b2e373c073858b038e1f6c3f08835107203242a0851b1b9611e48f3921323861d846e341998a0a03260298dd10b32165c6e7801b1a223a2466c812f191a06d4639858b1a92039c0a981c70fba3d940eb87e11072032404680eb033211d46bf86b32331032600d8d1100a637442cc85971b9e3a2466c812f191a06d4639858b1a92039c0a981c70fba3d940eb87e11072058c496928920a603246bf41d78b2e373c2cc8d490036344402583c10da215b4986892c819335246e780e708ea03340648199125a2f649444199a3a647d421e91cb1b8d04be6a4812f1a5a005400d8d1108a60e6a097c15303260712029c01b1a22012c29680d30b36014c2858dcb1d12006c68881af1a5a373c200815f0a5a33640198157025e315407981b300a23234693847f21661edc3d1821f080e5292097c033003634440d78d2d1b9e057c676819903ae06cc0288c8d08fe42cc8ed87b71b8e1e8c10f840680a7006c688804b0a5a034c0d78d2d00363444025852d01a6166c6e7858b03663234693847f0112030c3dd887b0b11006e09782f51baa006c6e78597259a034a00dc49f00a60bd46ea801b01a5127e8518052892336b46e5433fa2ea34b2029c2f51a92039c0a6858b19b2014c04f82b99042071a029ccd9067e374417a8dd502023524073858b092214142898dcb093e474c07584650ae6371c19d8db502de36b4029821f05722e9224fc2f5092f04bc0df449185ea3524073814d0b1647f444f4471939a12448e1433f8c720bd62c582f51b9e11c469681051baa16646e8850f02a2100403887070f7e1f0c3de8f650f961ee48c68cd9294a0cfc62a91f708ca02348f78b0c867f04146e7804319da02140cc910f218a05fc1b5833f1b720e346da4491991a10f48e9448ba3de371a242d28719b111c66ea928719b211c46e382f51b9e16646e8850f080206c46468d270012227c6e587c323de20e421e926088e30ecc94394a50b323752237c0e701b2373c4198c8c88a70ca40da8dbf1b3e323416482b7079504ae1ff8dd681ef2f9c07b845d086d00668cd8be1193604ac343801885eb166c6ea42498d522fac12486d4851f135c17a40418106010406f8031051e073a1a7c5791a3101de03b834e88a3034c2d04413809636a21dcc6970771046662c804f02310f3e069859e878f3f9c2b984cf29261c3423792e70dae1a8c1e38413004a18c403a8ea280c31a8c1c28e9500c1082e5f58bf70da90186341875f070a50b417992b311d6082c03043a78e260e9a1e5d0ef14790ef61168dbe86df0dbc91382ff2a6d0ec6531871515110d3e1de897c861b15042a28bf683ff106432d9480829347cc36b400b8016034c2a6854b0a86165c296876721de0d1c5ec82b91d2230a41b48149037a05cc0ff857d0b960f445438a6314d21bac46a866f09ce00e45b4885709f635fc20d83b312f645b20a4c7210292262c378878683ff23441c3400b81a6165c2a5854d17ee002c36c41c987761c920a1c6a10be1034e877803d81a600f42b7821281a743bc00a803d0ade034c0a181c883b751641a78f2e828724340a18d7e8393034c00a803d03b62a242b98a4d150e295c2298a7d1d2a1c3434484e91236245c3ad858b070a0f3c17f817302f605f478f8a630a661c540e486e71166216c4608b0a83b700f42b9801514ae15bc384872108a21d2c3a7860d0c4629847fe81ff1afd034e01e857308e20c143418fd707023b6c71c83991cd20c340ed80d30796199c17b82f90dde2fac1d88b6b0d9d11c601e92f1060a0e041cc83971fea090c17d80fd0b49119e338867f143d114620f874b0bea29f41dd845088a7107c1dd85ff08a351bc5db43cf94ae289417f836b28e90d3e26b84d50e510cce386872b127d061e0c3818a807b43bc01e813f802a2a2a01ec5a5007a131426a84d70e522fec77293cb02762fda01ec13f007a15b4109c01514d100f601e88a50af900f609f858b042615b401e8a688427084c1e7858b11ba1da446b88d5108a21fc42b887d122e295c48d8a63150e0d3c544853325ba181c302930f1ace055425781ce827f00542ad85a5066612ec26884cb08a204fc0a144518ab635fa00cc6570031082e32b820a80d3195c034428b8cae0a2a225c6570c950a6e32b829a8893195c6d744438cae4bca21dc6570b91) (ReplayFast.packedGroup 6 0x3b744a0401780963444287801b002e34b408280710f7e1f2c0128dcf004236fc0e0838d1b7237541a98841233a3152010c0211b690096287858d130100860258d110a1e005c0e88d2d020a01c43e3886d02a2000400d81d5004a018c2c682cf1b9e105c6eb401780963444287852d0362323400b805900ba008403d816502d633646da81fb113e002411989c30f86372c6eb81e30f720c3c2f482a9041e0fb423a80c4802f012c688850f002e36d40b58021a50e0082012c52d00da2f4c20983f100fd00866df81b1191a012c688850f0a5a000400d8cd90076373c07d83c300fe2c742098d9f05920adc4a040178096344400d94f70505000610f8221067a005c6e8815d000211740258d110a1e0a3416c8348800300045ed8d2c802f01e403e801b0ab20004696822122ea336400b8d110202087c012401780a6006c28d895c80030004110801b002e00846a4804b1a22053c082804100da141409987c710da015c6e8898117a6373c1fe83a080af00846a4804b002e05cc02b4041804235240258017000205cc0208dd100af088419e81c1072a2ea4851828c808316346ea84611b9d00963978d11029e4782010c017000200842308dd48043373c0108c8d0442056400a81c4804308840e180170002014c19e807517ce469c349802500424664247829b0739009622c8dd4804303440298221067a01f45f383ef058e1abc89a83ec803b11842328dcf034a371a00bc001087a05cc1108c55002e3524588815912fd005e00b8c55010a000421e80530442006c0258d11020a27e43df8f650f960054055818119da156c10084891102368200bcc550002088410f8c8d003a35240258d11029e04140109057002d00860258d11029e035c0108dcf08fe48e2010c0211b8e116c6ea4021819204aa00ecc8d00a23154000843d02e6014c110821f00ea01f400d815919e60cdc8c4842f08ea128c6e780bb0d0a23ac1f68a2922ae3682000c17300a6088410f807500fa006c5f3805b00a2323400e8d4902b2036400084db024e11d462a8b1123b200c415887b70f6a163c3d18dd51ba2428c02b40019a9203640ac8173043e01e403a807d1b9e019c01280b70002008423a90b30f6e1e8c019812919b100966a48c5516220102000cdcf1a920564044801b017a02dc01283e70a0a0004688851b1ba224bc8d68f6d17a5000606c8159020a461400087c322460ce46dc82991af1007602d8c8d00a2014c110821f00ea01f400d8be7009634440a78105003a315405b8025024e373c693813107ce141409987c3241a122a098cdcf1a4e08840258d11029e323423a9238824f29046478487086d0076110804b1a22053c03a801b00a6087c03e803101ae00746e784db08ea47bc8ec8dc70f6e032409587a2803b035c0188221009634440a78053043e0074033c3fb0915016e0298221043e01e400d91d30a4631546e7803119da016c6a4804b1a22010c0a7810513f21f143e18817241a1e941a08dc708021cbc9e28dd080b7014c00d85231b9e088410f807900ea019c2c891d302e633cc0ac801b0a46315467680311b9e46240e38901088a1f7c0e789f31b8e12ac6eb83c50c3e29ba02bd24919b2480c6e3405380fa372c02b82df1a5a049c6a482210096344408281310f861ee40298c551baa006c5f388e7003232348d48dce80a70b7c69680310442372c0938d490096344408281310f8620dc0a7805700ea01f400d82cb00b633b426d84750a260f4c4c9839f00a50b2e023821f00ea01f400d8a530f4a375c1fb83f307ea37446e38dcf1d3618842714131809627e4688412785be372c0238221043e05640938c5519e600c406f81311b9e0fd479c413180fa019c03a8079043e08846e5805705be049c62a8cf301be00c4023801b09c60b2c6eb82410c3e35e409883f707e6374474d8dc68263037c0188159039e163c6e8831b02610b2e1108159008e087c1fc8f38824f375424f82df00ea019c03e801b17ce00641658dcf00da164c093449f80ae006c2bb42df894e015c6e5807900ea006c86b8c5505be352424f83f707e60fe46e88dc71bae4f143128e9a85bf3154688801b01be0b7c68880151719129e025845d84420cf4a0a8d48874311746e3405780ae375216fc5050a22049e4ae8dd080af372c0238221043e0b7c62a8031024e35240258d11029e015c6e78ced07ea1e9424f87c31a5a04144fc40578442049c6a4804b1a22053c16f8c550062372c19e807900fa006c22d8dc707e60e8424f8d2d020a129c289805708ea370c2548fcf294912a603c807d12ba1564a7186291be5129e1f98047043e006c3d287c321d204cc6e8850512b9127e110804b1a22053c10f81b1191a035c38184812201049e16f8c55006210f46e580470442087c03c815901be127c6e7845b1b8e0fcc2178d2d024e336404f8bde893f037c0188dcb008e0fd46c7859125bd0b7e21e8dcb008e088410f846108ca373c6e383fb006e129c6a4815901ce127c16f87951af211d44e387e9048208d48cc8d9f0bba0aa410644a79b960e84110804b1a22053c6c782df1a4e06c45d08d2c893f372c1d0803707f6011c110821f00f201d403e815901ce1e343ca88310fd24e346eb89bd1b3e077416f8475138e4664154849e85bf011c1fd8037043e1e5441a807900fa006c8f392df05be)) (q (ReplayFast.packedGroup 6 0xfc0ec8550802f24a400e815f0dd60d1c39083050c4e0d9c185865d043a06e400b918a81eb24a400e8305035e0d9c1b0838f062d007600f801d0b46002c829813e803b0d1c1cb801d231600fc00f89251eb201b200ec28d0dd60d1c1cd8237072e24a4182876501ea00fc20c83dd07d603244e7801d0c1a087401584f6803b0d1c1cb839b051a03d420c80c90eca00541e5830507ba1bac11b8a27054a01fc3a281690bea0da400f871b003a0ea40c1800b08d60a720c1ca2314f63bec54240f5868e0e6c3758a27051a05a44c589291d1208dc390801f060a1d9491d85a50c3a429407a8a5d05f63d141608215021e48ac0fd81831a3211ac12b80150f05060e0c7857881eb1d943908305068e48ec30e86eb07360a340b48a27131617d449483971d120da48c0801f0e5e035407a82e9054e16940fc8351055615fc2bc843d0ab60a6c0c8877f19522a440c187cd0f9e204c3d88341015608ac623429b99520a6a155cd1911160a6a153c5a50396063c1a7806c85370f2c5358a1d1df629ba0b4c2f902d10a363908305297d0a0e0b1819884ff462c1a38415017e0e5a0d3c859118e069a041c25306b5015e041805684d3020c228425f81061f52124c083079d08b6041824883b7020c0ed42218106097a01ec0830079002e041800a8417020c10540d38106034a017c083005d085e04183c08413020c10b4201810622e20fdc083092906e604181b883c7020c13441ab810606aa0efc0830569074e04181d2838b020c26641c381061ca20e0c083197106d60418c888023020c00841a5810623ea0ccc083140506560419200830f020c49a416b810636da0b4c08312b50596041843482a3020c6d3414f810628c209bc0830db104d60418d088263020c663412b810632d2094c08317d5049e0418c848237020c15340f781062fa2076c0831899033e0418c428193020c61d40c58106300205fc083152d02f604188908177020c5fb40b7810622da016c083005901fe041807e80a719bc3b488d510fa235c43f88970b521a5c2fd888314761c4c97c935b016e014c360815d083649c444487e90556077c10440b78d2e17ec1d591770d81027e0c381a081070054041405b8cee016a035c24d00d5020e877891c80f70004164822d0795019e345875680c71e240dd405b89d2107c80a4057861a15142a086d9288a165c7324053845e08cc361404ba7021d4a01dc67b1aa100768e0803f1d09006e0228ff8802f36b42f7400180362f9c00b8d490076323402b8d11008605340008dd1003a315401880df0096373c0298d2d012a37542c7850f00b6148c10080cf08be115422d86a91b8e0cd41fe82c504fe2f4c203886903f61e9202dc0011ba2015c00b8d490b1e006c292806c80a700ec646804b1b9e005c6a4801d18aa037c0318f650002374402b8d11029a006c08281950b6610f42918dcb1f1a43a2025c0011ba2005c6a480570096344200ec0011ba2005c6a480531b9e164c00e40538076019c646401d8036014c01d8c8d23a6016c3e3886d0f8600046e880171a92015c688814d0086006c6ea801d0b1e01745e940638f7e016e0008dd1002e352402b8d11029a143c09a400180b6005c6a48c13002e352402b8d1100763234000883302d205bc66c8db523421ef43ed831b063218fc6bc8db91752315202dc03b191a000402d8dcf106605a40b78cd91b6a00ec64680171a92018c06f8c5500cf02348cd8dd480c7015c6888101002e0cec6a4405b802e352402b8d11029a00ec646800101ce016c66c8101067636d40b78063113e1f0c3de88390fb6071c04f80eb08e21242031c01b00a5016e19f8169002e352402b8d11029a006c02d8c550ee2462428284450b56371a02dc0571a2200ec64680171a9200040758ad91b5a10446e58dc70a26474424c89ec80af066400b8d490236015c07380df1b9e315407b94a5002e3524000816308dd015e02b803b191a06d469680171a92064c52d4057802e35240a9811b007632340da8d2d00361f7c43380571ba252942c794f71baa290c6e591ef087a11948c48c5480af00ec64680171a92000400d81631066373c2c885eb170a01b401f8398809f208452d403b80b6141400b8d49007634b402b917519b2013c06c80631b563442031c14700b7006c036803b1a5a015c00b8d491baa45d466c804f0b22373c92c8c5500b611d424085851b96298c7a88c2080b7020c0a9884a80b3116c2bb4057802e35246e8815b009e006c2c789330fbe219c02c840100ad016600b8d49009e37440ad858f12661f7c43387dd1eca1f6c3d9803b1a5a375406c801b17ca2f8c6e7925918aa020c05580a905a2476433f824d0d423a0c1fe805797a6014e282806c809f00ec696804f1a22005c6a48dd500363a2404f92591b9e16440a3806c809f005c05f84968097006c024c14d0b2610040368505008304d47bf8bd28077005c0b980bf0379009600a83ca8043005454340178096344400080171ba205b40108d2d020a0094646804901da20cc6d6807f1b9e372c20885131b8e474441d87c7026d0096010804b017e0702010c485036232340108dcf08fe349c00b8dd100963444000814b020227346e5804f0816480462a90af23b100866df81b1191a005c6e8816d0096344400080fb082a36b458e807f1b96367c1648513056e) (ReplayFast.packedGroup 6 0x38c00e810c807713a417f85a70eb6017c01d882c80bf2214841880705fe295c1b69514807739f481c8a57001e169c3ad841f0cee1e741dd8905210626b447e888d080a1434423844701c61aec23e83c88063003c2d3875b030a13a4018899b132e2a7c56e867903ea0bfc1b5825112b2017c08e8fc129fe0a0411880a5007602ac09187af0646268c3f5880d100e05ec3b78e7d105a17141ab83b50f260784157812c823b0dac17f81f509d21fd43fb880b0da6235c18f87331c962c7c00f8b20814b2564128836b05fe07d433c84e90f461ebc052811d05021fd440586d3063e1ccc6bb412d8bb6083208ec959007602aa052c25106d60bfc0fa867913463acc0be80aa80bf13a420283ff00ad00ee1b58085084a0592018c18509d2003c3ad841f0cee0eec0cd858b007607d43cc9163135a23f44468031014a1014423885b088e53940ab812d1236047402f831510da1434398810c825b08c4119812d149904768b1888d10b6539408e81570cee107c1dd8847088e13a40fa88fd080a26b40528999010a00c444287990b4e443c02f87c910a2060c25a86bf125609440bf403b830a0eec33b841f09d2003c49b893b02860a7c55d876b007640740c84143830a2a74007819b0eb6050c00f8ab8828719dc2fa85ff0bf22adc55986830d4643b47c581a9151a2a8424e82530285066e2fa81a5155a066c2c18aa1120641b477c87090bea1c7c8368ab30bee2adc96a803f0e95069633b81f5034a241451c41a583ea19dc7ce8905170d066e55d94e91559064646b88d50ede211442b9083089e490c0ab81f3010a100c0718f76830b16dc00a81ad0539003e04e800f0b4e1d6c20f84e909fe0eec4da8e451e6a2214446886f10b64bdca72907f010a04740c2850b0a1a0e8c41682ff0602246ca4e4185801e13a44da841f1da2038c2568e45110a21bc97b888d10b60eec83f84a1030a43143d5883d0b11061620f8ed1001e13a43ad89b51c8a2214446885b077641fc250866d0b4e0614137879d246e1a6c52f8a6315023c8c1e5418589d23914446885b1e6a003c0c288850eb653940c885a71f2e1cd4416419183ea1b7c189913883130f643d341858eb613a44da8f35083e3b4407184ad08023914442886f25ee223442d94e502ae0eec83f811d010a223c3fd84a109fe169c29f886b10c6219441a8f65015207d40c2827b032220b4180818907b20e8c3c789a5136e27ec791895483133914442866d03110646722853f10d62214336871903131a5c91b826d26950616336826f062a48dc38c400f813a13a42d3875b083e0eec33b89b51c8a3cd47688885111a10042c6886f10b64bdca72815720fe021408e914f13ae003c43487cf17a614345ff817e830721bc97b841f0eb6060a007c0e3006220e43d884b5015211f423c879d0746093c007418388fa05fc128879c82af13a41dd94e502ae13ea0b2c4e904a20bfc9418358826f0764069410f813a03c6a9580f1070a48cc12e40f1803e28cc839409d802a295a02bd34d09f500765eb88648023072c2a085450a86004402b83e5003a02560ec81471b46168c07888f6803b150c00883e5003a15042a280570b3215bc3af8f1f028e368ca4a8399012a52bc1db8777019e0592016c1d91e3e051c766904b03120f8c1b881a4803b00b400893ed079600747a88a4d150e2a2c129866f013a0d6a07fca8b14be29a43b488cf03b2543c78f402d803a00447a883e5005a29345438a5f14ae2894545837311be45645348421007202760b981d91e3d015e0648ddd29a2446428b83e30de21bfc1318164805b00447a883e5005a297c7ed88d710fe007423380111ea22a1c512931f27d617d487683ca805b00447a88a8a803b004424185450a8202ec00886a32926455c52b85450a8202ec00893a30d4601fc147812926121b5c2fa9157151600b400e9501148900b6a80890e803b0dcc8048a7c802315142a08543003a02ec00886a9005a04a407f402d8d5208441a18d7d0736167436a4011803a15142a080bb002204dc2ce847302510046008801d0a8a150405d8ee4802300b400881f0805b00742a2854101760e541cc824703a500460ec801d0a8a150405d839b005a52bc7f083b7003a15042a191b700220fa476e402d803a15142a080bb22ae015c8ac84ed005a027434080110c42074c116812904160f2c30b86950ad605cc1cc83690e5a3b340a383e90056068c17e8a4d1502057c52b8a5f04a616a433d8a82813b007401684ed22b2015c2a285410176150c8c191b700ea090404e85970b320c5c30b856b21ae502c577409d89da456402b85450a8202ec0c2856321ae194c3338617054216741c38774805b13b402b85450a8202ec2a194550ade25ac7dd900d285a4a7c2b186e90de2460c8a383e90cce027411d852b03d6043c016401d803a150c0b4d0ef1511007600e80f5a1de2a1a00ec0f50039057e8778a8a825f43bc52b40f58e261a5c2fd852d0e72231c44b85e1040e0ebc1e68edc803b43bc540401792521bac1a38721060a289c3b28017003a03d41cd823705061d4c91d924d01ee1b3430e821b11c503d607d815f025e462c20a859d0335007600b86eb068e289c7218395249a08dc13f4017803a0754494801d002e06bc7a24017944e1bac1a3892901ea00740af93e7072a005c03e823b2316))) (q (q (ReplayFast.packedGroup 6 0x37c204ac59b1c010246039859d02da0552043c23d017d01ce20a859d0b85016e20a90e0805710440c392630bce090401581e5032a33248d74053802a437201ec88114e500b6029804b007a43bc01686b90ce210f4534858714c603fc02d402d807a057c01e86b900a610f4016805b89b2536a016c67100961a6435c90ef00e6014c7ed88d710fe1b1c46a887d00b60b4c4018a8903b200b45318b9f25b901ce877803d0096014c5458759083a1a643388fdb1dea016c46b8a7d0bea211443f870b2482113436383b3075a2894136933d12e62a02032c1d900bf0044134405b8ce20d7c7ed403da1de009600f8a89004a012c74a931d14f90096012801f02d1009600f8053087a1ae401284d9007a001c0bc4025804a04dc012856f21de00446bf403d8ece024401e402586d2007c025841d0d32014c8778381070a016c806805f00ca286c0128a4480cb107434c86710eba289453e82510b4e1ea44e9405f9492288453c875d04a20bfc7838701101a0b4c8ad905e80b710f435c84d91c46014e250804ba1de297a01eca3914e1000e0738479000500ee082898c806b29f40058a68806300c427385370e2a28fc3ac87670c6e19f45128e8b06ca40c49b7403189ce162c29b876911aa1c5439785050a9e1d646059030804b17fc0fa8302803b43bc531400f8b3600f2005c015003a293417f800b09d216dc007875b0ab600945128aa306d636841738a8900622a2c77983c7071e0d8a018c5a71d3a3a84a1587331059009600e8a4d05fe003c00586850b6e156c01284bd0c9e0cb479d80352772193c1e68fb7279e0f2c01884830e5605dc1f0806515b100c6540869f006100d6173819d0af100c65408a8917ea4b0c4499346804b156c6d08d7f09820764008803d01290076005800f0ab61d9400a801d04b610341ea401d802a156c005800f0b6e2a8c1ea400b803a002c5138030803b014c01a801d003e009401d8e99173500ee005801d006a007c02984e9009600ea012c053003a016c1bc8e4b11ae1fdc7e0824d0049016e01a801f00a619e400e85b717362b5c34d805b170e017c5cb8f4725de225202fc5d70135016e01a800f247a014c00e800b00b600ee526862d150e2a2c453803b07a1016e274804b002e2c12025c12503ea3a8472583250bea235419e88570095014e01a800b002e2a7201ac021001600c4007801d006a014c00a8a8880a717fc0298ad71d42289c54640538bfe014c5458a271576067c77d40538d3617fc3ad84e90cda40b477792a92936235c46a82d303da1dbc405887d0622014c1b4837b1d4a229a029c6df00a613e439a832080a70aec18d874080774a3c1394039802a06b4526401d803a00d60d6800b006100760058031003a04fc33a8035002a297a01ac4211e8a390c0b983690071007600b86b50eca003c21585b7006a3d1470c862b003a17fc01d8abb03ea080c4138109199500ee2ff875b0cd60df475080531565007655c8b9d003a3a8201acab717362e6475085f91c322e4a005c01506a2003c2d3891b150e0bfc336803515160d943b588d711aa233c3b789e91cfa00ec02d8a250d26017c2de83b303b201cc1e593fb13c605cc52f913b1e3e002c1d8407383b20d441b28a8b05fe156c8318a5f016205cc78f8d7e80bf2a1c2fa85ff151207645ec918b05e20bbc062405b8cda1dac46a880b11ae1fdc3b782ff03ea0944750942b13a653fc02d832280770bfc1a8800f150e00d41b2866d0ab62a2c3b588d70fee1dbc48d857900761a4c51281f504a23a84a1589d329fe0dbc02dc6010c0635da01dc00f0cda1dac539858314be10a446b887f0ab600eca4d83b308d212745e494790d362a041e58f2304b900ee2fa85f7150241b42d64035806a00ec0788a24807729cc00f82ff0b4e1d6c54485ff0b0622bc85c8a5f0796053c5314035a47a2a242ff80f1144a07644ea401d97462e52007c00f003a00c600a8a4c803b02741dd841f09d200c412d803510ea21cc43b876f10ae2364841805b0a020c743f2801d151500d6018825b013a170497b401d87061a447e2400f801e00742dd803b10a600d452b805b89d241fa01ac03b10a620fc007801d0b7607cc2dc803505fe00c4135841f09d2420483f94e502ae13ec22380e3063a101448d879f1eca43140548087263500ee007835105fe007401a85b903e616ec02f886f2656169c3ad84e9105a00ec274841f0b4e1d6c48d836515163c3446b88d5108a215c223908102ae13ec201858d01c61cc4039922080770bfc2d3875b09d220b40078031003a017c437932b083e16e42fa855b0d2200ec3ce85d915020294531906d1b42297c2ba847d15121cc402d40a58bb22a042ad85050a1a16b41d8805b03be1aec543403b803a017c43792f70ab605f40bd82ff0b4e1d6c274882d2656092c12983cb0076141438b8d7f0ffe2a0201dc03112361a4443792f702e613a420f800f0b7607bc2dc803503da09ac531803b00b613ec2018859108a420405080e30542431417187af150e20ac3c985f71272062201dc7110a5a00ea02fce7d10de295c81c8649014900ee95781471cee032c133401d8076192402f886f003a295c052c4e92731007602f803b0c9218ec17f803104d6003c43785a70eb613a41dd89051332420c4d6932b105a015c446850d0e62211c42d844702ae) (ReplayFast.packedGroup 6 0xc68a801b218233c2023c10123f63d6c03840418032043201bce0304620e446dc402b8032000c37c40198006345400d8cf1029600642c5802b1aaa027415c803700ba00640158d55013a162c0018d15003633c40a5809f0882062c6fc81cd0fb61f843d987bd1072227c282804123a653c4648800108fe49a416b84b48083162c77980a2806f00640158d55013a162c0018d15003633c40a580330086010404f8df9006e1e8c3ef8a7e808300640158d55013a162c0018d15003633c40a580330086073c01b80b91bf100de00c802b1aaa02742c580031a2a006c678814b07ea0fec6fa8df1074a0ae4015801b088246e40d0402b823a006600c80031a2a006c678802b0822102c6fa91a11be237e40018d150f8620dc8e8402b803237e40018d15003633c4080814b006e05b42e185590a0a04cc3e1802b0006345400d8cf1029600cc02180bd0e92000470180e908061942015c0031a2a006c678814b0066010c6f08fa1010e0004074822f0f4a48342018df10056380a01bc0371a6e00646fc8d5501ce000c68a801b19e204040a5804108820314036850523fd010600c8df91aaa039c02040379aaa006c6788193003237e4073800313ce345200cce01082a00dc00c8d5502da03ec229807e803300dc69b84150032000c68a80cb13cd006669b801b19e22ff400c8376806f011c01b8df1040a380201bc047006e15fc7004037806e1414024841501f605b403f80031a2a006c6788101029600cc70080ab06863e82024c0370a0a000c68a801b19e204040a581330f7a1f6c6aa80490c7e3172024d2591c01011e01b85050006345400d8cf10202052c02387091caa4b547e992591a8e030462e8475192212340994047806e3a5420a801b00061564822816f1f423afc871808e806f153c00a80370e124b547e98e8518f501060018d150036013c678403780e6380492c8c5d006e37d49248df124b231746aa80df082a006c5fe805b0a9e2574049872f1bc20104701893d1b3a313c24380011f420a1403488288083378400d8cf10006345402183ff046602fa01bcd550006345400d8cf10202144c0579184805337f40018d15020a1be423f91cd00e1006e8c68d550036163c8518dfc8037428c13480030df237f468a8d55029a01b42928e01003637e49248df107fa010200dc0031a2a01246fe4005882a2a3a001c1470096355400185910b1e37e47008dfd02c6016a001c147009635540018dfd02c600540028e8512ba15444fa83f1082a10646fa8df901ce0392002c0031bfa00540b1814701c2012c6aa8037081601543978721000a47cc86a8745020e37846f88df902b236741fd87e31b7211140e08c5c800b000c6fe804b1aaa027401b8055081600540b18e0301123a24678803302a6071c3ed87dd0fbe1ecc7b28029008e0e946f883ff1c02073c00d8597000a01446d28df923d20ca462e8fa1046a2b62023c14701c24754a628119010203340618c9080531c84205814717fa00a408881132432187406b8ebf1f4100de0018dfd1bea048c6fc8df507ea011c0258d55013a00540b1814701b2155494484191be2380c01b8089039e05640a98de102ce33c2044c233044e022206cc04b1aaa027400a8163028e1cbc2a5872101ca47cc3a28de102b236740e38db90fb6203c0e087b301b23172072c04b1aaa3a246788153038e03943ef41238096355404e80031bfa00540838e0307f2048c0a98e8919e1041e0b1814724da1cbc02581071aa9048e0018dfd002a012c6aa81c70fbe058c0a3926d0e5e012c6aa80e5020f47cc07b8de11b3a0002072ce031d1233c401989690036022204ec0e7013a37e2001c04b0a5a09a40258d5502b614b40a380e10bd63efc74493c91c0203946fa83f70a16290c4318869106a20e41ec83d3073e2f3c0018df881cb40644668e3121aa17b40ba40d981c24764648400381ce000c25a84b30bfa10f49828e028197037c0658c5c8173165c700409d81ca037c06c809d1b72317464884bb01710386083804b0246038470041238096041c6fc85a508f237d47488054820f051c03681471d12012c6aa85910b0a37e404f801c813b2ff407280df01b236e462e8c9123a6466422b84630579022604e8de08097051c02540198032334a025c1af011237f40d981071c02012c0918df901f604969e482ed081e116c4e084db23de126a091c58d00d9012e700859b0b1634dc6fe8c911bf2100423f8a0b087a005402593c923de124a044c089023b16647004089828e022206bc747065502260a081af0366022488a8cf08113022407980d70237257409a40d781e643bc49382790ad625742a786ef02361bea044cd37020632440448c5d19a6035c86e801d0b0a16040eb40b19bc208ac0588d86821b380407fc0d321b903ae74a857e81c3165c06940b9a12609ac04680eb17fa02e414482971b0e10248cc84dd05520b8c15f8e030cc241ec6d28df11bea07740fb87e72225032e5fe80e701ca03646fc8db91922474c8d3869308ae0a2420482bd233103162c88e0124b237e205fcd551bc2056401981cf0b16153c3978f74816337845fe8225045e08cc6d28db91c06436c21d40ab843e021c11f8241046a00046f08e031b4a0ffc1c4825501c237e42308c5c815311ec052c1b1192102761948da481370fdc1fe8df5074a)) (q (ReplayFast.packedGroup 6 0x171c5fa947f14bd015e1dd8677149a0bfc128836b22c607d4372888500ae297c73e84e706b24f6c00e404f80420eec33b85a7035a00548778a4d05fe1d74341856f285a1e047dd8a2506d21bbc12891630c5e3f54442833d14be107404c941915024cb41e5404d835a00548778a4d00860bfc3ae8683004210f4386900d066652ec5408a250b521c4c33f8251009a003c2b78f2f14d20f2c20f84e914550136021801521de008421e81ad06662a0438985a9201a1c34a5d8a4d05fe1d74341875f007a15dca7b804d14c6139c41688530b0a13ec52f83b30d4e10cc9d78bb503ca0cd2026c43d09da16d4a1781e88073000c4c783db0aaa034a010d0ef00b2008401c8573201a016a01cc0210072043c00f8fbf009a1a3c021805b0e1a0efc00a8a2529ee0dac02e801f0ab606b42d6804f0e5a051c10c80630376045c9ff405d89d20bfc386875d0086007c79f8bf9150e51b41d3858307622a041f28a5e80b7005453e404d802a29a470a8a7c804300848778038804343bc0108059002a002c3418a6905fe374c2b8842d06d20e1409c8a2502e609441ac881f0ede1fdc720804d076602843a140218042016600a812e8043008402c800b0425016602c810f002a289202cc42d0ae21d7402185a7003e005417f89d300b222140b9856912ea13941d8882c80b30bfc4e9825106d6507a028c0371e3d010e00f801502d100de0278033009e00248778003006e014400a807b0472072c1b28e951d7e016201bc04f0012000c00090ef006e07544ca85530086048400a8a2504ea318461b83531499010e021804f03a2000c4ca90ef0aa6002401b81d903aa0d94056907480a3013c00190ef002a0024000803703aa0484512805104e23a5481140438086013e1c68037069607640e8820f2326013a01bc003000200540ec814700da43bc02d81b3035e075412e8217003a540c01b83cb0a5e0acc08d8ca280b7005400181b300b601741e583bd065200ca02ec0330366000c5d5405b80ba005400181b3071a3a241c28de319ea0c6c6c491810592016a02ec00303b206bc0d9838d1c0a0054744855b124a0e1c13580011bc634e464a8cf50636040c06d8d8921960a64630405b877a0f2a02cc75f0d220984078925701e6110a028c00300020d0c1b4807700b239242a980511c8607f40d883cb0bc60acc18e8c82807700ec792405980120d0c5138e4900a207f467a831d1b110156616831b188d01467588ff702160d82017c68508d900a603290dd003e0d1c0a38e57008e0cc44528ecd023e29dc028802f007e04c41f183df043a02cc87b8bbf0052260c542402980a20f2c2768147068e0cc453b8ecd1cae00bc09883e3043a08dc08f88a5007e02cc60b8029055a0c3c032801f061204ac2bf82a300ce05cc8778047124a2934484835a80a30d1c45284a50a9200fc2a381ab01920e4a027c72d1dbd012ea7a83ca809343744978663038a15ea00dc3870035011e0218013008e012419784b1035501260098bd8808f004c03e807500f218a407686d701222f62021c347006501063ae82648077053c1104037829e0b32007c597001d00be382802e80670e54001839680570c1c23b4019819e0a4a009c34700060e5c00b82f3003e0e1a001d0ef002a004c1c7800307221bf44888331006e006474a801f0efa3f4c79f907500663afc1a6898b122a0aa4438802b149e365c653827718e100de8b38e43032d00661c783650005004e1c7800300260d941c781af0aa5004e1c781af1246076400a90dd035e0e3c74a801305c23dc40a08147255e007412e89bb0b0a48cc05b8a5f213201ba009c391071e3a54009823d1d7e53cc0194013802a3a240d7804107220e3c00f8e95000600dc009907300763dea009c3cb036600649f380f9048a004ca3b8a8880830e441c78e9500060bcc79f8af51ee23dec01b803b86a632c418c8d30806f33d46f1831b1b1100ce1c790731e7e03e2015ce95045100a60b08920803701dc004401991de2452004c0090006032c6aa40038012000c64880dd1bf2035400c801b1c02166c09240038012035400c801b0006023470091f52791000e00480190006345400d8cf1029631740718df90df202540d88d3719a6021470090cd2792156c02c4009801200646fe80290b1a37e2014c0090b16127400c8dfd003633c49e484f91c02116c07589ae801300ac0198041005200ec024884d003237f40018d15003633c408093c91c021c1ca7b80d30b3637e400480371921002600c8dfd003633c40018d15001249849278df4806f442401b4033805200ec00c8dfd0006345400d8cf10202052c01980430f2a1ef40384041805200ec0018d15003633c408080331bc20dd400c801b01624f2201dc0191bfa006c20083fd080a026c6fc8df11c06027c1008fa1235e299422d843e805300646fe80031a2a006c67880411bea00a43e090ea8053006c67880031a2a052c3ef884d0052071c6aa40299c0200a46fc859b21b900a601480471a6d00a600c8dfd008237d41fb801b00564f240018d1519e204040a58033008600a423c803b192212d4038827d0f8617ec3d28e03221202c2023c49d003237f40208df507ee02a425984b5005a06c42494041803237f400d8cf1005638049e480031a2a47bc21e846518ba01040238d3700921ebc90a80a48093) (q (ReplayFast.packedGroup 6 0x4007802d000600dc52f858700ca298a001c0070046235c0018001000a003c00583cb1dce3682005c009000a008486e8897144a2a243898a690002003c34f80430b06295c52f80511f6a0102003ca2700050006006800b21de298c00090dd002e007a000c00d0016002451380070002013402781d900210006003800d0016289c00040078032003400581d91dce504413482e50506001a00cc00d001643bc4928d7e802315541344001879643bc00082d5144900360e580028013005c00140078016249484786b3007635fa002c92500070054005800300b2006c0a3872d0376412c1938011000a001c00c8009001a078c031825900a900260a381bb20960c9c01f80110012009200cc02f004a1cb40a3814f04be031c01580330032014c01c81c30de5000e00a801b00060e62007c00f00390156225801c80a7132400e405187ae0072027c6b907b5013635c898e8093524c00e4047a4fa0072022c881003901064a6801c807b4e8c00e40398846007201bcc33003900ce354801c80631a8c00e402f8d0e0072016c681003900a6262801c804f1b5c00e4025806e368a011c3d100b5007600a80f48027076402f800a801347049404003a1de000c00481cb00b9000e01982430016004c00780031c863c0400b82fb014e02d2009ce3b001e00847218f01002e00e2007c0030026003c7df802300ae397c0098003001e001401180571f7e007433140238046051c00182eb05f20bcc01292b927950096011800f05d6004c17b802100d213b40c681470049008e0078005002a004c001800b016a38ec010400f802a000c02f800b0eca24940148023005a517c007805103760d7420640238052009c00a800300be002c49282f305ee058c79080bb22fe104420c865b005e0144011402d80060bac17c93ca8053009c17582f7000613141419494804f0054001805f00161d9417582f70492243436586c90252025c1a2813b02e204240db40258e5a4ffc161852b07c62aaa011c163009d00760018209072d006e01b800a801b0c24013872d07ca068a002d0ef0062006c00280130a9d00160188003000a06eca5581bf01de006c01680250716005401e8e5f082a31ec290801d01ee10a401185570e9a158c11e872f26fa45d411e821f001a00a45e380df00a900c600180050376006c0208024800b006c012800300620014020c0410cc500160028e5f0083005401ec021031e002a00ec01d135500b61bf802c806300c400d87d904b900c600d802d802a002a014c2db1b01009600d806c803b03441ed401b8716083c00d803f1f7d006e00d80150039008e07e82fb0506504200ec0030cc6001c00e8a868037006c010401d8716007417582f7000652541f282c2803b0bdc009801500a6006c001813d004201240b58e5e8037051c276838b003615ac10b843903cd006e0a384ed0ec60e2c19889110e5a08dc01284490a5600f402c856105c20a541438ebb0585002e005801c801f0be43538003049207fc0938032801743bc0058045005243bc282801b05e600b4a338d7f005a0764018801b05e643bc2828ee50046003c0a480d28063006c030802da1de002c0224029a1de2a1c00580310bea200c01490ef00b60bd43378505010605cc0ec8041005a295c8b78d7e808306f40dd80cd02820462018d0ef00b60bd491388d510fa002c4658a88805343bc02e805b00162a2400d826b07964fb454080310771002e877805b05ea1d740238a8705fe489c46a8067001643bc0238a870082437402d82f50036489c46a8857119e19bc02e834727da14a41e58a7d1142094c34d8083005220640268a57083a297a005d0ef008e2a1c02d82f5244e235417f83470eba29a42759313150214a40058a7c80cf4e4c540404183b209a42a5854d0081018634381da809b05cc1aa8067218e549c9ca804d1501011600f90dc8047011c0ec945f02a2168c148802324a639ea020c1d9068e2f640308032806319bc38985fb0d2e1dac5e488d711aa03a444b880b10fa4d9c9a3873926b6011411183f502ba0b7435288f08053156c73e843d00b619d42d38a4d00ba0bfc02093f9011600a4531858529be0ed484d842702061f440c0401f80b600c4544401b803e006a024c01f009101a600f8a6680cf007ca354061803e06d202ec01f06c9016e00f8a8a80b3007c1c34057803e15fa028c01f0af9013e2d081990b45013635685350bbe272403f40438cfe01aa01ec705060e045409540258e5a10c2010c579003f007c0d6802121de005401e8025149a013486e804314c60ec4273805120e6013c5128689039229f2028c6ef0e1a3f5401a404f80860054877804d21ba06b400f8a4d05fe00f401080250d7241cc3be877b144a0da42b78251006a29a498d817303b2516c07f803903760e6c09d91f325123fa2021c01521de013486e81ad149a010c17f875d007a008401294ad07ca00d45348a810e1a107c27485a90e261a5c839882f28ca2892026c01521de010c01e8021004a19c43af84ad2662254c53e8a810d121c34356804d028a0a2c028404d807a00548778021004a06b400f8671008612b44a98a81266229f4344870d0ffe0f2c34d8a4d05fe1d7453183b109ce069ca368643134100f600a90ef150e00548778021087a06b4021801f009a00d453e804f007a53dc02b8a2500c2) (ReplayFast.packedGroup 2 0x150006016c000804480070004022800500062a0400390dd0b5a29a400080350b06011c52f40078002000c5408031000a29a40078759009200f452b8a7d083e001c512801300463a8446b85f5004e00a452f90070095000e0038a25000629f400485d717ea3a82001c00514d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31652 : (runProg 6 (evenMask 217) (s31652,get4 s31652 0) p31652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h26 h42 h46 h47 h63 h64 h78 h79 h91 h96 h106 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have good : Claims4 f s31652 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z914 u90 90),(R Z4717 u63 63),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1836 4),Z6634,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2678,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z175,Z3762,Z175,Z175⟩,⟨Z1101,(R (R Z4897 u63 63) u78 78),Z1101,Z1101⟩,⟨(R u47 Z1995 47),(R (R Z6945 u64 64) u128 128),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u1 Z389 1),(R Z4023 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5583 u63 63),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z7159 u46 46),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z621 u15 15),Z4416,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1530 96),Z5848,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2402 47),(R (R Z7521 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R Z4765 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z6733,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2705,(R (R Z7836 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z228,Z3806,Z228,Z228⟩,⟨Z1125,(R Z5147 u63 63),Z1125,Z1125⟩,⟨Z2033,(R (R Z7026 u64 64) u128 128),Z2033,Z2033⟩,(R u53 Z2822 53)⟩,⟨⟨(R u42 Z453 42),Z4133,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5707 u63 63),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2235,(R (R Z7286 u64 64) u128 128),Z2235,Z2235⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z664,(R Z4549 u63 63),Z664,Z664⟩,⟨(R u1 Z1663 1),(R Z6013 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7586,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3672,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4815 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,(R (R Z6792 u64 64) u128 128),Z1928,Z1928⟩,(R u53 Z2729 53)⟩,⟨⟨(R Z302 u15 15),Z3859,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1162,(R Z5267 u63 63),Z1162,Z1162⟩,⟨Z2061,(R Z7086 u95 95),Z2061,Z2061⟩,(R Z2880 u64 64)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4220,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5752 u63 63),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2273,(R (R Z7397 u64 64) u128 128),Z2273,Z2273⟩,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4633,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1750,Z6310,Z1750,Z1750⟩,⟨Z2583,Z7660,Z2583,Z2583⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3719,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),(R Z4869 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R (R (R Z6855 u64 64) u95 95) u128 128),Z1965,Z1965⟩,(R u117 Z2748 117)⟩,⟨⟨(R u4 Z346 4),Z3954,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),Z5540,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2081,(R Z7124 u46 46),Z2081,Z2081⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z580 68),Z4388,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1496 u95 95),(R Z5813 u63 63),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2330,Z7472,Z2330,Z2330⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z833,Z4681,Z833,Z833⟩,⟨Z1803,Z6486,Z1803,Z1803⟩,⟨Z2635,(R (R Z7696 u64 64) u128 128),Z2635,Z2635⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u27 27),Z4721,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1851 68),(R Z6673 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2690,Z7797,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z186 1),Z3778,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,(R (R Z4902 u63 63) u78 78),Z1105,Z1105⟩,⟨Z2010,Z6976,Z2010,Z2010⟩,(R u117 Z2784 117)⟩,⟨⟨(R u65 Z418 65),(R Z4028 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5662 u63 63),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2191,(R Z7168 u46 46),Z2191,Z2191⟩,(R u121 Z2973 121)⟩,⟨⟨(R u79 Z638 79),Z4489,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R (R (R Z1576 u15 15) u27 27) u32 32) u63 63),Z5854,(R (R (R (R Z1576 u15 15) u27 27) u32 32) u63 63),(R (R (R (R Z1576 u15 15) u27 27) u32 32) u63 63)⟩,⟨(R (R u47 (R Z2426 u15 15) 47) u63 63),(R (R (R Z7538 u64 64) u95 95) u128 128),(R (R u47 (R Z2426 u15 15) 47) u63 63),(R (R u47 (R Z2426 u15 15) 47) u63 63)⟩,(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4772 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z6743,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2710,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z249,Z3827,Z249,Z249⟩,⟨Z1129,(R Z5171 u63 63),Z1129,Z1129⟩,⟨Z2040,(R (R Z7052 u64 64) u128 128),Z2040,Z2040⟩,(R u117 Z2836 117)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4160,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1375 91),Z5722,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2240 u111 111),(R (R Z7306 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z676 u46 46),Z4589,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1694 65),(R (R Z6098 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,(R Z4823 u78 78),Z1018,Z1018⟩,⟨(R Z1946 u46 46),(R (R Z6817 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u79 Z316 79),Z3863,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1176 u95 95),Z5283,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2066,(R Z7091 u46 46),Z2066,Z2066⟩,Z2895⟩,⟨⟨Z546,Z4234,Z546,Z546⟩,⟨(R u91 Z1429 91),Z5794,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2278,(R (R Z7433 u64 64) u128 128),Z2278,Z2278⟩,Z3098⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4646 u63 63),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R Z1763 u106 106),Z6342,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2602,Z7671,Z2602,Z2602⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3729,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1070,(R (R Z4882 u63 63) u78 78),Z1070,Z1070⟩,⟨Z1971,(R (R Z6868 u64 64) u128 128),Z1971,Z1971⟩,(R u117 Z2752 117)⟩,⟨⟨(R u4 Z353 4),(R Z3977 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),Z5556,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7131,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z587 68),Z4394,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1500,Z5817,Z1500,Z1500⟩,⟨Z2346,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2346,Z2346⟩,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z849 65),Z4688,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z6494,Z1814,Z1814⟩,⟨Z2649,(R (R Z7726 u64 64) u128 128),Z2649,Z2649⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z948 91),(R Z4727 u63 63),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1859 68),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2696,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z207 65),Z3784,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1115,Z5104,Z1115,Z1115⟩,⟨(R Z2024 u111 111),(R (R Z7000 u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z427 65),(R Z4038 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u26 Z1290 26),Z5680,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2198,(R (R Z7237 u64 64) u128 128),Z2198,Z2198⟩,Z2999⟩,⟨⟨(R Z650 u78 78),Z4501,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1649 96),(R Z5862 u63 63),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u47 Z2463 47),(R (R Z7556 u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3319⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R Z4777 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),Z6764,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2716⟩,⟨⟨Z257,Z3833,Z257,Z257⟩,⟨Z1135,(R Z5182 u63 63),Z1135,Z1135⟩,⟨Z2047,(R (R Z7067 u64 64) u128 128),Z2047,Z2047⟩,(R u117 Z2846 117)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4177,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5731 u63 63),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u42 Z2244 42),(R (R Z7352 u64 64) u128 128),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3060⟩,⟨⟨(R u79 Z733 79),Z4613,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1706,Z6130,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7637,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3696,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R Z4842 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1950 u46 46),(R Z6825 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u79 Z327 79),Z3874,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1181 u95 95),(R Z5306 u63 63),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2071,Z7107,Z2071,Z2071⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z555 4),(R Z4249 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,Z5803,Z1447,Z1447⟩,⟨(R Z2290 u106 106),Z7448,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3102⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4665,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1782,Z6362,Z1782,Z1782⟩,⟨Z2609,(R (R Z7681 u64 64) u128 128),Z2609,Z2609⟩,Z3449⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3735,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1087,(R Z4887 u78 78),Z1087,Z1087⟩,⟨Z1975,(R (R Z6883 u64 64) u128 128),Z1975,Z1975⟩,(R u53 Z2756 53)⟩,⟨⟨(R u68 Z367 68),(R Z3993 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),(R Z5565 u63 63),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2934 121)⟩,⟨⟨Z595,Z4400,Z595,Z595⟩,⟨Z1508,(R Z5831 u63 63),Z1508,Z1508⟩,⟨Z2382,Z7502,Z2382,Z2382⟩,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u26 Z875 26),Z4693,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1818,Z6549,Z1818,Z1818⟩,⟨Z2661,(R (R Z7747 u64 64) u128 128),Z2661,Z2661⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z958 91),(R Z4751 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1864 68),Z6719,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2700,(R Z7828 u46 46),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z214 65),Z3797,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,Z5111,Z1119,Z1119⟩,⟨(R Z2028 u111 111),Z7010,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u53 Z2809 53)⟩,⟨⟨Z436,(R (R Z4046 u63 63) u78 78),Z436,Z436⟩,⟨(R u26 Z1300 26),(R Z5697 u63 63),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2219,(R Z7274 u46 46),Z2219,Z2219⟩,(R (R Z3024 u27 27) u63 63)⟩,⟨⟨Z657,(R Z4510 u63 63),Z657,Z657⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5870 u63 63),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2493,Z7567,Z2493,Z2493⟩,Z3333⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3647,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4781 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),Z6781,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2724 53)⟩,⟨⟨Z277,Z3840,Z277,Z277⟩,⟨Z1151,(R Z5191 u63 63),Z1151,Z1151⟩,⟨Z2057,(R Z7078 u46 46),Z2057,Z2057⟩,Z2859⟩,⟨⟨Z523,(R Z4186 u63 63),Z523,Z523⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5746 u63 63),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2252,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2252,Z2252⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4620 u63 63),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u42 Z1726 42),(R (R Z6165 u64 64) u128 128),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2573,(R (R Z7651 u64 64) u128 128),Z2573,Z2573⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3712,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R Z4852 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,Z6843,Z1959,Z1959⟩,(R u117 Z2743 117)⟩,⟨⟨(R u4 Z339 4),Z3878,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1192,Z5525,Z1192,Z1192⟩,⟨Z2077,(R (R Z7117 u64 64) u128 128),Z2077,Z2077⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z563 4),Z4373,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1472,Z5808,Z1472,Z1472⟩,⟨(R Z2294 u106 106),(R (R (R Z7460 u64 64) u95 95) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4672 u63 63),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1790,(R (R Z6400 u64 64) u128 128),Z1790,Z1790⟩,⟨Z2618,(R Z7688 u95 95),Z2618,Z2618⟩,Z3458⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3741,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1097,(R Z4891 u78 78),Z1097,Z1097⟩,⟨(R u47 Z1982 47),(R (R Z6916 u64 64) u128 128),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u68 Z377 68),(R Z4017 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1228 96),(R Z5571 u63 63),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u42 Z2151 42),Z7150,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z2938 121)⟩,⟨⟨Z609,Z4410,Z609,Z609⟩,⟨(R u26 Z1518 26),Z5838,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z7511 u64 64) u128 128),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3204⟩,⟨⟨Z891,(R Z4706 u63 63),Z891,Z891⟩,⟨(R u4 Z1828 4),(R (R Z6565 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,(R (R Z7758 u64 64) u128 128),Z2668,Z2668⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R Z4718 u63 63),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1837 4),(R (R Z6652 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2679,(R (R Z7768 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z176 1),Z3763,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1102,(R Z4898 u78 78),Z1102,Z1102⟩,⟨Z2004,(R (R Z6958 u64 64) u128 128),Z2004,Z2004⟩,(R u117 Z2781 117)⟩,⟨⟨(R u1 Z392 1),(R Z4024 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5585 u63 63),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z7162 u64 64) u128 128),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z622 u15 15),(R Z4418 u63 63),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1535,(R Z5849 u63 63),Z1535,Z1535⟩,⟨(R u47 Z2403 47),(R Z7522 u95 95),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z4766 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),Z6734,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2706,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨Z236,Z3808,Z236,Z236⟩,⟨Z1126,Z5158,Z1126,Z1126⟩,⟨Z2035,(R (R Z7030 u64 64) u128 128),Z2035,Z2035⟩,(R u117 Z2833 117)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4134,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,⟨(R (R u26 Z1313 26) u58 58),Z5717,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R Z2236 u111 111),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z3036 121)⟩,⟨⟨Z666,(R Z4550 u63 63),Z666,Z666⟩,⟨Z1680,Z6022,Z1680,Z1680⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3674,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4819 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,Z6796,Z1931,Z1931⟩,(R u53 Z2731 53)⟩,⟨⟨(R Z303 u15 15),Z3860,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1165,Z5280,Z1165,Z1165⟩,⟨Z2062,Z7087,Z2062,Z2062⟩,(R Z2881 u64 64)⟩,⟨⟨(R u79 Z532 79),Z4222,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5791,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2274,(R (R Z7410 u64 64) u128 128),Z2274,Z2274⟩,Z3086⟩,⟨⟨Z758,Z4637,Z758,Z758⟩,⟨(R Z1760 u106 106),Z6321,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2584 u58 58),(R Z7663 u46 46),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R Z4875 u63 63) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,Z6856,Z1966,Z1966⟩,(R u117 Z2749 117)⟩,⟨⟨(R u4 Z347 4),Z3963,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1212,(R Z5541 u63 63),Z1212,Z1212⟩,⟨Z2082,Z7126,Z2082,Z2082⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z581 68),Z4389,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1497 u95 95),Z5814,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2342 u111 111),(R (R Z7473 u64 64) u128 128),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z840 65),Z4682,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R (R Z6489 u64 64) u128 128),Z1805,Z1805⟩,⟨Z2639,(R (R (R Z7704 u64 64) u95 95) u128 128),Z2639,Z2639⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,Z4722,Z940,Z940⟩,⟨(R u68 Z1853 68),(R (R Z6685 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2693,(R (R Z7802 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z193 1),Z3780,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1110,(R (R Z4903 u63 63) u78 78),Z1110,Z1110⟩,⟨Z2013,(R Z6978 u46 46),Z2013,Z2013⟩,(R u117 Z2785 117)⟩,⟨⟨(R u65 Z421 65),(R Z4029 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5673,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2194 47),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u79 Z639 79),Z4490,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1643 96),(R Z5856 u63 63),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2454,Z7540,Z2454,Z2454⟩,(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z4773 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R Z6744 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2713⟩,⟨⟨Z250,Z3828,Z250,Z250⟩,⟨Z1130,Z5176,Z1130,Z1130⟩,⟨Z2042,Z7053,Z2042,Z2042⟩,(R u117 Z2843 117)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4165,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u91 Z1377 91),Z5723,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2241 u111 111),(R (R Z7319 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z677 u46 46),Z4595,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z6100 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R Z4824 u78 78),Z1023,Z1023⟩,⟨Z1947,Z6819,Z1947,Z1947⟩,(R u53 Z2736 53)⟩,⟨⟨(R u79 Z321 79),Z3866,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1177 u95 95),(R Z5284 u63 63),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2067,Z7093,Z2067,Z2067⟩,Z2901⟩,⟨⟨(R u4 Z548 4),Z4238,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1430 91),(R Z5795 u63 63),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2285,Z7439,Z2285,Z2285⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4648 u63 63),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R Z1764 u106 106),(R (R Z6345 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2606,(R (R Z7672 u64 64) u128 128),Z2606,Z2606⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3730,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1076,(R Z4883 u78 78),Z1076,Z1076⟩,⟨Z1972,(R (R Z6873 u64 64) u128 128),Z1972,Z1972⟩,Z2753⟩,⟨⟨(R u68 Z361 68),(R Z3978 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1217 96),Z5557,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2095 57),Z7132,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z589 68),Z4396,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u26 Z1505 26),Z5819,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2347 u111 111),(R (R Z7488 u64 64) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z859,(R Z4689 u63 63),Z859,Z859⟩,⟨Z1815,(R (R Z6532 u64 64) u128 128),Z1815,Z1815⟩,⟨Z2658,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2658,Z2658⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z952 91),(R Z4729 u63 63),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2697,(R (R Z7817 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z208 65),Z3786,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,Z5107,Z1116,Z1116⟩,⟨(R Z2025 u111 111),(R (R Z7005 u46 46) u95 95),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z428 65),(R Z4041 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u26 Z1291 26),(R Z5686 u63 63),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u47 Z2207 47),(R Z7253 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u57 Z3001 57)⟩,⟨⟨Z653,Z4502,Z653,Z653⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5865 u63 63),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2472,(R (R Z7560 u64 64) u128 128),Z2472,Z2472⟩,Z3321⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R Z4778 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1911 117),Z6769,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2717⟩,⟨⟨Z264,Z3835,Z264,Z264⟩,⟨Z1137,(R Z5186 u63 63),Z1137,Z1137⟩,⟨Z2052,Z7071,Z2052,Z2052⟩,(R u117 Z2847 117)⟩,⟨⟨(R Z515 u15 15),Z4178,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5737 u63 63),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u42 Z2245 42),Z7357,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3061⟩,⟨⟨(R u79 Z736 79),(R Z4617 u63 63),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1712,Z6140,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7641,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3707,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R Z4843 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1951,Z6827,Z1951,Z1951⟩,(R u117 Z2740 117)⟩,⟨⟨Z330,Z3875,Z330,Z330⟩,⟨Z1182,(R Z5309 u63 63),Z1182,Z1182⟩,⟨Z2072,Z7108,Z2072,Z2072⟩,Z2908⟩,⟨⟨(R u4 Z557 4),(R Z4250 u63 63),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,Z5804,Z1450,Z1450⟩,⟨(R Z2291 u106 106),(R Z7449 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u79 Z791 79),(R Z4669 u63 63),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1787,Z6370,Z1787,Z1787⟩,⟨Z2610,(R Z7683 u46 46),Z2610,Z2610⟩,Z3451⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3737,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1088,(R (R Z4888 u63 63) u78 78),Z1088,Z1088⟩,⟨Z1976,(R Z6897 u46 46),Z1976,Z1976⟩,(R u53 Z2757 53)⟩,⟨⟨(R u68 Z371 68),(R Z3996 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1223 96),Z5566,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2126 121),(R (R Z7141 u46 46) u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2935 121)⟩,⟨⟨Z599,Z4405,Z599,Z599⟩,⟨Z1509,(R Z5834 u63 63),Z1509,Z1509⟩,⟨Z2388,Z7506,Z2388,Z2388⟩,Z3201⟩,⟨⟨(R u26 Z879 26),Z4697,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u4 Z1822 4),Z6550,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z7749,Z2665,Z2665⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z961 91),(R Z4754 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,(R Z6727 u46 46),Z1871,Z1871⟩,⟨Z2701,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z218 65),Z3801,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1122,Z5113,Z1122,Z1122⟩,⟨(R Z2029 u111 111),(R (R Z7015 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u53 Z2810 53)⟩,⟨⟨Z440,(R (R Z4047 u63 63) u78 78),Z440,Z440⟩,⟨(R u26 Z1302 26),(R Z5701 u63 63),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2224,(R (R Z7277 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z3026 121)⟩,⟨⟨Z658,(R Z4511 u63 63),Z658,Z658⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5871 u63 63),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2495,(R Z7574 u46 46),Z2495,Z2495⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4782 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1919,Z6783,Z1919,Z1919⟩,(R u53 Z2725 53)⟩,⟨⟨(R Z279 u78 78),Z3854,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1156,(R Z5192 u63 63),Z1156,Z1156⟩,⟨Z2058,(R (R Z7081 u64 64) u128 128),Z2058,Z2058⟩,Z2865⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4187 u63 63),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5749 u63 63),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u42 Z2254 42),(R (R Z7387 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z4621,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R u42 Z1729 42),(R (R Z6168 u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2576,(R Z7653 u95 95),Z2576,Z2576⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3713,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R Z4855 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,(R Z6844 u46 46),Z1961,Z1961⟩,(R u117 Z2744 117)⟩,⟨⟨(R u4 Z340 4),Z3879,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1195,Z5526,Z1195,Z1195⟩,⟨Z2078,(R Z7119 u95 95),Z2078,Z2078⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z564 4),Z4376,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1479,Z5809,Z1479,Z1479⟩,⟨Z2295,Z7461,Z2295,Z2295⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u96 Z803 96),Z4673,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1796,Z6410,Z1796,Z1796⟩,⟨Z2622,Z7691,Z2622,Z2622⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3750,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1098,(R Z4892 u78 78),Z1098,Z1098⟩,⟨Z1984,Z6934,Z1984,Z1984⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z378 68),(R Z4018 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1231,Z5573,Z1231,Z1231⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z7151 u64 64) u128 128),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,(R u121 Z2939 121)⟩,⟨⟨Z618,Z4412,Z618,Z618⟩,⟨(R u26 Z1519 26),Z5839,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2398 u78 78),(R Z7513 u95 95),(R Z2398 u78 78),(R Z2398 u78 78)⟩,(R Z3205 u128 128)⟩,⟨⟨Z903,(R Z4707 u63 63),Z903,Z903⟩,⟨(R u4 Z1831 4),(R (R Z6566 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,(R Z7759 u46 46),Z2671,Z2671⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3551,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z916 u90 90),(R Z4719 u63 63),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1838 4),(R (R Z6670 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z180 1),Z3775,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1103,(R Z4899 u78 78),Z1103,Z1103⟩,⟨Z2007,(R Z6967 u46 46),Z2007,Z2007⟩,(R u117 Z2782 117)⟩,⟨⟨(R u1 Z398 1),(R Z4025 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5586 u63 63),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2189,(R Z7163 u46 46),Z2189,Z2189⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z623 u15 15),(R Z4420 u63 63),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u96 Z1541 96),(R Z5851 u63 63),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u47 Z2406 47),Z7525,(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3610,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R Z4767 u63 63) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),Z6738,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2707,(R (R Z7842 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨Z244,Z3809,Z244,Z244⟩,⟨Z1127,Z5163,Z1127,Z1127⟩,⟨Z2036,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2036,Z2036⟩,(R u117 Z2834 117)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4141,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨(R (R u26 Z1314 26) u58 58),Z5720,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R Z2237 u111 111),(R (R Z7292 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 Z3037 121)⟩,⟨⟨Z669,(R Z4551 u63 63),Z669,Z669⟩,⟨(R u65 Z1689 65),(R (R Z6028 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7596 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4820 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R Z6802 u46 46),Z1937,Z1937⟩,(R u53 Z2732 53)⟩,⟨⟨(R Z306 u15 15),Z3861,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1167,Z5281,Z1167,Z1167⟩,⟨Z2064,Z7089,Z2064,Z2064⟩,Z2882⟩,⟨⟨(R u91 Z535 91),Z4230,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5792,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2275,Z7428,Z2275,Z2275⟩,Z3092⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4638,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1761,Z6329,Z1761,Z1761⟩,⟨(R Z2585 u58 58),Z7665,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3726,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R Z4876 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R Z6859 u46 46),Z1968,Z1968⟩,(R u117 Z2750 117)⟩,⟨⟨(R u4 Z351 4),(R Z3970 u63 63),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),Z5552,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2083,(R (R Z7127 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z583 68),Z4392,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1498,(R Z5815 u63 63),Z1498,Z1498⟩,⟨(R Z2344 u111 111),(R (R Z7478 u64 64) u128 128),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z843 65),Z4685,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R (R Z6491 u64 64) u128 128),Z1808,Z1808⟩,⟨Z2645,(R (R Z7717 u64 64) u128 128),Z2645,Z2645⟩,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u27 27),(R Z4725 u63 63),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1854 68),(R (R Z6687 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2694,(R Z7804 u46 46),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z202 65),Z3782,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,(R Z5072 u63 63),Z1113,Z1113⟩,⟨Z2016,(R (R Z6981 u64 64) u128 128),Z2016,Z2016⟩,(R u117 Z2786 117)⟩,⟨⟨(R u65 Z422 65),(R Z4033 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5676,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2195 47),(R (R Z7172 u64 64) u128 128),(R u47 Z2195 47),(R u47 Z2195 47)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u79 Z640 79),Z4493,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1644 96),(R Z5859 u63 63),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u47 Z2459 47),(R Z7542 u46 46),(R u47 Z2459 47),(R u47 Z2459 47)⟩,(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3621,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z4775 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),(R (R Z6747 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2714⟩,⟨⟨Z251,Z3829,Z251,Z251⟩,⟨Z1131,(R Z5177 u63 63),Z1131,Z1131⟩,⟨Z2044,Z7058,Z2044,Z2044⟩,(R u117 Z2844 117)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4166,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u91 Z1381 91),(R Z5724 u63 63),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,(R (R Z7342 u64 64) u128 128),Z2242,Z2242⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z678 u46 46),Z4598,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1700 65),Z6114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7632 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4825 u63 63) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1948 u46 46),Z6821,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u79 Z322 79),Z3868,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1179 u95 95),(R Z5291 u63 63),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2068,(R (R Z7094 u64 64) u128 128),Z2068,Z2068⟩,Z2904⟩,⟨⟨(R u4 Z551 4),Z4242,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1438 96),Z5798,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2287,Z7442,Z2287,Z2287⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4653,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1765,(R (R Z6346 u64 64) u128 128),Z1765,Z1765⟩,⟨Z2607,(R Z7674 u46 46),Z2607,Z2607⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3732,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1079,(R Z4884 u78 78),Z1079,Z1079⟩,⟨Z1973,(R (R Z6877 u64 64) u128 128),Z1973,Z1973⟩,(R u53 Z2754 53)⟩,⟨⟨(R u68 Z365 68),(R Z3982 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1218,(R Z5558 u63 63),Z1218,Z1218⟩,⟨(R u121 Z2121 121),(R Z7133 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z590 68),Z4397,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u26 Z1506 26),(R Z5822 u63 63),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2376,(R (R Z7500 u64 64) u128 128),Z2376,Z2376⟩,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z864,(R Z4690 u63 63),Z864,Z864⟩,⟨Z1816,Z6542,Z1816,Z1816⟩,⟨Z2659,(R (R Z7732 u64 64) u128 128),Z2659,Z2659⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z954 91),(R Z4730 u63 63),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1862 68),(R (R Z6710 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2698,Z7818,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z212 65),Z3787,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,Z5108,Z1117,Z1117⟩,⟨Z2026,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2026,Z2026⟩,Z2806⟩,⟨⟨(R u65 Z430 65),(R Z4042 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u26 Z1294 26),(R Z5692 u63 63),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2213,(R (R Z7256 u64 64) u128 128),Z2213,Z2213⟩,(R u57 Z3002 57)⟩,⟨⟨Z654,Z4505,Z654,Z654⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5867 u63 63),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3323⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R Z4779 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R Z6775 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2718⟩,⟨⟨(R Z275 u78 78),Z3837,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1140,Z5188,Z1140,Z1140⟩,⟨Z2055,Z7072,Z2055,Z2055⟩,(R u117 Z2848 117)⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4182,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5742 u63 63),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u42 Z2246 42),(R Z7358 u46 46),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3062⟩,⟨⟨(R u79 Z742 79),(R Z4618 u63 63),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u42 Z1720 42),(R Z6153 u46 46),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7642 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3708,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1041 53),(R Z4845 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1952,(R (R Z6828 u64 64) u128 128),Z1952,Z1952⟩,(R u117 Z2741 117)⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨Z1186,(R Z5311 u63 63),Z1186,Z1186⟩,⟨Z2073,Z7112,Z2073,Z2073⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z560 4),(R Z4251 u63 63),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1459,(R Z5806 u63 63),Z1459,Z1459⟩,⟨(R Z2292 u106 106),(R (R Z7452 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4670 u63 63),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1788,Z6372,Z1788,Z1788⟩,⟨Z2611,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2611,Z2611⟩,Z3454⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3738,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1090,(R Z4889 u78 78),Z1090,Z1090⟩,⟨Z1977,(R (R Z6900 u64 64) u128 128),Z1977,Z1977⟩,(R u53 Z2758 53)⟩,⟨⟨(R u68 Z372 68),(R Z4001 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1224,Z5568,Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2936 121)⟩,⟨⟨Z605,Z4408,Z605,Z605⟩,⟨Z1510,(R Z5836 u63 63),Z1510,Z1510⟩,⟨(R Z2395 u106 106),(R Z7508 u46 46),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3202⟩,⟨⟨(R u26 Z882 26),Z4701,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u4 Z1825 4),(R Z6553 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,(R (R Z7753 u64 64) u128 128),Z2666,Z2666⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,(R Z4761 u78 78),Z966,Z966⟩,⟨(R u53 Z1874 53),(R (R Z6730 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2703,(R (R Z7832 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u65 Z219 65),Z3803,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1123,(R Z5114 u63 63),Z1123,Z1123⟩,⟨Z2030,(R Z7018 u46 46),Z2030,Z2030⟩,(R u53 Z2818 53)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),(R (R Z4048 u63 63) u78 78),(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,⟨(R u26 Z1305 26),(R Z5704 u63 63),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2225,(R Z7279 u46 46),Z2225,Z2225⟩,(R u121 Z3027 121)⟩,⟨⟨Z660,Z4533,Z660,Z660⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5872 u63 63),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2498,Z7576,Z2498,Z2498⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3670,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4783 u63 63) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,Z6787,Z1924,Z1924⟩,(R u53 Z2726 53)⟩,⟨⟨(R Z280 u78 78),Z3856,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1158,(R Z5234 u63 63),Z1158,Z1158⟩,⟨Z2059,Z7083,Z2059,Z2059⟩,Z2869⟩,⟨⟨(R u79 Z526 79),Z4206,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1394,Z5750,Z1394,Z1394⟩,⟨(R u42 Z2255 42),(R (R Z7391 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z4625,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨Z1735,Z6206,Z1735,Z1735⟩,⟨(R Z2581 u58 58),(R (R Z7656 u46 46) u95 95),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3715,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),(R Z4857 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R (R Z6847 u64 64) u128 128),Z1963,Z1963⟩,(R u117 Z2745 117)⟩,⟨⟨(R u4 Z341 4),Z3881,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),(R Z5531 u63 63),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2079,Z7122,Z2079,Z2079⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z566 4),Z4377,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1481,(R Z5810 u63 63),Z1481,Z1481⟩,⟨(R Z2320 u46 46),Z7466,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u1 Z814 1),Z4674,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,Z6453,Z1797,Z1797⟩,⟨Z2623,Z7692,Z2623,Z2623⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3756,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1099,(R (R Z4893 u63 63) u78 78),Z1099,Z1099⟩,⟨(R u47 Z1985 47),Z6940,(R u47 Z1985 47),(R u47 Z1985 47)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z379 68),(R Z4021 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R Z5576 u63 63),Z1235,Z1235⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z7152,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,(R u121 Z2940 121)⟩,⟨⟨Z619,Z4413,Z619,Z619⟩,⟨Z1520,(R Z5842 u63 63),Z1520,Z1520⟩,⟨(R (R Z2399 u78 78) u106 106),Z7516,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z911 u90 90),(R Z4708 u63 63),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1833 4),(R (R Z6568 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,(R (R Z7762 u64 64) u128 128),Z2673,Z2673⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z4720 u63 63),Z917,Z917⟩,⟨(R u68 Z1848 68),(R (R Z6672 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2684,(R (R (R Z7796 u64 64) u95 95) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z181 1),Z3776,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1104,(R (R Z4900 u63 63) u78 78),Z1104,Z1104⟩,⟨Z2009,(R (R Z6970 u64 64) u128 128),Z2009,Z2009⟩,(R u117 Z2783 117)⟩,⟨⟨(R u65 Z415 65),(R Z4026 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5654,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u47 Z2190 47),(R (R Z7166 u64 64) u128 128),(R u47 Z2190 47),(R u47 Z2190 47)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u79 Z637 79),Z4481,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5852 u63 63),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u47 Z2412 47),(R (R Z7530 u64 64) u128 128),(R u47 Z2412 47),(R u47 Z2412 47)⟩,(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4770 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1893,Z6740,Z1893,Z1893⟩,⟨Z2709,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z248,Z3823,Z248,Z248⟩,⟨Z1128,(R Z5164 u63 63),Z1128,Z1128⟩,⟨Z2038,(R (R Z7036 u64 64) u128 128),Z2038,Z2038⟩,(R u117 Z2835 117)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4157,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 Z1370 91),Z5721,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2238 u111 111),Z7297,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z675 u46 46),(R Z4552 u63 63),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1692 65),Z6094,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7601 u46 46) u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3677,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4822 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1945 u46 46),(R (R Z6805 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2733 53)⟩,⟨⟨(R u79 Z315 79),Z3862,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1174,Z5282,Z1174,Z1174⟩,⟨Z2065,Z7090,Z2065,Z2065⟩,(R Z2883 u64 64)⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4233,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5793,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2276,(R Z7430 u46 46),Z2276,Z2276⟩,Z3094⟩,⟨⟨(R Z780 u15 15),Z4641,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1762 u106 106),(R Z6333 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2601,(R (R Z7666 u64 64) u128 128),Z2601,Z2601⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3727,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z4879 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,(R (R Z6862 u64 64) u128 128),Z1970,Z1970⟩,(R u117 Z2751 117)⟩,⟨⟨(R u4 Z352 4),(R Z3971 u63 63),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1215,Z5555,Z1215,Z1215⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7128 u95 95),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u68 Z586 68),Z4393,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1499 u95 95),(R Z5816 u63 63),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2345 u111 111),(R (R Z7482 u64 64) u128 128),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3158⟩,⟨⟨(R u65 Z845 65),Z4686,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,(R (R Z6492 u64 64) u128 128),Z1813,Z1813⟩,⟨Z2646,(R (R Z7722 u64 64) u128 128),Z2646,Z2646⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z945 91),(R Z4726 u63 63),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1857 68),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2695,(R (R Z7807 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z206 65),Z3783,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,Z5103,Z1114,Z1114⟩,⟨Z2022,(R (R Z6991 u64 64) u128 128),Z2022,Z2022⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z424 65),(R Z4037 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u26 Z1289 26),(R Z5679 u63 63),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u47 Z2196 47),(R (R Z7201 u64 64) u128 128),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R (R Z2998 u90 90) u106 106)⟩,⟨⟨(R u79 Z641 79),Z4497,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1646 96),(R Z5861 u63 63),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u47 Z2461 47),(R (R Z7551 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3317⟩⟩,⟨⟨⟨Z35,Z3629,Z35,Z35⟩,⟨(R u4 Z987 4),(R Z4776 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),(R (R Z6763 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2715⟩,⟨⟨Z254,Z3830,Z254,Z254⟩,⟨Z1134,Z5181,Z1134,Z1134⟩,⟨Z2046,(R Z7064 u46 46),Z2046,Z2046⟩,(R u117 Z2845 117)⟩,⟨⟨Z493,Z4169,Z493,Z493⟩,⟨(R u91 Z1387 91),Z5730,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u42 Z2243 42),Z7351,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3052⟩,⟨⟨(R u79 Z732 79),Z4601,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1703 65),Z6126,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7633,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4838 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1949 u46 46),Z6823,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u117 Z2738 117)⟩,⟨⟨Z323,Z3873,Z323,Z323⟩,⟨(R Z1180 u95 95),(R Z5297 u63 63),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2070,(R (R Z7106 u64 64) u128 128),Z2070,Z2070⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z554 4),Z4246,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1439 96),(R Z5801 u63 63),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2289 u106 106),(R (R Z7443 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z784 u32 32),Z4663,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1771,Z6358,Z1771,Z1771⟩,⟨Z2608,(R (R Z7677 u64 64) u128 128),Z2608,Z2608⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3733,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1084,(R Z4885 u78 78),Z1084,Z1084⟩,⟨Z1974,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1974,Z1974⟩,(R u53 Z2755 53)⟩,⟨⟨(R u68 Z366 68),(R Z3984 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),Z5559,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2123 121),Z7135,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z592 68),Z4398,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u26 Z1507 26),(R Z5827 u63 63),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2377,Z7501,Z2377,Z2377⟩,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u26 Z873 26),(R Z4692 u63 63),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1817,Z6546,Z1817,Z1817⟩,⟨Z2660,(R (R (R Z7740 u64 64) u95 95) u128 128),Z2660,Z2660⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z956,(R Z4732 u63 63),Z956,Z956⟩,⟨(R u68 Z1863 68),Z6716,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2699,(R (R Z7822 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z213 65),Z3789,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,Z5109,Z1118,Z1118⟩,⟨(R Z2027 u111 111),Z7009,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z431 65),(R (R Z4045 u63 63) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u26 Z1299 26),Z5694,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2217,(R (R Z7271 u64 64) u128 128),Z2217,Z2217⟩,(R u57 Z3013 57)⟩,⟨⟨Z655,(R Z4509 u63 63),Z655,Z655⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5868 u63 63),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2491,(R (R Z7566 u64 64) u128 128),Z2491,Z2491⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3645,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4780 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),(R (R Z6778 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2722 53)⟩,⟨⟨(R Z276 u78 78),Z3839,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1146,(R Z5189 u63 63),Z1146,Z1146⟩,⟨Z2056,Z7077,Z2056,Z2056⟩,Z2857⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4185 u63 63),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1391 91),Z5745,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2248,(R (R Z7361 u64 64) u128 128),Z2248,Z2248⟩,Z3072⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4619 u63 63),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u42 Z1723 42),Z6162,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2560,Z7644,Z2560,Z2560⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3710,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R (R Z4848 u63 63) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,Z6837,Z1954,Z1954⟩,(R u117 Z2742 117)⟩,⟨⟨(R u4 Z335 4),Z3877,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1189,(R Z5312 u63 63),Z1189,Z1189⟩,⟨Z2076,(R Z7114 u46 46),Z2076,Z2076⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z561 4),(R Z4252 u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,Z5807,Z1469,Z1469⟩,⟨Z2293,(R (R Z7457 u46 46) u95 95),Z2293,Z2293⟩,Z3105⟩,⟨⟨(R u79 Z793 79),(R Z4671 u63 63),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1789,Z6394,Z1789,Z1789⟩,⟨Z2613,(R (R Z7687 u64 64) u128 128),Z2613,Z2613⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3739,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1093,(R Z4890 u78 78),Z1093,Z1093⟩,⟨Z1978,(R Z6913 u46 46),Z1978,Z1978⟩,(R u53 Z2759 53)⟩,⟨⟨(R u68 Z373 68),(R Z4002 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1226 96),Z5570,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2131 u106 106),(R Z7148 u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2937 121)⟩,⟨⟨Z607,Z4409,Z607,Z607⟩,⟨(R u26 Z1517 26),(R Z5837 u63 63),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7510,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3203⟩,⟨⟨Z887,(R Z4705 u63 63),Z887,Z887⟩,⟨(R u4 Z1827 4),Z6562,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,Z7754,Z2667,Z2667⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R Z4764 u78 78),Z970,Z970⟩,⟨(R u53 Z1879 53),Z6732,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2704,(R Z7833 u46 46),Z2704,Z2704⟩⟩,⟨⟨Z225,Z3805,Z225,Z225⟩,⟨Z1124,(R Z5137 u63 63),Z1124,Z1124⟩,⟨Z2032,(R (R Z7021 u64 64) u128 128),Z2032,Z2032⟩,(R u53 Z2819 53)⟩,⟨⟨(R u26 Z452 26),Z4122,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z5706 u63 63),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2230,(R (R Z7282 u64 64) u128 128),Z2230,Z2230⟩,(R u121 Z3028 121)⟩,⟨⟨Z663,Z4545,Z663,Z663⟩,⟨Z1659,Z6009,Z1659,Z1659⟩,⟨(R Z2502 u111 111),(R (R Z7577 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3671,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4814 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1925,(R Z6789 u46 46),Z1925,Z1925⟩,(R u53 Z2728 53)⟩,⟨⟨Z281,Z3858,Z281,Z281⟩,⟨Z1161,(R Z5257 u63 63),Z1161,Z1161⟩,⟨Z2060,Z7085,Z2060,Z2060⟩,Z2878⟩,⟨⟨(R u91 Z529 91),Z4218,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u26 Z1409 26),(R Z5751 u63 63),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2267,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2267,Z2267⟩,(R Z3076 u58 58)⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4629,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨Z1744,Z6214,Z1744,Z1744⟩,⟨(R Z2582 u58 58),(R (R (R Z7659 u64 64) u95 95) u128 128),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3716,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),(R (R Z4858 u63 63) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1964,(R (R Z6852 u46 46) u95 95),Z1964,Z1964⟩,(R u117 Z2747 117)⟩,⟨⟨(R u4 Z345 4),Z3939,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),Z5533,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2080,Z7123,Z2080,Z2080⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z577 68),Z4380,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1495 u95 95),Z5812,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2328,(R (R Z7467 u64 64) u128 128),Z2328,Z2328⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u1 Z823 1),Z4678,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1802,(R Z6457 u95 95),Z1802,Z1802⟩,⟨Z2634,(R Z7693 u46 46),Z2634,Z2634⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3757,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1100,(R Z4895 u78 78),Z1100,Z1100⟩,⟨(R u47 Z1986 47),(R Z6942 u46 46),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u53 Z2763 53)⟩,⟨⟨Z384,(R Z4022 u78 78),Z384,Z384⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5580 u63 63),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z7157 u64 64) u128 128),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z620 u15 15),Z4414,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1528 96),(R Z5846 u63 63),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7520,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R Z3207 u128 128)⟩,⟨⟨Z913,Z4713,Z913,Z913⟩,⟨(R u4 Z1834 4),(R Z6594 u95 95),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,(R Z7764 u46 46),Z2677,Z2677⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31652 ok31652)
