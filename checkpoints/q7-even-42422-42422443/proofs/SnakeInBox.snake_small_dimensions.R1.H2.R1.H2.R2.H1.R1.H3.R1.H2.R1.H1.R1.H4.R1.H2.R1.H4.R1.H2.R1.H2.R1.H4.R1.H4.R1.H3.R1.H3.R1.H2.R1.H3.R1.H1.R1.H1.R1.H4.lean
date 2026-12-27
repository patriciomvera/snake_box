import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s30852 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260741) (lf 1022439175163199568) (lf 90117)) (node (lf 3825606697) (lf 1035940073407561804) (lf 3825606697) (lf 3825606697)) (node (lf 62127843434573) (lf 119852807913516) (lf 62127843434573) (lf 62127843434573)) (node (lf 109412288176133264657432618) (lf 1008923972597448790) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1384593) (lf 3506547) (lf 91268994875406) (lf 1384593)) (node (lf 132503030849705) (lf 1144034161046044762) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976533143) (lf 9371972905825460846638) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367650955440) (lf 1022431474018287628) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5570224147) (lf 15301640197) (lf 7305793441184017317910) (lf 5570224147)) (node (lf 32439015923739) (lf 12214255668) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 963870384137617462) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872496543863466033208) (lf 16845553686) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805747853) (lf 112159112134708) (lf 7969885243834116915238) (lf 10805747853)) (node (lf 1646665) (lf 16107044948) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 981896877275037772) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227925) (lf 1022425978204897318) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3359063) (lf 6493893502061884063756) (lf 1335431)) (node (lf 3959791659) (lf 126452763508814) (lf 3959791659) (lf 3959791659)) (node (lf 1080987069898653896) (lf 1144037459110920236) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584194661) (lf 9372063002007264231514) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 3539325) (lf 6789077440436839301140) (lf 11476787339)) (node (lf 11363716797751741530148) (lf 1080990363332509798) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 66526963769429) (lf 1035940071326974004) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056439) (lf 1022413881966198798) (lf 2056439) (lf 2056439))) (node (node (lf 10256632912558071889926) (lf 1015815) (lf 90170691190816) (lf 10256632912558071889926)) (node (lf 139650796011694) (lf 12214452278) (lf 139650796011694) (lf 139650796011694)) (node (lf 1144037465621479638) (lf 112155823800378) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1040507) (lf 747685505717813280) (lf 1040507) (lf 1040507))) (node (node (lf 1843361) (lf 918834384642424837) (lf 118759067680816) (lf 1843361)) (node (lf 14564270277) (lf 136354072559706) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 123151745450062) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244321) (lf 1130512369932877872) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1613957) (lf 3514795) (lf 7674566187574735667212) (lf 1613957)) (node (lf 34637770743823) (lf 125351037140999) (lf 34637770743823) (lf 34637770743823)) (node (lf 5973385299) (lf 819750798014988334) (lf 5973385299) (lf 5973385299)) (node (lf 8523751535) (lf 1117018060235931748) (lf 8523751535) (lf 8523751535))) (node (node (lf 79174434898054) (lf 139647037456389) (lf 96766955749396) (lf 79174434898054)) (node (lf 105015777091751) (lf 139647037456508) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008925627905540248) (lf 117656066375732) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566549) (lf 891794096724164628) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893719) (lf 123154362794028) (lf 104464342564896) (lf 5972893719)) (node (lf 14161584323) (lf 15033172026) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 1008926169741606970) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443547838) (lf 1044923081460310048) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88255274378863047984037892) (lf 1080963975053443126) (lf 118760007204926) (lf 88255274378863047984037892)) (node (lf 5167996941) (lf 15436054630) (lf 5167996941) (lf 5167996941)) (node (lf 132506789404901) (lf 1117019159478976590) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522861) (lf 1022435875017654328) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598021) (lf 3391851) (lf 127552744914956) (lf 598021)) (node (lf 8781505959783715651750) (lf 1026938369496236039) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 95665833754670) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 1022395190134030348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 638981) (lf 8191075027137100775446) (lf 10805715087)) (node (lf 31339772813353) (lf 17046683692) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020317460381850) (lf 8486421108292781178934) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 7986798647) (lf 1022413882503069718) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 963865986829303854) (lf 8560172045895129923620) (lf 14564139161)) (node (lf 1026932878448541828) (lf 139651667968076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 1117004865827618892) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 972867686110003236) (lf 3260681) (lf 3260681))) (node (node (lf 127005338427555) (lf 125353251864634) (lf 122059750096976) (lf 127005338427555)) (node (lf 8707800064226900869260) (lf 123151745187884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063144) (lf 125352647884884) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473719) (lf 972885278296047684) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 13959651408) (lf 155659)) (node (lf 11879653543) (lf 1117004866834595916) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434513) (lf 8322187308) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941707) (lf 1035945570361720918) (lf 1941707) (lf 1941707))) (node (node (lf 1646761) (lf 3408249) (lf 8560117990604973473806) (lf 1646761)) (node (lf 16174686377) (lf 1144037459580928096) (lf 16174686377) (lf 16174686377)) (node (lf 8191327264458147414166) (lf 9372062977818008420398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974947) (lf 1044959917515800588) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 15435874311) (lf 108861718052886) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 688180) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701911) (lf 1008906380411404342) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238745) (lf 747682207182929946) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 87971266199692) (lf 8926167092) (lf 122056931524646) (lf 87971266199692)) (node (lf 7047028807) (lf 119861129461846) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 9371954907919625748556) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162391) (lf 1022439172344627238) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3490135) (lf 6051198665889813790732) (lf 1597579)) (node (lf 95668988559498) (lf 136348368306254) (lf 95668988559498) (lf 95668988559498)) (node (lf 1080987069898621072) (lf 1144040757645852716) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8389501029) (lf 1026943868665102432) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7674539170375017906196) (lf 7453250302387237781643)) (node (lf 34638441930803) (lf 126452763689062) (lf 34638441930803) (lf 34638441930803)) (node (lf 103971162662587912732344344) (lf 8322138164) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056403) (lf 1130512367651176462) (lf 2056403) (lf 2056403))) (node (node (lf 10256777044238822162438) (lf 17046757502) (lf 91270202834976) (lf 10256777044238822162438)) (node (lf 12819308721) (lf 123157516910646) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 119852807864378) (lf 1843297) (lf 1843297)) (node (lf 2056411) (lf 828750299010629664) (lf 2056411) (lf 2056411))) (node (node (lf 2617548835) (lf 100064618463286) (lf 104465953177656) (lf 2617548835)) (node (lf 15638143177) (lf 126458870415456) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 981902372551442510) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 1130525564072607792) (lf 3178789) (lf 3178789)))) (node (node (node (lf 319495) (lf 3457381) (lf 7674638245168773726220) (lf 319495)) (node (lf 91277957943849737030778894) (lf 126452897726548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704933397) (lf 95665833590830) (lf 5704933397) (lf 5704933397)) (node (lf 7449927759) (lf 1080990362728530022) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 11678031918) (lf 107762072190996) (lf 1187857)) (node (lf 105015642841255) (lf 475180) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454455960) (lf 1080987063388209204) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7852433461) (lf 1130525562193559572) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825475609) (lf 8926494764) (lf 114359947362336) (lf 3825475609)) (node (lf 1613893) (lf 16643981370) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 123153624596538) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195139) (lf 16845635616) (lf 3195139) (lf 3195139))) (node (node (lf 1026913085091496068) (lf 1144014369366392837) (lf 8560181070686570725444) (lf 1026913085091496068)) (node (lf 5167947789) (lf 139654083887216) (lf 5167947789) (lf 5167947789)) (node (lf 132506789404873) (lf 1008926169741606996) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457327) (lf 1044936275599843384) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598057) (lf 3539307) (lf 7305586271203111387150) (lf 598057)) (node (lf 8781505959233624260750) (lf 1117010364258517078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 1026916379263664174) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510795824) (lf 1022405085738827788) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 1089620) (lf 7305658333195195957270) (lf 11879456909)) (node (lf 66524279119897) (lf 112161863598126) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389402715) (lf 981884780365332534) (lf 8389402715) (lf 8389402715)) (node (lf 16712130775) (lf 882787996981035030) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738707979) (lf 1035923580733145134) (lf 122056797306916) (lf 50031738707979)) (node (lf 56630151028807) (lf 15033172046) (lf 56630151028807) (lf 56630151028807)) (node (lf 64328745918533) (lf 1008918473160163404) (lf 64328745918533) (lf 64328745918533)) (node (lf 3195149) (lf 1044959919126413348) (lf 3195149) (lf 3195149))) (node (node (lf 8486285992611741450374) (lf 9060712506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 1008906378532012076) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052578913616040) (lf 126452159529044) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309881) (lf 16845930564) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548883) (lf 3440975) (lf 1044959922616074328) (lf 548883)) (node (lf 12416524453) (lf 1144026463994478597) (lf 12416524453) (lf 12416524453)) (node (lf 101553901350691461164236816) (lf 1008926169741606956) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958091) (lf 8855446081551400173658) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 3187075) (lf 107761669537806) (lf 1812045835)) (node (lf 3691421747) (lf 1117018060839911524) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1144014369366392884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811059) (lf 675618016075104270) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 16107044871) (lf 127553416003606) (lf 12013756563)) (node (lf 69823216705591) (lf 15301640244) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 9371972910223507357750) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121531563521933528) (lf 1022421579353014298) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 158336117121048) (lf 125351036878855) (lf 101166881374256) (lf 158336117121048)) (node (lf 5973352521) (lf 131955757547606) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777095) (lf 1026932873548824652) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293463) (lf 15235072038) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7674521151578461880332) (lf 7158066364012550996100)) (node (lf 90673421184014633310388236) (lf 139646903238734) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107603027) (lf 918829986595897390) (lf 6107603027) (lf 6107603027)) (node (lf 8389500973) (lf 9371981940512506298464) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797121270329483268) (lf 1105925) (lf 7231844334202947633172) (lf 9887797121270329483268)) (node (lf 31339772698647) (lf 1144040758250029158) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 125351037141044) (lf 123709622509769) (lf 123709622509769)) (node (lf 1728691) (lf 1130525561790906382) (lf 1728691) (lf 1728691))) (node (node (lf 963853893275631750) (lf 8925954092) (lf 8560081971703559094304) (lf 963853893275631750)) (node (lf 1515681) (lf 136351656640566) (lf 1515681) (lf 1515681)) (node (lf 53332690018385) (lf 119852807913530) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902529086) (lf 891800693793931296) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476983971) (lf 963870384741597238) (lf 8560226100085774745656) (lf 11476983971)) (node (lf 13758980291) (lf 139653010145376) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 1144031961552699470) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 11812167728) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3424615) (lf 8191183108030599725068) (lf 1368199)) (node (lf 105015240155303) (lf 136347495596039) (lf 105015240155303) (lf 105015240155303)) (node (lf 5973385237) (lf 8265060175009817395246) (lf 5973385237) (lf 5973385237)) (node (lf 7449731119) (lf 1144040757646032998) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 1105972) (lf 127553281785876) (lf 5435957263)) (node (lf 135801968320663) (lf 14362001452) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107521051) (lf 131949717749812) (lf 6107521051) (lf 6107521051)) (node (lf 8523817079) (lf 693636812631130134) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 95666437521454) (lf 7231871364596804927524) (lf 10805780631)) (node (lf 97926681079912863791333380) (lf 13690896460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709555343520) (lf 1144039658134208570) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326211) (lf 1022413883442593828) (lf 3326211) (lf 3326211))) (node (node (lf 56628540203047) (lf 112159112134714) (lf 122058944790596) (lf 56628540203047)) (node (lf 114912724082829) (lf 95661001654316) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 1026943867054456916) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260721) (lf 16845832248) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253511) (lf 3441009) (lf 6493974567954688507918) (lf 1253511)) (node (lf 62125695688721) (lf 1008926172358901850) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441748119) (lf 963865986091106350) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856721) (lf 1022408384273760268) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14027202705) (lf 14362386518) (lf 7674638250666331865110) (lf 14027202705)) (node (lf 11511308765289616048152) (lf 119858445107246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510256205) (lf 1080963973643878454) (lf 6510256205) (lf 6510256205)) (node (lf 17114783927) (lf 1022431474689376278) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111115) (lf 95666438111278) (lf 96768163708966) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 16643981390) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132933) (lf 1117004865827668044) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326221) (lf 792724800526483494) (lf 3326221) (lf 3326221))) (node (node (lf 1384489) (lf 112155823800325) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 8321974316) (lf 43435743043599) (lf 43435743043599)) (node (lf 893003) (lf 1144046255204073556) (lf 893003) (lf 893003)) (node (lf 3473723) (lf 1022439174492110918) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 16846143582) (lf 1335429)) (node (lf 15637881001) (lf 117656804573262) (lf 15637881001) (lf 15637881001)) (node (lf 123709085556881) (lf 1144034160575987756) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056395) (lf 9371972930014716657754) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 3416479) (lf 118756785979406) (lf 9597722763)) (node (lf 12282388627) (lf 125353386279012) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 112155421147188) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056437) (lf 1022405085873045518) (lf 2056437) (lf 2056437))) (node (node (lf 10182981044251920580612) (lf 16643981319) (lf 7674674281662374150170) (lf 10182981044251920580612)) (node (lf 12819292335) (lf 1015860) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862871) (lf 9372026953419035902006) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531562716496056) (lf 1044919782925426714) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1319065) (lf 136347495333895) (lf 107763951239216) (lf 1319065)) (node (lf 14027399367) (lf 123159932829786) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394310) (lf 9371981929517390020684) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244315) (lf 855780692867924016) (lf 3244315) (lf 3244315)))) (node (node (node (lf 565253) (lf 3195229) (lf 6125039685380314759180) (lf 565253)) (node (lf 26941189349391) (lf 123154228576340) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134467) (lf 95665833541678) (lf 14430134467) (lf 14430134467)) (node (lf 15906676941) (lf 1035953266943115364) (lf 15906676941) (lf 15906676941))) (node (node (lf 43433863553039) (lf 9060384773) (lf 7305649324896429572116) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 136348368339064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043033) (lf 8322187316) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131109) (lf 1022405086275698708) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 8926167084) (lf 7969822190140798730272) (lf 1253401)) (node (lf 1597507) (lf 639034) (lf 1597507) (lf 1597507)) (node (lf 6510288929) (lf 8322187322) (lf 6510288929) (lf 6510288929)) (node (lf 140204310257855) (lf 1022435873407041568) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1351717) (lf 1008906381149601846) (lf 122058139484216) (lf 1351717)) (node (lf 14698504331) (lf 15301836900) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642281) (lf 1026943867054456910) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 891813887933464632) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335879) (lf 3260777) (lf 107761535320076) (lf 335879)) (node (lf 105015105872015) (lf 8322187271) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974708232082422267924) (lf 95663149400110) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718439) (lf 137999715950628) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 1089594) (lf 6789122477532624715798) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 15435874348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 100063880101942) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523800679) (lf 747680008159674390) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 95666437734446) (lf 96768029491236) (lf 12416393365)) (node (lf 125907840344261) (lf 126457528238156) (lf 125907840344261) (lf 125907840344261)) (node (lf 811075) (lf 139646433460282) (lf 811075) (lf 811075)) (node (lf 3383707) (lf 1130507971080994852) (lf 3383707) (lf 3383707))) (node (node (lf 100617059377319) (lf 8926167098) (lf 8560289158177139441734) (lf 100617059377319)) (node (lf 130306155323533) (lf 95663149137964) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899561) (lf 1144037459110920276) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424565) (lf 12751495230) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253509) (lf 3359091) (lf 6125057700878335901710) (lf 1253509)) (node (lf 91882494582086001678942224) (lf 119855089664005) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 8855446057362144362542) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 855760901658624012) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812111379) (lf 14630838362) (lf 8560117995003019984918) (lf 1812111379)) (node (lf 136901614297257) (lf 131953073193006) (lf 136901614297257) (lf 136901614297257)) (node (lf 1567305452923551820) (lf 1144014369366638646) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 2039929) (lf 1130525562327777302) (lf 2039929) (lf 2039929))) (node (node (lf 1319067) (lf 1144009971924451374) (lf 7674701309857208188966) (lf 1319067)) (node (lf 1035937878814244998) (lf 14630469716) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108474179749) (lf 9371909871923351961676) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260687) (lf 1022421580158320678) (lf 3260687) (lf 3260687))) (node (node (lf 7046766631) (lf 981896877879017548) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929432590) (lf 112158508154924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 811083) (lf 8412697199984778100822) (lf 811083) (lf 811083)) (node (lf 3350935) (lf 13288366150) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 1044959922079203408) (lf 155653)) (node (lf 7046832169) (lf 1035940073541779532) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434569) (lf 123151745450028) (lf 62127843434569) (lf 62127843434569)) (node (lf 1958125) (lf 9371954913417183887446) (lf 1958125) (lf 1958125))) (node (node (lf 1646737) (lf 3539315) (lf 7674638246268285353998) (lf 1646737)) (node (lf 11879702673) (lf 1026943869403299936) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068439) (lf 1035923580129165358) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085497268139327664) (lf 972854491970469900) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10134659219) (lf 15301910628) (lf 7674728322658879438870) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 475188) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034767) (lf 8486484158687564480566) (lf 53332690034767) (lf 53332690034767)) (node (lf 136905775456473) (lf 720660609418657818) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319061) (lf 112155286732807) (lf 108862791794726) (lf 1319061)) (node (lf 4899528773) (lf 16643981396) (lf 4899528773) (lf 4899528773)) (node (lf 9003056068993060733092) (lf 9371927886321861476428) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277077) (lf 1130512369261789222) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3408215) (lf 7674485122781442850828) (lf 1597575)) (node (lf 3959808043) (lf 126452897726542) (lf 3959808043) (lf 3959808043)) (node (lf 1008921229187940496) (lf 1080989262411497516) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389533805) (lf 1144034160576266330) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3359103) (lf 7674521155976508391444) (lf 13624270987)) (node (lf 11363716797751741530132) (lf 1080990363466727526) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 66526426865737) (lf 112158508154932) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023651) (lf 828740403405979662) (lf 2023651) (lf 2023651))) (node (node (lf 10256777027746147745798) (lf 1106044) (lf 7231871362397781671968) (lf 10256777027746147745798)) (node (lf 1564857) (lf 12214501430) (lf 1564857) (lf 1564857)) (node (lf 139653010940122) (lf 1008918473160097850) (lf 139653010940122) (lf 139653010940122)) (node (lf 1007707) (lf 1022408385615937568) (lf 1007707) (lf 1007707))) (node (node (lf 15100813465) (lf 918834388467810358) (lf 122057602613296) (lf 15100813465)) (node (lf 15638012101) (lf 14630748250) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 126450682986574) (lf 1908841) (lf 1908841)) (node (lf 3277089) (lf 972874283179769904) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3375461) (lf 87970325725196) (lf 1105927)) (node (lf 34637770711055) (lf 125353386082388) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369477) (lf 9371765740242601426990) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211023) (lf 9372063007504822370404) (lf 7584211023) (lf 7584211023))) (node (node (lf 783705509597364358) (lf 1089580) (lf 101165002326036) (lf 783705509597364358)) (node (lf 105015777091735) (lf 11677319212) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454570648) (lf 1144031961552699444) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389566517) (lf 1022425976996937748) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797333) (lf 125353251864620) (lf 7674728328156437577760) (lf 2214797333)) (node (lf 13624729795) (lf 15301640250) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 119855089664058) (lf 123710025179297) (lf 123710025179297)) (node (lf 1148555359906676926) (lf 1044959918857977888) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88255274414891845003001860) (lf 1116992772072472630) (lf 122058542137406) (lf 88255274414891845003001860)) (node (lf 5436448837) (lf 139653412798566) (lf 5436448837) (lf 5436448837)) (node (lf 136904835916005) (lf 126452159529038) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359023) (lf 999900278990553144) (lf 3359023) (lf 3359023)))) (node (node (node (lf 204817) (lf 3441003) (lf 8191020979543525720078) (lf 204817)) (node (lf 8781442908838841073806) (lf 1026938371845161046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 47834326425623) (lf 1144009971320078382) (lf 47834326425623) (lf 47834326425623)) (node (lf 13577312605488510992464) (lf 675616916563476492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 1089614) (lf 87970996813846) (lf 11879456911)) (node (lf 66524279136309) (lf 11677368366) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 9150503894947532996662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986667575) (lf 1130500273559961622) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161576596) (lf 1008901983103090734) (lf 107763145932836) (lf 7969822190145161576596)) (node (lf 1026932878649892996) (lf 688206) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 112158508171340) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 1022435873675477028) (lf 3293449) (lf 3293449))) (node (node (lf 127005875298467) (lf 125353386082362) (lf 127557308317776) (lf 127005875298467)) (node (lf 1062963875027697804) (lf 8321925164) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8855486620552901755048) (lf 1144039658134208596) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178809) (lf 1044942872669610052) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 16846028880) (lf 286731)) (node (lf 12416524455) (lf 112159112527948) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192781) (lf 1008923970718318636) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941675) (lf 1144031961553010774) (lf 1941675) (lf 1941675))) (node (node (lf 7379454317793767374980) (lf 3424633) (lf 101164599672846) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 1035953267547095140) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571222) (lf 1144009971320455214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974931) (lf 9396051980) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 15436144742) (lf 114359276273686) (lf 10403111059)) (node (lf 94905178124557991190806554) (lf 14362001460) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701903) (lf 9371954895824997842998) (lf 69825498701903) (lf 69825498701903)) (node (lf 136905641238713) (lf 792718203456716826) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1318945) (lf 5637570567) (lf 127554489745446) (lf 1318945)) (node (lf 5436416069) (lf 123159664394326) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 8486529206778466173004) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211543) (lf 1130525563401519142) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3178841) (lf 7231790286609372577804) (lf 1335443)) (node (lf 26941055131685) (lf 136348502523982) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609772716176) (lf 131949717749804) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7315693645) (lf 9371972933313251541088) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 3473791) (lf 84672327663636) (lf 1155085)) (node (lf 31339772796951) (lf 126452159528967) (lf 31339772796951) (lf 31339772796951)) (node (lf 103972048106303450790821912) (lf 139646433083444) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056371) (lf 972855591482097678) (lf 2056371) (lf 2056371))) (node (node (lf 118209782161559) (lf 95666437472300) (lf 6789194540624220913696) (lf 118209782161559)) (node (lf 12819308705) (lf 125356540198966) (lf 12819308705) (lf 12819308705)) (node (lf 6510338137) (lf 123151745400890) (lf 6510338137) (lf 6510338137)) (node (lf 1711436586065756268) (lf 1022418281220735008) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11208532131) (lf 100061195714565) (lf 7674728341350577111096) (lf 11208532131)) (node (lf 1663051) (lf 131956428636256) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 1008923970718318670) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195173) (lf 1044959919931719728) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3539301) (lf 96766418878476) (lf 581639)) (node (lf 97318524510375) (lf 131950321729620) (lf 97318524510375) (lf 97318524510375)) (node (lf 46734814781461) (lf 1144009971319914542) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927727) (lf 9372026979807314968678) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 11678048302) (lf 108861583835156) (lf 1140973581)) (node (lf 105015642841239) (lf 13690830892) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 123153624596532) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 1044959918052671508) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972959257) (lf 9060712492) (lf 118757993938976) (lf 5972959257)) (node (lf 55531042054213) (lf 1015866) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976446263456) (lf 1144037459110920250) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227907) (lf 747687704741068836) (lf 3227907) (lf 3227907))) (node (node (lf 125355399856260) (lf 1144014369836744758) (lf 108864805060676) (lf 125355399856260)) (node (lf 7315496973) (lf 16644014200) (lf 7315496973) (lf 7315496973)) (node (lf 132506789404841) (lf 1026940568519524436) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178801) (lf 1044959920468590648) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 82472901722126) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 117656804884566) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 1035923578652622894) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192074449) (lf 738667311346778124) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940557) (lf 688135) (lf 7674593214670058078230) (lf 14026940557)) (node (lf 11511025036863824265240) (lf 11677581358) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107603021) (lf 1008906378532208694) (lf 6107603021) (lf 6107603021)) (node (lf 16712130743) (lf 891795196235792406) (lf 16712130743) (lf 16712130743))) (node (node (lf 1270046982567772170) (lf 1035923580867362862) (lf 127554355527716) (lf 1270046982567772170)) (node (lf 47834057990211) (lf 15301640270) (lf 47834057990211) (lf 47834057990211)) (node (lf 107598678076773038304280644) (lf 1026932871938080844) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 11006664740) (lf 3244301) (lf 3244301))) (node (node (lf 8486322021408760414342) (lf 139646903238714) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 52232238784583) (lf 100063880069164) (lf 52232238784583) (lf 52232238784583)) (node (lf 909421) (lf 1144040757645852756) (lf 909421) (lf 909421)) (node (lf 3359035) (lf 1022431477910601798) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 14496325720) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 1144026464464650316) (lf 15637749925) (lf 15637749925)) (node (lf 123709085556937) (lf 1035947767908483116) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958059) (lf 1008926171620704346) (lf 1958059) (lf 1958059))) (node (node (lf 2885787659) (lf 3219847) (lf 108861181181966) (lf 2885787659)) (node (lf 3959857203) (lf 1117018059967332359) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 5637619764) (lf 1777753) (lf 1777753)) (node (lf 679987) (lf 1130485979371716622) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 16107233392) (lf 87971265249306) (lf 14161240211)) (node (lf 69823216705583) (lf 15435874356) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364418639) (lf 8855473083357955145782) (lf 69825364418639) (lf 69825364418639)) (node (lf 1121531563521933496) (lf 882790196004290586) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 158336117121040) (lf 126452763508788) (lf 8560145030894435418160) (lf 158336117121040)) (node (lf 7047094345) (lf 136353804124246) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 8855473095452583051340) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326231) (lf 16845684774) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106501) (lf 3293529) (lf 82472767504396) (lf 106501)) (node (lf 11068532859376786292748) (lf 117656670355540) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107619411) (lf 95662746533934) (lf 6107619411) (lf 6107619411)) (node (lf 7315497005) (lf 1080987064193646688) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758472331) (lf 95666571689989) (lf 7674566191972782178324) (lf 13758472331)) (node (lf 30239992635415) (lf 131950456045680) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930391) (lf 126450682986548) (lf 136904298930391) (lf 136904298930391)) (node (lf 9224480056518695862450) (lf 1044959917650018318) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7896026202252887867526) (lf 112159112134700) (lf 96767761055776) (lf 7896026202252887867526)) (node (lf 1450145) (lf 12214829110) (lf 1450145) (lf 1450145)) (node (lf 53332690018337) (lf 123151745450042) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902398014) (lf 1022425977802244128) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013854883) (lf 963870384875814966) (lf 114361557975096) (lf 12013854883)) (node (lf 14698520779) (lf 126459138850916) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227529) (lf 1008926169741606990) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162407) (lf 16845766704) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3457383) (lf 101164465455116) (lf 1630343)) (node (lf 97318524477583) (lf 136348502523988) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972254741) (lf 8412634127599762243630) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 1117024657305698416) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 12214255621) (lf 7305604289999667413014) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 14630469676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 1144046255204073524) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147495) (lf 720658410395402262) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 819750798753185838) (lf 7305658340891777351716) (lf 12416393367)) (node (lf 97926681115941660810297348) (lf 117661435084876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 131949717749818) (lf 1859683) (lf 1859683)) (node (lf 3416479) (lf 828752498033885220) (lf 3416479) (lf 3416479))) (node (node (lf 88858040197222780681601030) (lf 5234966533) (lf 127556503011396) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 819750793317302316) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 1035951066443415636) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309873) (lf 891817186468347966) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384583) (lf 3457393) (lf 7674566188674247294990) (lf 1384583)) (node (lf 62125695672361) (lf 1026940570734198874) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 8265123225404600696878) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856689) (lf 792710506875322380) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7674638256168252850316) (lf 14362402902) (lf 96767089967126) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 123156980039726) (lf 12416639145) (lf 12416639145)) (node (lf 8389402709) (lf 100063880265782) (lf 8389402709) (lf 8389402709)) (node (lf 16577781975) (lf 972859989528608790) (lf 16577781975) (lf 16577781975))) (node (node (lf 119857170497674) (lf 95666572329006) (lf 7674674288259443916838) (lf 119857170497674)) (node (lf 127008023060679) (lf 1015886) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307766132901) (lf 112158508220492) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162383) (lf 1022413883576811558) (lf 3162383) (lf 3162383))) (node (node (lf 2751782949) (lf 112159112200268) (lf 2751782949) (lf 2751782949)) (node (lf 52232104501263) (lf 139646432919596) (lf 52232104501263) (lf 52232104501263)) (node (lf 892971) (lf 1144050653250650196) (lf 892971) (lf 892971)) (node (lf 3522875) (lf 1130525565549002822) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 15570108515) (lf 1597573)) (node (lf 8560118009301034123428) (lf 119855827861582) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132505178579089) (lf 1035951066443415596) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056363) (lf 1035947769384976474) (lf 2056363) (lf 2056363))) (node (node (lf 11476770955) (lf 3441021) (lf 122055320911886) (lf 11476770955)) (node (lf 100067571941522) (lf 1144039658134208517) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287348809) (lf 963882476215304244) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007267) (lf 738668410858405902) (lf 2007267) (lf 2007267))) (node (node (lf 10182981059645284720644) (lf 16644104312) (lf 107762474844186) (lf 10182981059645284720644)) (node (lf 17114325175) (lf 17046683700) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612375) (lf 9372062982216054931510) (lf 140202699612375) (lf 140202699612375)) (node (lf 1121530463204868280) (lf 10335576090) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15100813465) (lf 9060712500) (lf 108863462883376) (lf 15100813465)) (node (lf 14564270279) (lf 125358956118106) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394278) (lf 9150666036628746534988) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277083) (lf 1022424879364341808) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155205) (lf 3342685) (lf 6493974566855176880140) (lf 1155205)) (node (lf 34637904994343) (lf 123151745449991) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 1144009971319865390) (lf 14698569923) (lf 14698569923)) (node (lf 131957302001868) (lf 9371981942711529554020) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 9961448974183116652550) (lf 8926167047) (lf 90169885884436) (lf 9961448974183116652550)) (node (lf 93696104703966975552176150) (lf 136348502556792) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136904298930377) (lf 981902372551442484) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131093) (lf 1022413882368851988) (lf 8121131093) (lf 8121131093))) (node (node (lf 1677910037) (lf 9060384812) (lf 8191183119025716002848) (lf 1677910037)) (node (lf 4765294659) (lf 688186) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 139646433132602) (lf 6510223393) (lf 6510223393)) (node (lf 140203773386943) (lf 999887084851019808) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528357437477) (lf 1026920779524898870) (lf 7969885257028256448574) (lf 55528357437477)) (node (lf 981896882577490058) (lf 139653278580836) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 108807751488355205487820840) (lf 123153624596558) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375405) (lf 1022425979412856888) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598023) (lf 3309929) (lf 108861046964236) (lf 598023)) (node (lf 131403384938639) (lf 9060712532) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1008901980485697582) (lf 1761367) (lf 1761367)) (node (lf 16040911023) (lf 138001058127928) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 1105978) (lf 7231844335302459260950) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 16107044908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 918834384776822838) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8523800663) (lf 1022408384944848918) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877013) (lf 95666571952174) (lf 7674674287159932289060) (lf 14563877013)) (node (lf 918844288368394372) (lf 131955086458956) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811043) (lf 981896874993238092) (lf 811043) (lf 811043)) (node (lf 3178761) (lf 882795693562429476) (lf 3178761) (lf 3178761))) (node (node (lf 127005338443943) (lf 117653516009477) (lf 122059079008326) (lf 127005338443943)) (node (lf 130305886822541) (lf 1008901980485435436) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803273) (lf 1035953265466703956) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473717) (lf 15235268670) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384581) (lf 3391859) (lf 8560027918612425900046) (lf 1384581)) (node (lf 11216124826914795094032) (lf 119855693922394) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415255) (lf 1008901982364893230) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587504) (lf 882782499422896140) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3422724115) (lf 15033475168) (lf 101165136543766) (lf 3422724115)) (node (lf 16711622825) (lf 136351119769646) (lf 16711622825) (lf 16711622825)) (node (lf 1567320846489043028) (lf 8265105215404137693238) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 66527500640313) (lf 1044917583902171158) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094669) (lf 100064484048948) (lf 104464745218086) (lf 10403094669)) (node (lf 8486466154191170060422) (lf 15033172052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705543946405) (lf 8265123241897275113548) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293455) (lf 1130507971215212582) (lf 3293455) (lf 3293455))) (node (node (lf 3288670245) (lf 1008918475643289676) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644899552838074382) (lf 123151745400876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811051) (lf 981902374833176662) (lf 811051) (lf 811051)) (node (lf 3547567) (lf 15235334214) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 13959454800) (lf 155655)) (node (lf 7046897705) (lf 1080976069815566412) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192783) (lf 126450682986540) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941731) (lf 8486529212276024311894) (lf 1941731) (lf 1941731))) (node (node (lf 1384601) (lf 3252619) (lf 8560081961807954444302) (lf 1384601)) (node (lf 16174686383) (lf 1035951068658057312) (lf 16174686383) (lf 16174686383)) (node (lf 135804116066455) (lf 9371981913024715604014) (lf 135804116066455) (lf 135804116066455)) (node (lf 974965) (lf 1130525561656688652) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 15435874309) (lf 7674737329858134196246) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 13690830900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 981884782647132214) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905775456441) (lf 1022405086678351898) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319053) (lf 5234917381) (lf 114360350015526) (lf 1319053)) (node (lf 5436416071) (lf 1015892) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 8412724216084984234060) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293461) (lf 972868785621631014) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3424599) (lf 78074720927756) (lf 1204363)) (node (lf 11745452195) (lf 131950321729614) (lf 11745452195) (lf 11745452195)) (node (lf 1080978823225868432) (lf 1144039658134208556) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584194637) (lf 8486529217773582450784) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 3383707) (lf 7969669061156398088212) (lf 11476885643)) (node (lf 11363716796102272647188) (lf 1117019160351539302) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769417) (lf 1144026463994478644) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023635) (lf 882783598934523918) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546404981246148614) (lf 17046683653) (lf 7674593220167616217120) (lf 84023517546404981246148614)) (node (lf 1564849) (lf 117659958689846) (lf 1564849) (lf 1564849)) (node (lf 139653010940118) (lf 112158508154938) (lf 139653010940118) (lf 139653010940118)) (node (lf 1007675) (lf 792721501991600160) (lf 1007675) (lf 1007675))) (node (node (lf 15100813457) (lf 100060793061381) (lf 127555160834096) (lf 15100813457)) (node (lf 14564335817) (lf 139652607492186) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243941) (lf 131948912214094) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293473) (lf 1022435874480783408) (lf 3293473) (lf 3293473)))) (node (node (node (lf 122887) (lf 3391845) (lf 7231862344203410636812) (lf 122887)) (node (lf 91277957943850287122169894) (lf 126452763508820) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972369429) (lf 95663149236270) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584210991) (lf 1144039658134405220) (lf 7584210991) (lf 7584210991))) (node (node (lf 95667176464518) (lf 1105964) (lf 7305793440084505690132) (lf 95667176464518)) (node (lf 101717107859607) (lf 426028) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117012018962432152) (lf 1008926169741606964) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7852564565) (lf 1022435872601735188) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410069) (lf 131950321729580) (lf 107762877497376) (lf 3825410069)) (node (lf 14161600707) (lf 15435874362) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 1035951066443415610) (lf 123710025113761) (lf 123710025113761)) (node (lf 9408965512754617893054) (lf 10738229280) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 92370051022980) (lf 100064484622390) (lf 127556100358206) (lf 92370051022980)) (node (lf 44535388872717) (lf 136355548954736) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659625) (lf 139646433460302) (lf 128108608659625) (lf 128108608659625)) (node (lf 3408175) (lf 1022439173552586808) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335889) (lf 3457387) (lf 8559955861018387841038) (lf 335889)) (node (lf 8781505959783715651726) (lf 1035945571099918422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232641372183) (lf 981880382318870574) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510992432) (lf 693631315072991244) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 1105998) (lf 6789140491931134230550) (lf 14026940559)) (node (lf 66524279136297) (lf 100067235512366) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510305365) (lf 918834387863830582) (lf 6510305365) (lf 6510305365)) (node (lf 17114800375) (lf 828744801452490774) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269787) (lf 1026916381478387758) (lf 108862657576996) (lf 1269787)) (node (lf 1630279) (lf 14362001486) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 963882476215369804) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1022439172210409508) (lf 3326217) (lf 3326217))) (node (node (lf 127005875364007) (lf 126452763508794) (lf 122060286967896) (lf 127005875364007)) (node (lf 1062962225558880396) (lf 139646432870444) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9150634525732254580904) (lf 1080990361923141716) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227961) (lf 13154148420) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548875) (lf 3375437) (lf 1022439175700070488) (lf 548875)) (node (lf 15637749927) (lf 112158508154887) (lf 15637749927) (lf 15637749927)) (node (lf 62128917192777) (lf 1035945568885194796) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958115) (lf 8412724223781565628506) (lf 1958115) (lf 1958115))) (node (node (lf 1138699) (lf 3449251) (lf 8560145012202737745934) (lf 1138699)) (node (lf 1080961229026295952) (lf 1035953267681312868) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076770979996205891734) (lf 1008906378532012084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974899) (lf 15234859020) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 16107044869) (lf 118757322850326) (lf 12013723795)) (node (lf 1564735) (lf 14630469684) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 9150611981338590085174) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905641107641) (lf 828747000475746330) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 158331889188880) (lf 117653515960325) (lf 8191183127821809025072) (lf 158331889188880)) (node (lf 5973286981) (lf 125358687682646) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 8855464088253328293964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227927) (lf 1044926379995193382) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3211609) (lf 8191020978444014092300) (lf 1597587)) (node (lf 26941055082509) (lf 9060712526) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1144046255204073516) (lf 1728595) (lf 1728595)) (node (lf 7315693613) (lf 8855473106447699329120) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 6125039689778361270292) (lf 9887652990688889487364)) (node (lf 34638441930791) (lf 126452897906790) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297584074776) (lf 117653516222516) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 1022435872199081998) (lf 1859795) (lf 1859795))) (node (node (lf 118209782145171) (lf 8925904940) (lf 7674638256163890004000) (lf 118209782145171)) (node (lf 12819243169) (lf 126456051843126) (lf 12819243169) (lf 12819243169)) (node (lf 6510338129) (lf 125351037091898) (lf 6510338129) (lf 6510338129)) (node (lf 2089087) (lf 882793494539173920) (lf 2089087) (lf 2089087))) (node (node (lf 11476967587) (lf 100064484294710) (lf 8191246182614638837816) (lf 11476967587)) (node (lf 5302231115) (lf 136354475212896) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755017) (lf 1026938369496236110) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227941) (lf 11811971120) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171591) (lf 3359079) (lf 7231952416195958210572) (lf 1171591)) (node (lf 105015240155307) (lf 131950455947348) (lf 105015240155307) (lf 105015240155307)) (node (lf 5973385285) (lf 918829986730311726) (lf 5973385285) (lf 5973385285)) (node (lf 8523735119) (lf 1117019159747559526) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 425989) (lf 114359142055956) (lf 2214731791)) (node (lf 100617327796375) (lf 639020) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087579) (lf 125352647884852) (lf 6376087579) (lf 6376087579)) (node (lf 16645005540) (lf 9932922900) (lf 16645005540) (lf 16645005540))) (node (node (lf 5973155865) (lf 139646432804869) (lf 122056528871456) (lf 5973155865)) (node (lf 55531042086981) (lf 17046683706) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958062240) (lf 1080989262411497530) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260675) (lf 1022408385884373028) (lf 3260675) (lf 3260675))) (node (node (lf 125355601207428) (lf 1144014369366392839) (lf 114362363281476) (lf 125355601207428)) (node (lf 100344827885064449117683724) (lf 139654620758136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835915977) (lf 1080983764853276756) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211569) (lf 12348842040) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1106053) (lf 3375473) (lf 84671925010446) (lf 1106053)) (node (lf 62125695688749) (lf 1144031962022789206) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110882003) (lf 1080959575597416494) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507192074417) (lf 1022407284762116108) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879587985) (lf 1106004) (lf 91269531746326) (lf 11879587985)) (node (lf 94300641405253634983526424) (lf 11677630510) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389353557) (lf 1026920777310126134) (lf 8389353557) (lf 8389353557)) (node (lf 17114783975) (lf 1022425977131155478) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270064574753816586) (lf 1080959577141149742) (lf 6789194543922755797030) (lf 1270064574753816586)) (node (lf 56630687948871) (lf 15435874382) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 1035940071327039564) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260685) (lf 15235055652) (lf 3260685) (lf 3260685))) (node (node (lf 8486322024707362447494) (lf 112159112151116) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535523106831) (lf 1144014369366392876) (lf 44535523106831) (lf 44535523106831)) (node (lf 893027) (lf 1117024657037197396) (lf 893027) (lf 893027)) (node (lf 3391803) (lf 972886377807675462) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 15235481688) (lf 1138821)) (node (lf 12416589993) (lf 5637783557) (lf 12416589993) (lf 12416589993)) (node (lf 132505178579145) (lf 1080983764853276716) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859787) (lf 9371954915616207143002) (lf 1859787) (lf 1859787))) (node (node (lf 5033271307) (lf 3375485) (lf 8191291195521168441358) (lf 5033271307)) (node (lf 3959873587) (lf 1117018060974129252) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 131948912001076) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 693632414584619022) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 16643981317) (lf 90170288537626) (lf 7748434236364146507923)) (node (lf 69823216672815) (lf 16107044916) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195735) (lf 9150620988537844842550) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121531563521802424) (lf 1022425977399590938) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1297089471455625232) (lf 131950321729588) (lf 104465416306736) (lf 1297089471455625232)) (node (lf 7047159881) (lf 14362312790) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 9150621000632472748108) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162395) (lf 828759095103651888) (lf 3162395) (lf 3162395)))) (node (node (node (lf 172037) (lf 3342681) (lf 7674539165976971395084) (lf 172037)) (node (lf 11068532857727317475340) (lf 117656804573268) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151123) (lf 95663149187118) (lf 5839151123) (lf 5839151123)) (node (lf 16175177957) (lf 9372026976508780085344) (lf 16175177957) (lf 16175177957))) (node (node (lf 13758505101) (lf 9060122629) (lf 7969714097152671875092) (lf 13758505101)) (node (lf 34638307581975) (lf 1144046255204073477) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 131948912214068) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007157) (lf 15234875406) (lf 2007157) (lf 2007157))) (node (node (lf 963870386017198214) (lf 8926117932) (lf 7231952427191074488352) (lf 963870386017198214)) (node (lf 12416589985) (lf 139650191573046) (lf 12416589985) (lf 12416589985)) (node (lf 53332689952801) (lf 125351037141050) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544365527102) (lf 1022431475360464928) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013887651) (lf 981884783251111990) (lf 118759604551736) (lf 12013887651)) (node (lf 13758980235) (lf 131956697071716) (lf 13758980235) (lf 13758980235)) (node (lf 66527500738633) (lf 119855089664078) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227943) (lf 1022421581366280248) (lf 3227943) (lf 3227943)))) (node (node (node (lf 139271) (lf 3178857) (lf 7674728317161321299980) (lf 139271)) (node (lf 131403519221903) (lf 8322187269) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704818709) (lf 918829989817319470) (lf 5704818709) (lf 5704818709)) (node (lf 17114734831) (lf 1144046255204171888) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473613) (lf 12214902838) (lf 7674539171474529533974) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 15033172012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 139646433460276) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147479) (lf 1022405086409916438) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877015) (lf 95666437570606) (lf 7674593222366639472676) (lf 14563877015)) (node (lf 125907571876035) (lf 119860458373196) (lf 125907571876035) (lf 125907571876035)) (node (lf 827491) (lf 1144046255204073530) (lf 827491) (lf 827491)) (node (lf 3482023) (lf 1022418281489170468) (lf 3482023) (lf 3482023))) (node (node (lf 88859811084653856798556166) (lf 8926117946) (lf 114362497499206) (lf 88859811084653856798556166)) (node (lf 130306155323589) (lf 95661404307500) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388457) (lf 1080987063388209236) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375413) (lf 972881979761164350) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646727) (lf 3482023) (lf 8191075022739054264334) (lf 1646727)) (node (lf 62125695672337) (lf 1026940570868416602) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653084887) (lf 981880384600621102) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057660081) (lf 1022413881831981068) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 14630469637) (lf 7305739397988488773654) (lf 1204243)) (node (lf 12416639129) (lf 125356003328046) (lf 12416639129) (lf 12416639129)) (node (lf 8389402701) (lf 1008906378532257846) (lf 8389402701) (lf 8389402701)) (node (lf 16577781943) (lf 1022435872735952918) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805797013) (lf 1144009971319816197) (lf 8560118003799113007142) (lf 10805797013)) (node (lf 127008023044291) (lf 17046683726) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705812644037) (lf 8486466156383682871372) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211535) (lf 828753597545512998) (lf 3211535) (lf 3211535))) (node (node (lf 3288670247) (lf 112159246417996) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644900102929465414) (lf 112155823800364) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909411) (lf 139646433460308) (lf 909411) (lf 909411)) (node (lf 3244351) (lf 1044943972181237830) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 15571116136) (lf 1138823)) (node (lf 1400875) (lf 125353251864654) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 1080987063388209196) (lf 132506252353737) (lf 132506252353737)) (node (lf 1663147) (lf 1080983765658763354) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 3473789) (lf 127552879132686) (lf 13624254603)) (node (lf 31339638579221) (lf 1144039658604183652) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 981896874993221684) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007251) (lf 1130494775464869902) (lf 2007251) (lf 2007251))) (node (node (lf 83572884127876) (lf 1015813) (lf 114359544709146) (lf 83572884127876)) (node (lf 17114325167) (lf 12214288438) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621479638) (lf 1144014369366966326) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2056315) (lf 738678306463055904) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 139646903238708) (lf 8560226095687728234544) (lf 1319057)) (node (lf 15638012103) (lf 126458467762266) (lf 15638012103) (lf 15638012103)) (node (lf 8781695141208057757862) (lf 1117004866096398412) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178785) (lf 891809489886953520) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1220741) (lf 3318163) (lf 6789122472035066576908) (lf 1220741)) (node (lf 26941189316623) (lf 123154362794068) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 819750794927980590) (lf 14698569875) (lf 14698569875)) (node (lf 1957999) (lf 1080989263216902244) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 119855827861509) (lf 7305658332095684329492) (lf 9961593089371192508422)) (node (lf 93696104730988573316399126) (lf 1144050653720461432) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930329) (lf 1035945568885194804) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131061) (lf 1022418280415428628) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797335) (lf 119855693643820) (lf 8560118000500578123808) (lf 2214797335)) (node (lf 13356277955) (lf 14362001466) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 1008923970718318650) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555360443678942) (lf 1022439171941974048) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528894341157) (lf 1035927978779656246) (lf 108864402407486) (lf 55528894341157)) (node (lf 1679437) (lf 131956831289446) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 1144037459110920270) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440941) (lf 1130512370469748792) (lf 3440941) (lf 3440941)))) (node (node (node (lf 139269) (lf 3342697) (lf 114358605185036) (lf 139269)) (node (lf 131404458745999) (lf 139646903238740) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232775721031) (lf 1035923578652573742) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114718383) (lf 138001460781118) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 13691297868) (lf 7674566193072293806102) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 16643981356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868826) (lf 918834385179476022) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8523800631) (lf 1130494776001740822) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416458905) (lf 95663149137925) (lf 101166076067876) (lf 12416458905)) (node (lf 8412634141899923931268) (lf 136353133035596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 1026932871938031692) (lf 1876195) (lf 1876195)) (node (lf 3211529) (lf 891802892817186852) (lf 3211529) (lf 3211529))) (node (node (lf 127005875314855) (lf 117656670355514) (lf 127556637229126) (lf 127005875314855)) (node (lf 1062963875027697860) (lf 95665833492524) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905372803241) (lf 1080989262411497556) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408183) (lf 16845881406) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646725) (lf 3424627) (lf 90169483231246) (lf 1646725)) (node (lf 11216124826914660876304) (lf 119855089664007) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976631447) (lf 9371954891426951331886) (lf 122609976631447) (lf 122609976631447)) (node (lf 8892402629997261095088) (lf 891789698677653516) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5570207763) (lf 15033171975) (lf 7674701301061115166742) (lf 5570207763)) (node (lf 16711622809) (lf 11677958190) (lf 16711622809) (lf 16711622809)) (node (lf 1567320846489043020) (lf 8486466144289054965814) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 13872496543863466164312) (lf 1044959918186889238) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269909) (lf 8925954100) (lf 7305793449980110340134) (lf 1269909)) (node (lf 1035945575462789254) (lf 15301640276) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9003074085041039229124) (lf 8412697194487219961932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 882796793074057254) (lf 3178773) (lf 3178773))) (node (node (lf 3825541157) (lf 1008918475777507404) (lf 3825541157) (lf 3825541157)) (node (lf 1712209) (lf 8322138156) (lf 1712209) (lf 1712209)) (node (lf 1007659) (lf 9371927891819419615318) (lf 1007659) (lf 1007659)) (node (lf 3195205) (lf 16845946950) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548871) (lf 3260743) (lf 15235416144) (lf 548871)) (node (lf 11342766245) (lf 1117004866700378188) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412305) (lf 131948912214060) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056429) (lf 1026938371106963542) (lf 2056429) (lf 2056429))) (node (node (lf 1646745) (lf 3375481) (lf 96766553096206) (lf 1646745)) (node (lf 132503030849681) (lf 123154363023456) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798002144061571270) (lf 9372026949020989390894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958515) (lf 1044912086344032268) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 15436128358) (lf 7969885235038023893014) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 639028) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001999) (lf 9371927874227233570870) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905775325369) (lf 738675007928172570) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1220749) (lf 8926117940) (lf 118758396592166) (lf 1220749)) (node (lf 5973286983) (lf 17046683732) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 1008918475039309900) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 1022435873809694758) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3473751) (lf 5903624713299868942348) (lf 1335435)) (node (lf 11745452171) (lf 131950455947342) (lf 11745452171) (lf 11745452171)) (node (lf 1080987069898653840) (lf 126452159529004) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584194605) (lf 8855464099248444571744) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 3408255) (lf 82473304375316) (lf 13624369291)) (node (lf 1499191) (lf 1117019160485757030) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 5637783604) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023603) (lf 1022425976594284558) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238889312262) (lf 17046741118) (lf 8191102054232423186464) (lf 10256777044238889312262)) (node (lf 1564833) (lf 119858981978166) (lf 1564833) (lf 1564833)) (node (lf 139652943790294) (lf 1144026463994478650) (lf 139652943790294) (lf 139652943790294)) (node (lf 2089211) (lf 1022413883174158368) (lf 2089211) (lf 2089211))) (node (node (lf 1335331) (lf 100064484245558) (lf 7674701319752812838968) (lf 1335331)) (node (lf 15638077641) (lf 125359358771296) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 8322187342) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326241) (lf 1022439173015715888) (lf 3326241) (lf 3326241)))) (node (node (node (lf 188423) (lf 3424613) (lf 7231916387398939181068) (lf 188423)) (node (lf 91277957880799342247591950) (lf 126450682986503) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5704933445) (lf 1008901980485533742) (lf 5704933445) (lf 5704933445)) (node (lf 8523735143) (lf 9150666050922397696102) (lf 8523735143) (lf 8523735143))) (node (node (lf 95667109314694) (lf 11677319173) (lf 7674728321559367811092) (lf 95667109314694)) (node (lf 135802102669463) (lf 12214255660) (lf 135802102669463) (lf 135802102669463)) (node (lf 9150593986187843141784) (lf 119855089664052) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 7852564533) (lf 1022439171136667668) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 136348368306220) (lf 108862389141536) (lf 5972893717)) (node (lf 8338874188302428700867) (lf 16107044922) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 1080987063388209210) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162371) (lf 15235022880) (lf 3162371) (lf 3162371))) (node (node (lf 1026913085091496068) (lf 100064618840118) (lf 7674737355146901635140) (lf 1026913085091496068)) (node (lf 5436448781) (lf 16107143280) (lf 5436448781) (lf 5436448781)) (node (lf 136905372803303) (lf 1035945568885194836) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440943) (lf 1130525564609478712) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598033) (lf 3506539) (lf 81373390077966) (lf 598033)) (node (lf 8781505959783715618958) (lf 1080981567373705302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151174) (lf 1008901980485746734) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111225344864161882050265136) (lf 720652912837263372) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10805715085) (lf 688133) (lf 90170020102166) (lf 10805715085)) (node (lf 66524279119913) (lf 11677417518) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510305357) (lf 9371864823832450269238) (lf 6510305357) (lf 6510305357)) (node (lf 16712130791) (lf 1022418280549646358) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738707987) (lf 1026916381612605486) (lf 114360215797796) (lf 50031738707987)) (node (lf 47834058006599) (lf 14630469710) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139018789) (lf 981896874993287244) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178765) (lf 1044925280483565604) (lf 3178765) (lf 3178765))) (node (node (lf 6715398561535624495238) (lf 136348368306234) (lf 127558247841886) (lf 6715398561535624495238)) (node (lf 1062963875027648652) (lf 100059450884140) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9150666052579047833768) (lf 1117019159478976596) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277113) (lf 15235317828) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3408207) (lf 1044953867785887832) (lf 286739)) (node (lf 11879653541) (lf 112159246745676) (lf 11879653541) (lf 11879653541)) (node (lf 101553310987325458780586000) (lf 117656066375724) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056431) (lf 8486511200076538052698) (lf 2056431) (lf 2056431))) (node (node (lf 1006739467) (lf 3473785) (lf 104463134605326) (lf 1006739467)) (node (lf 1466419) (lf 1080989263955099748) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 100063880069172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811091) (lf 16845471756) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 16107217008) (lf 122055857782806) (lf 14161207443)) (node (lf 34638576148527) (lf 15033172020) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451415) (lf 1026920778920919094) (lf 69825364451415) (lf 69825364451415)) (node (lf 136904835801273) (lf 855768598240018458) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1297089471455625232) (lf 125353251864628) (lf 8560118009296671146032) (lf 1297089471455625232)) (node (lf 7047028805) (lf 126458199326806) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 9150611993433217990732) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277079) (lf 1044959919260631078) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3227993) (lf 81373255860236) (lf 1597603)) (node (lf 11068532859376786292772) (lf 139646433083397) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 139646433460268) (lf 5839167571) (lf 5839167571)) (node (lf 8389501005) (lf 1035951067919859808) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 6789122476433113088020) (lf 9887797105876965343236)) (node (lf 34638441930775) (lf 1144040758115811430) (lf 34638441930775) (lf 34638441930775)) (node (lf 103972048137830297449857048) (lf 123151745450036) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1859763) (lf 1022439170734014478) (lf 1859763) (lf 1859763))) (node (node (lf 819738705199775878) (lf 100064484048940) (lf 8191147090228696973344) (lf 819738705199775878)) (node (lf 1515697) (lf 131953610063926) (lf 1515697) (lf 1515697)) (node (lf 6510338081) (lf 8322138170) (lf 6510338081) (lf 6510338081)) (node (lf 14093884496544902529118) (lf 1022424878290599968) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013838499) (lf 963870381587218437) (lf 108863999754296) (lf 12013838499)) (node (lf 6107553867) (lf 15033401440) (lf 6107553867) (lf 6107553867)) (node (lf 66527500754985) (lf 117656066375758) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260709) (lf 15235153968) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3408231) (lf 7674674273965792755724) (lf 1237127)) (node (lf 97318524510351) (lf 136348368306260) (lf 97318524510351) (lf 97318524510351)) (node (lf 7852466261) (lf 918829987132964910) (lf 7852466261) (lf 7852466261)) (node (lf 8523735087) (lf 9372063008604333998182) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 1089588) (lf 118757188632596) (lf 3288473615)) (node (lf 105015642742935) (lf 688172) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586587) (lf 126452159529012) (lf 6107586587) (lf 6107586587)) (node (lf 2023543) (lf 15234924564) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 139646903238700) (lf 127554087092256) (lf 10268893333)) (node (lf 97926090784102505085681668) (lf 13690847308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709957996704) (lf 125352647884858) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293443) (lf 792723701014855716) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 1144014369970962486) (lf 118760409858116) (lf 1368103)) (node (lf 114912724082885) (lf 17046683772) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835915945) (lf 119855089664084) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244337) (lf 15235219512) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187975) (lf 3408241) (lf 6125039686479826386958) (lf 1187975)) (node (lf 62125695688745) (lf 1144031962157006934) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441748167) (lf 95665833803822) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507191877809) (lf 747674510601535500) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027071633) (lf 14362001413) (lf 6789194535126662774806) (lf 14027071633)) (node (lf 11511308765289750265880) (lf 117659421818926) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8389353549) (lf 1035927976699084854) (lf 8389353549) (lf 8389353549)) (node (lf 17114783959) (lf 1130512368188047382) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111123) (lf 1116988374025961518) (lf 8560081975002093977638) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 16107044942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 1080976068271833164) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293453) (lf 16845668388) (lf 3293453) (lf 3293453))) (node (node (lf 8486322024707295297670) (lf 112159246368844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232238784527) (lf 5637619756) (lf 52232238784527) (lf 52232238784527)) (node (lf 1007725) (lf 131949717749844) (lf 1007725) (lf 1007725)) (node (lf 3440955) (lf 1022435875957178438) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 16846094424) (lf 1204357)) (node (lf 15637815465) (lf 9060384846) (lf 15637815465) (lf 15637815465)) (node (lf 132506252353741) (lf 119855089664044) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859755) (lf 1026940570130219098) (lf 1859755) (lf 1859755))) (node (node (lf 1812062219) (lf 3391869) (lf 114358739402766) (lf 1812062219)) (node (lf 12282388643) (lf 125353252061284) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 8321974324) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023669) (lf 720654012348891150) (lf 2023669) (lf 2023669))) (node (node (lf 10182836929063844724740) (lf 16644087928) (lf 96767358402586) (lf 10182836929063844724740)) (node (lf 1432213954964668462) (lf 16643981364) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 140202833862875) (lf 9371981917422762115126) (lf 140202833862875) (lf 140202833862875)) (node (lf 9187586568371679461560) (lf 972862188551864346) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1297089471455625232) (lf 136348368306228) (lf 7674728336952530599984) (lf 1297089471455625232)) (node (lf 13490512069) (lf 139652339056726) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 1035940072803582028) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195163) (lf 1022418282294476848) (lf 3195163) (lf 3195163)))) (node (node (node (lf 303109) (lf 3473755) (lf 84671790792716) (lf 303109)) (node (lf 1433647) (lf 119855693643860) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 963865983540690990) (lf 14698602707) (lf 14698602707)) (node (lf 16175177933) (lf 1144037459111149664) (lf 16175177933) (lf 16175177933))) (node (node (lf 918813498284261508) (lf 100064618266629) (lf 87970862596116) (lf 918813498284261508)) (node (lf 93696104730989123407855654) (lf 1144046255673950320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043081) (lf 136347495596084) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389599349) (lf 16845488142) (lf 8389599349) (lf 8389599349))) (node (node (lf 963870385950048390) (lf 9060335660) (lf 7674674284960909033504) (lf 963870385950048390)) (node (lf 104465954111648) (lf 13690830906) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510288977) (lf 131948912214074) (lf 6510288977) (lf 6510288977)) (node (lf 115457101795695841518534718) (lf 972865487086747680) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8338730055520019054755) (lf 981884783385329718) (lf 8560289150480558047288) (lf 8338730055520019054755)) (node (lf 14698504387) (lf 136354743648356) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642313) (lf 1144034160575987790) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 882806688678707256) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204807) (lf 3228009) (lf 8560172032700990390284) (lf 204807)) (node (lf 105015105904783) (lf 8926494804) (lf 105015105904783) (lf 105015105904783)) (node (lf 7852433429) (lf 9371864819434403758126) (lf 7852433429) (lf 7852433429)) (node (lf 16175194287) (lf 137998105337868) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 12214919222) (lf 84672461881366) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 15301640236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 1008906378532044854) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147447) (lf 738672808904917014) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805780629) (lf 918829990421299246) (lf 91270471270436) (lf 10805780629)) (node (lf 125907840311491) (lf 123158993305676) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 1144050653250650170) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 855774095798157348) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120682653817520134) (lf 9060335674) (lf 118760544075846) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 918829986595848236) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899593) (lf 123153624596564) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391797) (lf 1022435875420307518) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187973) (lf 3539313) (lf 87970459942926) (lf 1187973)) (node (lf 11215841098488869093392) (lf 1117012563281772634) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 8412724199592309817390) (lf 122610110881943) (lf 122610110881943)) (node (lf 132506789224625) (lf 828739303894351884) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675923) (lf 14630821978) (lf 7674674279463350894614) (lf 1543675923)) (node (lf 16711622839) (lf 126455514972206) (lf 16711622839) (lf 16711622839)) (node (lf 8389304397) (lf 1080963973643927606) (lf 8389304397) (lf 8389304397)) (node (lf 16577650871) (lf 1022439171270885398) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805797005) (lf 1144009971790233646) (lf 101166210285606) (lf 10805797005)) (node (lf 963880284776317062) (lf 14362001492) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 134705812644005) (lf 963882478765523020) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244303) (lf 1022418281623388198) (lf 3244303) (lf 3244303))) (node (node (lf 3825541159) (lf 963882479503720524) (lf 3825541159) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 1008918473160097836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909355) (lf 8265123247394833252438) (lf 909355) (lf 909355)) (node (lf 3277119) (lf 1044959921408114758) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 5903597691702104670220) (lf 1204359)) (node (lf 3154485291) (lf 125353386082382) (lf 3154485291) (lf 3154485291)) (node (lf 132506252353681) (lf 123153624596524) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224444023323630321834) (lf 1117012562677792858) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 3506557) (lf 5903633724897170210836) (lf 10403045515)) (node (lf 31339638464533) (lf 1144039658738401380) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882073) (lf 1008918473160097844) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007219) (lf 792711606386950158) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 1089660) (lf 127553684439066) (lf 1237015)) (node (lf 140200551833775) (lf 112162400469046) (lf 140200551833775) (lf 140200551833775)) (node (lf 123160269373654) (lf 112155421147194) (lf 123160269373654) (lf 123160269373654)) (node (lf 1024123) (lf 1022407286104293408) (lf 1024123) (lf 1024123))) (node (node (lf 15100813457) (lf 100064484081718) (lf 114361021104176) (lf 15100813457)) (node (lf 14027399365) (lf 131956025983066) (lf 14027399365) (lf 14027399365)) (node (lf 9076843046387410583718) (lf 1144026463994871884) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211553) (lf 1022425978875985968) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1351813) (lf 3490145) (lf 7231844329804901122060) (lf 1351813)) (node (lf 34637904994319) (lf 125353251864660) (lf 34637904994319) (lf 34637904994319)) (node (lf 981902380672499858) (lf 8264961095818015064110) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584211047) (lf 9372026978707803340900) (lf 7584211047) (lf 7584211047))) (node (node (lf 783705509597364358) (lf 136348368306183) (lf 91269397528596) (lf 783705509597364358)) (node (lf 101717107957911) (lf 139646903238780) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454570696) (lf 1080981565829988404) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389566565) (lf 1022421578950361108) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410071) (lf 123154228576300) (lf 101165807632416) (lf 3825410071)) (node (lf 13624713411) (lf 14630469690) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 117656066375738) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1148555360443678910) (lf 1130525562998865952) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88253503491431971867082756) (lf 1035927978913873974) (lf 114361960628286) (lf 88253503491431971867082756)) (node (lf 5167996997) (lf 136354877866086) (lf 5167996997) (lf 5167996997)) (node (lf 108807751488355205353373736) (lf 125352647884878) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457325) (lf 972878681226281016) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335877) (lf 3359083) (lf 122055186694156) (lf 335877)) (node (lf 7010555477762724118670) (lf 981902375571374166) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775720983) (lf 1116988373153202222) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974385) (lf 639588119544446988) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 13691314252) (lf 7969714098252183502870) (lf 9731956877)) (node (lf 1515577) (lf 1015852) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 8265060179407863906358) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 7986798679) (lf 792716004433461270) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 95666437783598) (lf 104464611000356) (lf 14563942553)) (node (lf 1026930679425286276) (lf 13691224140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 1035940071326990412) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 1022425978070679588) (lf 3227913) (lf 3227913))) (node (node (lf 100617059360931) (lf 119855693643834) (lf 118761215164496) (lf 100617059360931)) (node (lf 936861435992506508) (lf 1144009971319816236) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9150666052579048063176) (lf 1117018059967332436) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424567) (lf 1022425980218163268) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253521) (lf 3473779) (lf 8560036925811680657422) (lf 1253521)) (node (lf 11879702697) (lf 119855828140122) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 1026916380874407982) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919390896) (lf 1022425976460066828) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 15033491552) (lf 104463671476246) (lf 1812127763)) (node (lf 1116994424628641944) (lf 139649654702126) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1826911) (lf 9150548930943806783542) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164280) (lf 15234940950) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269901) (lf 112155286732805) (lf 107763280150566) (lf 1269901)) (node (lf 1035945575395639430) (lf 15435874388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041039229092) (lf 9150566957436944203852) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 1022424878693253158) (lf 3195157) (lf 3195157))) (node (node (lf 7046766629) (lf 1026932874152804428) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412365) (lf 139646433083436) (lf 53331750412365) (lf 53331750412365)) (node (lf 614443) (lf 8486511197877514797142) (lf 614443) (lf 614443)) (node (lf 3227973) (lf 1022435876628267088) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p30852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c1f1836320163a3c75b8fe900660f1c047838b082202bc967c817259b224c3b452c794d64ada95cd2c70a1e4ae2963cdfb0a2636d252dc72914b6384c53f92c70a1636d252dce2b0e1e171c6fc8a5b1c5e4b3425c81551c02143c36c86471a9209ac38e86ab0d420a1460f8c7b04420c4c92f81cf03a20b6468452cd950e4ada52dc50514b64b1e6fc90190e521c9c28e84b9256d03b60af80ed0115310635586a1061a0c4418982d5050a3102962c3131881296e2728a5a9c57183c715867a9ef7105c50784eb14b538ae34c86a1258538660e88f7a9bf31a8430786990bb619e46d6c3a50e2129d6077808a94e7058438949678d421a644b3871514ea29cc0af8f4894e729d434c86a112ce1c4c2ed85dd258a2ee47a48a730c1e19fc80592cf01da022c916804d1ffa3adc1f68a1e94eb1a6435089670e264b145dc860f14ea36b433f8df90d421a6438a87130bb64b326fcc53b2015372e3b488930f1536b62ed85dd14e71ca46e5872909da13cc96a8a7294eb29d434c86a112ce1c4c2e385db0e2a4b1403884bd097205546d68f009b974b4c2748dca9b5b1ca4393851d06fa40647fe8dad08ca37e253ac727258a1a6435089670e2617742ed87291c321c545dc8a7509d238aa54fc51d203129d63938a9f153a183c25e92c7256e107c33f4a7394ea29cc0454dad8a1e14446d652cd8e524b3425e8e0d09da3742966c72925ae13b496652d794ea29cc95b52cd948628fc95b52298fa6065c41e87a493c748043ee4967a59a1c3c80b85c70bb608649628bb90c36183c1918331065e0bf417b8fdd1e9219fc7d9853925aa48a44b38f9304c208ec4b249678e4e0bf4963921d2592278c1898966a5ab1ca420d841f1b0a13bc70647618ec204644358782a4ab01ac92a8830a5a7372c6e884ef082e35aa968c82f110a2062967d00b0c32010401d83e11fd23a3c1e289fea59b183c965c32f0cf54b2630d860f246e022c02682688f5b22143d652c7953a2a7c04552c58d42183c34c85d10cf64b0e1978712a583039404552bf9156214c95152bd82c2022a95dc285066d4ae62888daea56f0a2c144808aa56b04fc0a68468a56710dc1a28376a5631c9c37686590e7d20964468824a55f058410a92ad81e2022a934c7fb0fe51f863f0885390ea214a933c60124d21fc2451c7250622499a398c8a30fd61c84398868d06054aae9098894a55319941358260a4db155c93652a78db2191c39752a58c2a1ab427052a386da162a950c0e301814a7e1d1808aa53b1e743cac8910f294a6e3d19299a4aa01aa94bc7a10fcb22143f247e9907a1fa294ac43308d14a4e31b8678a5231904397528f8cae19fa432c8650c014a3632a873c996f1bbc39e48978d8232da3a9c753112d4a2e20086688eb31d6444a872a8e6b1c8439a483f8c9a1cd23abc6550e85130e3ab883e897f042c09b448f897e021c2614489891e1a9424452898e421b6432387308b1f155c2c75287863e1cfa942c20d040e15fa941c55f0ac607a242fc75910be1802940c601112a229442f527f8b4a163293ed271115149ee2b08563006149e636d85130e5d49de44b889910dd49be8f7886c8f87189c93786650f86229443652758c8249ce390873090c3498445147c58aae180443087530f8a213c45382490b1e0fcc39b47558aae1fb43f887530eaa1f1442788650492163c1f88600a4e32234428526f843e09b412251f5a3ea1802936c36d0b1d49ae4298875104d497e39b925f048949a643a8864a4cf0a5418145ff8be617fc334823907ed499611182950615498e21784668e5f1c843975261914a22523e4c8750f91497e3e48875115549760f3865b03d5496e081811ca4b301440f3865b2455495e177806b0fce49564358760a4a70a64359810f05ad494619e8378838f00fc10381c6a49f050c07c8117032249363bf924b91261e7a924c43709b9491e069818c8213042408386b2a48b04bc37b8130a3db1bd48f6513d87321092898c46d08ea1aca895d13d22560814898513d8402080c89e5243807a056404552318b260e7491852418abe165430f41c78356071a91ec053247948fe31c86370bc548f61a18376a3d747ac1be923b872e0e641ee5239801a000422a834ea4630144918523780a2082c04552358766187a919c083010201bc918c1eb005e0dea917c399085148b6029839d0115453e8a7866122911eae44987aaa44f0144913522b840e01440d581eaa4530144105922783d60064045522580a208240f6480591222012911c7270dca487a910c4130115487e32e831d0e7d487617d82fd0115486e1d3808aa43317b42f986950606485e43e888d0fdd485603f84c0a42722943f544278e420a5436e830b24061cc2210c4210106109a8fdc5550d8e18b48fd52118aba15f2907c78d110a1dda906c6f70d65482e39483b309c148261d08710a40f1b0c318872aa40b1c8490251ff8e4247fc3ac889523f21fb43a988a7240b1ccc39a86850bd61caa8fcc3050d0e47e2901c8a7240322643f651ff8e421fac45183050d1a1cca8fec293060547ee0de856ea3f30c1c2f9872aa3ef0e8c2f351f5913221828f9c6b70c5e1caa8f8c33d072e1b2c1af51ef914a228a456c757115947b62af865b03ca16828f5c34306fd47a637887448bc3141c1d6836d07e9177e2ef80890bc1) (ReplayFast.packedGroup 6 0x27cc2778a368f4f191c2c5475f910a1d7c03546a9903a063c3fc87a68d4315b4395851d908e223444d450182a6022a12cc9671c56096428e86a90c1e19fc6fc87290e4e1a8434c828b256e487438a84b9097a1402128c25103d126ce0ca92b909592586415878991221e223bdc4bd01151aa62e385a30aaa0134029877b0e1e25844d986a890f7226443d86949367402c7fe83ed1d6d1aa6354804f00a61a842468a19202e11847fe4961809e3c023bdc051009e1ca439386ab0d421a6438a82d90ef63c044b082b11fa125860288f928ef7124c4e789b7137e26a432385110ef612cc4d9843306da49aa3bdc4e9137114764b382591c5637e43bd86a10d32147438a867712c248723b0c76100d535ee0c78c499b8a1e324b0d0171f661aa4350861b0c1e013c026805100a63c0475b8f9304c63ff4246823d08c22582620ca5b02322ff6416877f91261dfa3bdcdf912ce38ac12c851d01d603bc20f841b0ef5297e2778d8894b70e34257477b8aca405c7a4877b1d1d254e966875c92971e840cb477b86c63fa422683c90a7235a228ec6770b8e17742b287290cbe1be4387851d00de032407580ef083e039420d894b06c61dec80c8fe91e923a3c1e4852f12a635ea3bdc77b08e63ff23bdc04b1fa23ecc7f48f491d1e3adc100803907060524047877b24ae08dc11e82a703da3e4a4f4c4e912a5252e39487270a011dee13d80bb0fa620f43bd451d8e1e19dc2ee861b0c1e147425e854109662a7c916804f009a014413189e912963b8c77c8e931dde08f41f9895a929701344a58ea914b63ac24a5c9e9009e1a84355805105b2183c30d804d04c6297c52d8fc712963ea252dc46514b5297e02786a10d56014416c860f0c3601341318fa112963ef252dc7290e4e2864537851114bd27a6028804d009e3a7476e8f831f1611941f98a189337372427b8d7a92a713bc2768d688a3b1474307804d0c360144131804f0d421aac16c8fd11f663c0475b8f9312970ac411e89528fdb03dc091451d8e521c9c04584b90a03147480c87270fda252c28085030a0a36c24a5c94b1b7a1434701494b8a1e14446d547ed8e521c9c3f68e151b66144c6fb47ed8e521c9c3f68dfd0a0e36da3f6c5090a1636a212cce2b0b8e17742d189671bf2183c52d867f0fda096238ec71d1296361c2758dd6929713942738d728e3b384c6c084f11b9d096635086990e2a183c30d86ab0e3a1c9c394894b13d22a7c4cd86a918920c6412c826303d600bc01583790a462ff4290c155025d096611b86a10d321c5454f87290e4e197c37c80e504b2022c09c84b902be05542908c411f8e3ea477c8f3f1f16080406c82b11d0b09ec17787e50f9d312635086990e2a183c30d86ab0e3a1c9c394894b13d22a7c7ac8c4901ca022c09c84b902be056c62080e50e521c9c06184230a3a023404c83bd1f523cfc7648e8501b200d4057818d0ed3492c3b44f59953e31d463d84e518dd312635086990e2a266c307861b0d561c743938729129627a46248f931d6e08f47d94c49953e1ca439386a90d4207b416781e9005e148c1bc8bfd97fa12446204bfd8e521c9c35486a10a460de42488ff3172a2f041b68b72953f12f453fc41f011527a62aa804f009a014453f8ac1155a098c16c8f7b0c8e1b644b989c7150e074428292bf0b19266e35086990e2a3f744a5c30d1296266c045815f066d266e18680ef066d1fb63078a5b0cfe37e43f682f712960c3430d860f13360994072921c93371c9c4cd89e91ab20c5462449e986220c3c645499b8e4e33649628d1c92970c3439386ab0d42013c0288ac113d20b7418889c68fdb38ac387860f14b619fc2e385dd0b46259c6fc82fd05ee15940e687ed12963d644cd47ed8aca07342aa87270e3a1aa4350808b083e106c54f837d17fa1fb408f8f6f1eb2335470c8cce9edf309c70c8c2e97fb1ca43938f6f1eb2305c617851117f93dbe394872719aa331c2888ca8953f1aa43508a9f023e1fb427f848718811fb616f87270e3a4b647b78f5919aa333c36c87ec9eb306f41918f589edf325c0de8f6ea5bb1b643708d1c8fdb4b6c110871d25ba0ae43ee88990fda0c0a96ec7291a0a34242738ce4a5b70a4c14a8c8ea5b32fc46138beb185e1b7414a86470e6e0ae445492d7911a1f7a54fc7290e4e1aa43508a9ea5ab1b1c43ec88d10fa1a5254fc48d18822a7a3ebc8990fad20be442882ea5a71e743b9c8910ee54b260c792b9905e371644287a098831ca439392b91c4637142868e0a94b738ac4b38df90d421a6452d871505fa310270cc6d90c8e123470c848aa57f49f439b4e1989fe0d9439b927d0b1531062ee85c70d421a6438a8c410b461554394871d0d52386414392c9011648b4186804f155a123432386d925724afc5354e198b8e1a8434c871518820bdc19492b7244a27a45568973138e0c4c70c52c790a61fc2620c72715820bf495b4a5b9c56177452d8df90e4e2b046208e37258e1ca4145808b09721472935c6df08ce49ac2c552c78e4e1ca471190190a063712620cdf91c5617743938a5b158219dc25e808b1bea03a439387291c4618641f184eb1b3d296e715870f0cee171c2ee85a312ce15942aa8df90e52186432f8a5b0a5212f425992b9258e4b4c36d871d00a227a45568c410c8e4afe39b92bf14594b4e04580c901d2)) (q (ReplayFast.packedGroup 6 0x20ee44688468ff31fe441d48038ff2200a42dc7f910b920d63fc883490171fe4405483d907a216a3e9c83d0fa51ee641e87b88f6320f43d8474991261d2241cc89310711ff644987fc8f2f224c3cb474791221d1a3d9c8910f651a56441869490d3220434a486790fe1a52431c8790d29180643486008ecb219c300476390c61802035c76500d51d763b1806a8eb71d7403547518eb601aa009c75100251d363a680128e9f1d3c009474b8e96004a3a4c74900251fce3f987fb248b22bc39b52318c7e155c93f483f8e4220fa181c72506050c2e392830a860b1c9418243098e4a0c228f9c71f23e51cde390873689ab1c8c26a456d8aaa15b22b7c5550add3e0e0298f829eb301347ac4521809e1482777c7271ddd28de3938a36a43f01349504a198abe2862764c6371d91485e02992b28eaf1c9c3ab52098e4e4a3265bc727196d481e0279244a3fb081c92c51f180a249728f4c55d250945fe01e925aa2c7014c92844bf809e12fa8afc64d24f1454e3949248a0f3083491850178e4e487a0f3c05103cd07a602881e883d701440f541ef80a207ba1bdc05306f50dfe029837e86f3014c1bc437780a60dda1bec05306f91d0639387408e7f1c9c39f47438e4e1d0a39ec7270e791d163938744a0171c9c8f441ed80a207b226fc72909bd137639484dc89c71ca427144db8e52136a270c72909c106de2b181b6868f15841a340c7809a031a2d0c55f0b4104c602781308267013c0994137809e04da09ac04f0269031602680c4817f013405f40c1809a030205bc03b016d047601e811c825f013c097457f8aba15fa2c1c55d0b05167e2af859e8b3b157c2ce459b8abe166a2ccc55f0b31071601f81c4839b00fc0e641c9807e07220e5c03f03950d76020835c86b701041ad436180820d821afc04106bd0d8e02083629ffb1c7c90345818aba16022c2c55d0b093e2e0268f8a9dc71c7c77149938e3e264a40ec63510393fce39492a49fd301449414fdd808247c27e8c36d23b91d1e3a380129f8f02fc05080a38146187a7ded18b0cc246127d4d1a523421bec8c84fa186f615841a286b29883051c01c8c409f27108c28b83ba915b191c2c64815915a20527c5c0e51eb13e0e1a183789edf1a6c35187109eb3028c0604f49809a01441314ee38e461c946a14df796e6144c5ca4dbd8d96174438849ed8c5a06f411749938e461c84711496592ca014c24449878aaa155c71c497d8db21b6c704497ba11e08f48bd49519bee474a2bec6cb241215f238dc9510e352596374848909160d141bc49518a1614146da471b9b76144470947198e321a5c38d41638e161c240b149438aa21dee25d877a8eb305540a9871485f31bac2ee82f90e251a8638f875880db230c03687c50b46247c020881d120618c438f85550d7e233c0de86a0925b47bc42147eb86260c3c4e543f1925e24ac18789308187155c32586e112f501b612c891f008220740368eef018625444c7897d133a18a435f82230ea9030e12c806d1dde247c020881d0d860fc431880c312ca278454e821f0eab0c4c7c140c384b2247c03683f1119209647778755018623623aac03f037a457a1f8c92b1dde250c49880c38626249a036c91f0e3e010440e806d003201ec186892d054e079c74e80c312a2263c4be89930c52088c14a830303a21b843258755130d030e036807b0032247c49682a703ce3a74186871f008220747a48631018625944f08a8b043e3aa40e886e10c961d5450e40c3923e24b47a48291061a1c7c0de80c31ede2552061c91f125a3d240de85550032005431886c300da01ec15381e71d3a0c3438f80770076006c01f804100fa087c6de8ea90fd6229442187bb1dc615bc11a86110caa0f24061837907ca28044f683f1142536f60de8e9d007e36f44f2497b83a21632496c30d0082207449686311eb225444c7897b12fa087c35f831b133a3e0e32787318e3e1cc27bdc14524ad3d66186871f008220747ac896513c23aa43f588a5112a481a7acc30d0e3e06f47ac895505263dbe11083030fd62294780895e9eb306f400a807700da02fc00c807b1eb207a41928e2a9eb300fc83e832522ae08f48ac492d925a3d2618689438d861c7c020881d125624c44a18ea90c521d6279fc69d08e21c523eac55510861f542b682a10b460b7c3894f018d7e18a42aa88430faa15bc22a82a49df31afc314872b8e3e1caa74ec55f1d393bbe3728a368fbf22343ef82b89dc7155442187bb0ada08bc2d1826b0cf51efe43a87be9dbb06f48ae4ec98076010420b83e69d630db48c14ea9844647f274ec5c70dce2862749c1cf04d60912747c29f224138ae2e38dfd8ca619ea398c72b24c21cc2409c875102537e6287872e8eb31d643f54c4188a631026fbd17f0b12472a6e7c29b0d6537163928223061e0c0a424c2a10fb7212443a87da9b7b07448ab4db7908e22343de4db38c2619fa6d8c7c90fe136a690b86949b0307cc7c7495392a601aa53dc34d22c528de32a873e87e3087c31681bd07e12866329859a93f31ba425987108f8b195c142867a87e31b643268721062a074483c915307e21f124b3c2f70dd61c4a40ec55d10392146428888d1021207636585d10af9096612c803b008218641f2872912ce207453d84eb14ad207639484f7103926de43a884892cf282c4fc84ed103b) (ReplayFast.packedGroup 6 0x4ffe086810f27fb1c2438186b2a7f7090c0e953f982664fde087810d0d654fd632d8260a77305549dc533b8bc64cec2f443e787ce18241ef46a981b61aa420753f3822e4fc617587e90f094f5e1c1833b02324f5c1a753ef82a6082c16282fea7db1e2409053eb8066035c3a845718ae20f541ae45918b220de29f4c60b0c3a0f8a335c6710cd6187a9f3d2c909514f9631a85e48f27202c3c947d38cb21d1213cc75d0fa609e2401c53d23c91dc61a788030ee14f8e2f38085098d4f8603f84c6a7bf03ac21453dd8242003c0e953db873a0df29ecc6030c220f8a9ebc8030f0d4f560af84c6a7a719848f353d18112020421453cf8e1e179a9e6c3890ebd4f2e37a865b03ca166a16dc3d107b2187a169c2db0d4e0b4a9e4c02301154f1e1368ad4a78b214c433538f81be4e3a9e1c57906bd4f0608886b2a77f00b41bb53bd81ee04629ddc57703914ee623c8130a76f0a9c0eb53b588f24c2a163c2c7057e1aca9d9c2cd0d651dbe0e087b10edd4d5e9ab8118a76303e408c53af89020dda9d6c78b27571dfc08c53a9801202ba9d3c0f702321df43c487eca74b0ac40d481d6a73f023c9cf53a3a59a1dd29afc11726be048a9cfc0bd273e1dd29d0c0ff02da048c3c68798a73f4b34057539d8132037c060539b8d5e1a8c16c46918d121a449ccd273272f480c1815395841e07229c9c6eb05a94a7e020929ea72315e41b1538f813202da9c6c43709154e2e42386fea71310fc35953879b52218a9c2c6d70daa34029c1c857110d4e0628e856a8d1b1a34181537f819e0334896537d812e02f29bdc0db01a241c29bccfef1f0e1624808537788a204629bac0d126e71d7441e85bea6e318c4360872aa6df1b64944927d0f4d22961cb88a4a6db48441ac88a4a6d7010401d83e0a6d310bc43d536786ca0fe29b2c15102694d8e07080c4a6c3045c9afc77f0f154d763278736a6b71f64151535983fe4a629abc76d0f054d563688732a6a7079416e5351821604c29a7c29105712236327888ca69b0ea42f4534b837a1b1c2b653498996148a9a3c68d0e6d21ae378865d10d54d16369887ca6870a5c0f45341837a0a82611c6290c62308a1fdc3af0ca20fea3e7c7cf0fca0bc2986c6cb26194cfe3728740a67b026401853298cba4ca2723c6e10dae391a99dc6e70b4111a624b8468992b0a5464a47e183a2030c3f082b6a673155c370887ca66f1adc3608deca66b215c44a529ba536063264ac29119294cce14a8304a663055409a532f841607b2996c07f08554cae0a8812ea6530c743a252fb885e4bea993c07f09914c9631c835ea6470ecc26d53218b9e1c4a986c6e726194c7e359931d86820d6a98dc6ed0cb21cf298cc6c910f94c5e1b28466a62b168c1b28598a61b170c2cc859f0c06196c8f4930d03cd2186430872aa627196c2cc5311835e0712987c0e504c94c360d5857ea6170cf41bb53098cb21bb41cd83a90b314c1e32c86ed0b42166410685e88b9b12ec2e68710a60b0c749585303a2924c068a383ed20ed4bfe0d981e6a5fb0d3c401806aa5f7125c23352f98d7215aa97bc87f0dfa4bd64268886a5e7211c2d186fca5e3452c8a3846121c515f62eb857ca5df06842a843598c720d6490852ed90f6229a975c09f017d4ba63a98888a5cf042c972c153025d4b8e0d2921ca5c308642f152df8d72169c37f52d984ca099c11281eaa58b06f43ea52bf813e031a95cc75d0fa609ea7e3c62b1f8d22b645691e6a56743fc23091c0a54b08140fb8874a5471e243a851eb8dd2021425c871923d61c52950c09f243d4a3604f80c0a50f1974942c6e50e7949fe36f88ab24fe22a2941c28304fe022a93fc853104a1e9c23385a309261c6293cc65d196d49ae18e92658cba1d0a930c6ef202d17861ff85e0a4bf0394062525d893a479292dc20f0399496610b85e2a4af042c09752518d76128437e524b8eba1f4c13e52498a2a486621b84daa3f3085c8f5c6cb0bc53f1e1a6856a9e7f127437e4ea984460c2a408c8111c3320942334a9f81c60312456d1b90df64792452c33d06f522668fa884e9127125c37e47d58d8e1f52448c7211c3117fe32885fe911b1c8492f488b809a3f1a442c55724d5220e20e8a9e8f8709b43e145ef8bde4862440c71f23f115f62ae857c90ff1b7c951487980a647aa213c311084d178632485e090eb155c45648738d4a3cfa435c727250d218e3928ea88fdb011c3f647a78aae1e9a128c05104a121661879264860f1c94183456b8aaa15aa08bc035022d162e2ab858a838300dc0e041c3806e070a0dfc037037d0d4601c8350869f00e41a7435380720d4a056c033015902be01980ae816300cc0584125808e0492091c047024504a60238128824f011c0934121808e048205dc045017502f602280bc83ab01240ea41d78092075a0e9c04903a5046e01a811a823300d408c437180960dc21b7c04b06dd1cce39087328b1b155c2c648459132211242bc8a510c52136452884c90432294410474d90d61d32400c86b10011ede43587b68f5f21ac3d7476d90d61db2420c86b10b11f4643587d08ef321ac3bc481b90d6206a403c86b100d1d2e442874a8fff221442b47fb910a1ffa3dac8850f691e36442878c8f0322143c047c18ff61f02414c8411051219643a886490bb21d44394847911a222a3ecc88d0fb1))) (q (q (ReplayFast.packedGroup 6 0x35b66b88d6d0b4e35aa4b0c12312c212a2a2cc773017551560698091015a1da63b4818ea7df4fb43ce4e2d8aba158c45d4e25a7de38942d88e2ca7df169c2d48e269e5f159c79753b3827a048a92ac04b008e3bb2919c0d92495481e35186ad0abe15841bc848ca0f3407480a86fb1f9d403629d85391ffd3f2e2ae856304260722765cf2f08a63ce275bc55d0ac20d7a41ec83d0eb936b696680ac95274054803853d1e8d29861588ed494a33da4765829f1f9529061d293e1085126ce1cf835e933315742af807500e6178a4c8c1eb04c1262e351869b074e36b24a5c51316d122ee10881c88b2f1b1c2b382a08b2b3cac78f829f1d7112167f8900d08c23bda23fc55d0abe021c04285e286e70e9c33b834581e210a2125c17102de00c2003c047000e41aa02cd2550951015e301860b04c901560aa847907361312003c0492102001c162908b00aa012c849917f20ce015c84c815508f20e6c2628fdd0d961c2484881c700b2427202bd17f20ce01248408007058a422c02a804b2126092c2299091072e015a125c0492102262c14f907d038e15dc365909d0df6294202bd17f20ce015402583452125001e02a804b2126092c23c909900ae45fc833800721220d167ee833d00b615d41a2909c800f45fc83380570096424c12584792132120484d845b00aa012484084531176262c1b980070aca071c83e8567053e4274845870b27dd0dce02785330a6241dc84b815101de022c91b820721160a7c83e435381de108a02dc33d06bd015e0259093049611e484c84812136116c024908106e60e741cc83972456427484b909120fa14c42b3800708a645fc8334007800e015c02d84a906a60b3640088308497092c04381348497092c84c804b212601248409079213a0b34099814f02a6419c84587190df62944229930b21210b3602a804b212600b4015810306f6419c166834580aa012484093ef21161bec528899908a60a7c848907d0af60d7a166c04b2126012484085950d2e3f743659455212241f422985671481092e02590930092420483c909d00aa05541cd8133098a040c7ee870d0d96419c848908b038e016683e829f0ace264202ac0492102012c8498eb71d6a01540aa84790736131402c8133005a4fdc2cb837a80b3013c16882cd058a1c4c2c98fa080ab0124840804b2126013c75b8eb50496022402a82d1059a077402c8fa080ab3ad475b804b2126015483b8151090a01549b2907684973ad475b804b21260124840805520ee0d140a8824b21160b1423f813300564fdc2cb81ea88ff012484082c502a2012c8498eb71d6a12121a2c151059e121409a424b80aa41dc0a880492102012c8498eb71d6a092c041834508fe121624293f7025d11fe09992330b2e4fda1a2c2d1059a0164359834506ed092e16f805520ee054402490810096424c75b8eb504960b44166925300b204c2125c0492102012c8498eb71d6a092c0f5802b03660164099424ba1320124840804b2126013c75b8eb50b26165c9d9909d27ee1bec09988bf06e6022a02cc47f090a1aca02ac0492102012c8498eb71d6a016423f84850d664fdc16681b300aa07ac042920680ab012c849845b2132092c02490810b264ecc84e80550df64fbc845405580aa015c02d89b280b3426412580492102012c849805500ae016453085870b26165c9d9909d15260a9c162908b0df60bbc3f2894a95273ad475b93f704960124840804b2126015402b805b00b24fbc84586fb14a204cc043814f20ce065422987a121221ffc19e85bd0aca0d7a530d0990092420402590931d6e3ad4452909128b25174915907920fa160c84e85671482298424b8a92a8bb0b4416686b328b70d141bf5459a8b641e4a2c81530e31516e16882c50e295166099907900561c64a27c20b03d54ece2c985970e21092e02490810096424c75b8eb50a5214f4299909721360e649d78481247a0df4016802f068a164c2ca85970d660b34099808500fe079c91784230c6e19ec125944ea40f481c9d9812ea2ff053c8bf545783560712a2ac1c9038e084c2cd54538b0a084c9084c4d8816101462654078d72501aa28c0e125d5513e33a866f0c3d51361d984de89ab10cc26a544b8d020cd438c5449a43a022c2ee8718a88f1b749395401a802221aa22c02b0391510e3bc879aa8831bac16b543f8c6250f6430872ea87750ec38c84bb097a1a0e95b86818d06180c340543b883e150420e921d0e3150e631b84170cf150de2ab887ea86b054409847458a361d12a11d4230cc54bde32185570b524bdaa19c89d10ba198aa18c437090d37e636d8df8a85f1d7c4a5542da4d222bc939542b8a2a454aa14c1e905a9509e28a9322a84b49cc2fb8302888b1f64423887d054611143805423908e21c2180c5fb060221eaa10c5c10ca619e2a0fc655196d50764328866a837145c39e541984260732a0bc3a306c5505640983f4a8270db4442541184420c0aa07c5a304d61992a06c1ab03cd502e0b284ff23fd502628a8486a7174e2c45454078b6215aa43bc7c110ed501631c83dd07ca484407585d90bae022aa00d1ef0e5d4ffe361872aa4df49bc39752ff886e482a2e7c5cf25fe1682165d3ff02aa04c4290847105964ff2600d401280a30042748c08a80b13942798c16a8071774036808aa803300c60884ed183d) (ReplayFast.packedGroup 6 0x1a5c39f55718c5618b45fa556f843e09b47fe89ed2adb1f04450556b90c249ca53fc41d14fd55a69ff92ab10c5559e2d280c2a8230a4ca08546d8b6251b2ab2c2e30dae1bfaa56c5572959500e2ed9402a80b1b2ca0248918aae2242aadc6232ab54f2602093c8aa67050ca9942cd871a0b32a4cc14b293112ae0a384aaa5fb0e0c97e548d83f25232a3cc14328f14fce0a293f28b9f1a9c2e752f78dbe4bda7d0c0531f4150b636e942caa8f0534aa3553d872a54f26bdc0ff1af554263689508a973034ca5c55638a5e530a2fec13d031d0c062fe8300a7c70ea49f1536d8c724db2348c5f50d2147ae04391ea8f8719143e1524f806a493aaaec2952ab9511e3209446aa730e54a9c5537828a54da4f1c04f13c552760a2949ca94f0344a5354a182825282a9fc14302314e7e065939ea79f08649e745cd8dce173296fc6d325bd53be1d084c490ff192443f54c1842654fa2b8c3a70ae14eee10993baa977057ca5d5459829e5302a1bc20d29dd0d4e2a38352a80f1884a03542182b204722c8c39d0b2150363249436a75f18d4a10537f87324eba9bdc0d126fd4a9606e937a98471b6495248758c46308a42cc6d910e91fb609d87ec8f4f1b643d34251841209423e5c72510b109ee067827b28b21f2a103c207281951ee071947a800f0114003405b872e016aab0c3a11d6d1f4e37687d2aabf0e647c142598c0e09628fec1ab23f9458e1cb9162a85b0c44a1688a2aabb08841888302aab72184a2355598ba60d622f5c5eb0be64e62aabc5d10d96259aaaac6f50b41554e1d484c8a57b085495e555186ba00a405b554f841e0712a7cc35b29f20d7aaa6c3a50989552e4208830aa930e641be55478df60bbaaa2c6cb0afd096e113825b0145550e072928caa8312cc244539187464e42a9fc57903914f2620b841f27920d6a9bbc0f9028e4ddaa9ec2052a7705343af5539829a1bec2575537853e046aa9ac23d28e954ce22a9478a60f4c1c2ef553180460d7a3e8c7d10f4554be3748490aa5b039405f53c181d64f0290dc2172435029605380a50c3d54ae1de94deaa5303c410b86770519549e1eb94deaa4b03942114a758c6e187a4f1c15114e90af614a82bd13c60c0a166c2cd069d222e3778a3690e7093c071888a890f12243748873090d548e1cc8378aa432e5c5ba850d17494f86393865d0e7a1a8c30f520fa6fa03fc907426781064f8212fc2670c26097aa8fc5570c7e217aa8ec5c32795546e4578734aa33137c27084370a49545e2e38718aa2b4c941f143df87be0f8c31c805aaa2703849465511886e146c26d550f8d3e0b5aa86c6df092e4bdaa85c62327fd542635b943caa0f194c2cc4ddf81ee377a9dec13b2779541624081308587054c161812eaa0720c42565501a59a535aa7fc6350afd4f061eb80b68227044c9e054fd878e53ee04780cb015d53e631c857ea9ef00e41c592988ed31da405754f58736022aa53c097294d52c609e94b0a9e7039406054f1877a0d6a9d5c15f099127a61d489e88f2704943c98370a41f483c09049e982be27a2255c4ab275620b2166c2cd095153be2c981eaa9db164ca75c39d06f153a61d1835ea9cf0e641bb54e582c21c3c1d484c4a9c70e741bb53efa7de0632a70c0e10181537e19e839706b553761d084c0a9b7035c1e280aea9b30f1c05754d7812202baa61c143298553562668b989af704f46bd8122a9a7086404554d185de533e3f487909bbf04ec9d68ddea99b023c06580bca997174431a867aa9934fdc0985297831a4a5c17754c787360ddaa62c79f032d530e07b9478a983040c09854b9a59a1ff4a5c54bf8de21d02a5ec929124e022a9d3c465274d52ee1d28547098d52e61e4834f001a02ba9e6c04b279952de00b801f011552d60d7829a8ee3005400e808a8023004400483c90ee202baa59c3c9015d52c6023929aa95f4fdca4a4353874a0d4aa56c87b109e163a97ec04b06764bf29d8c143276152ae23b8d66a7870e8c9e15457840e515aa54c7a10319529e1f680bca94b020404480b7294700a41ad4761806a1d826b3c15526a127a601d80e70115266e35b872a8e3b27a438e899b09e613d46b349e993d21c72127c24f04aa187a9ebc45527ad52862308122a93f03ac1e8809d016d527607c829f022d526e04280870b26179aa4cc53908a24f9aa4bc577038d52560aa84770261524e02494918eba523e3f482eaa91b01241c485890eba522e3dc81d6a91304f407f8d7b02412ff607c814708a204645fe84a888fb11f408781308a43042c290548786fa0dfc0418029017d48560419214a90b07cc0d481c2a9070864108857ea74f04ec9d3548181b250baa3fc429084651f631b83e4a8f7028412780bea8f3063c9268118a6170e5c985521b81e2486aa3bc039071a4a62a3ac097017551ce2308efca8e3013c028939aa8df3ae40a38f38a8db16a46ed54638276377e07b81209b37157ca318ddf069a366c6cac5a51b29518e2d885a71b260d346f24d81a8c636047b44ec58296050c762546b8f0604627d5c0df1f5551a606980910159519e2ae8563272951960ad84c8a8c707fc0fc8f4ca8c3034c06d8e809f57026405f4f8fa8c23eac0fa8f8ea8c3080c0fc8f72a8bf1e3c091545d8cee4b82620c0f91881379e43287f10611377e2ae855f1bda35c66ef85a51bcd)) (q (ReplayFast.packedGroup 6 0x109c3e5927b043a2f6c32b9234acf359cc56a4c8d87d20a546465671ace235242768d40acef4ac471786d711161d5c70084ff092e119c1b68dba9bff1be424785571faa125c6ff5671975e59c4b3984ed182159d6b398be8ace359c41f48cd707d232361498c8c88871aec2d88442ace708849b892ab060559c614a8b40acdf1c9411095ab875a56aaaefc1d12bbd0aa64238d9905525672b36c6d1252159ae3208df8acd30a4c6d453838d7610bc9c156678abe177c80e56658c4209b49a58db79b6e27b2b31c26b05be0cdab30c1bd26961f6c152558187fa5602b2fc6530dea302a947c285251d597614986d127330c4c32782232731596e39085570c8e5072b2cd2131085595e3268736acab1e740ca56538b8219eab28c651075a217ab26c1bd1e01592632b87290c6e585ab14c2f503320cda1f4c3e9175d4c56142825e9c3331240934d3d9c3222a21f4cd3d07d20c345d886d10632592269ecd3d262a5934b14564f8d620a641db84e2ac9b2e2c217871f0d762d04587831305262bcc56a93711136211c9a288932bd22ea2b25c6312a1159265a08af3161e55a414985eaac534c5437c848f1716125c8e0557baaf255ec26d551f82e20ee4271551183be563a98ad629086e34f436886bb09ee2d045b48b0f16ae0a4c32683b32416136c0b284ff0e5e50f445385f324020c226d5c5a72695163e323858e8eab088431887549a7b2ec41f4c31b07d134ae1d9951098171b5424b842f104a211c233931511250fa6b149623175e1bc451b83e90fa613fc5d5862317c2226c4128847171610bc24b86d51126119c2d18d3c87d31c7c3788a371756188c6958be1113a226c44a885310ba1aec587829307d210bcae28ba897c34ffc9b88be087d336ac6058dff0c86088436985a92a3e198c1f4858aac8f211c35d86d30b524d1422086fca66b0a4c99a93feac8b18c4ab4564389da2e62b20c209051958fe378831b146d0a6614b8298ac7b5444308961aac771844b1b56398a36507ab1bc4370a36138a3a2c6ef0e8958d60e8858eac571c84b1556338c9e49caaeacff32baa1382b18c6f51431252e4a58b8aac5f1904311956aa80f16c4a03962d889a1bf2a12c7ef284958ae348869510fa49a4a12c8a928491a462fd8690ac532e642768baeac4f05fc1f1562597622e642888b689a8b0e8426444398916122421c83789a7b0d942cc4d2b9a7a34aca868d44ac471bbc28d8740ac43111444d561f892e302ab0ec41506bd586e28d8cb6ac331bc439f56178766482c7f995d5887610f4aea861ea6d701f4020803b00ee51fc9b55615873e0d8a414c0f7027620a2951d2a30245572eaa983a92b95166632c8598a7071b549c18892ac270e841b15611808200fc2c2560f887a482ab06c42f08d1582e1d983e2ab93572444e56098dfa11342b556078aae19241d78864ac0b17049e553458aae4d12b01c203285d580627b84ed1b0556d61f195b507c93666360871f2bfd35e6360871f1af23664affc42f2b894e3625986e9271957f60438424ab070a5cac181df035a1844ac755fb83c2503aafcc03b007a0622afbc4bd096604caafac6cb28a557ce1c9875eabe31b9c2cc55ef8d3e1a9c38b55ed8b4618e4aa255eb87d6162a3dbc7b70f45110e37e8443280d57a62d193caabcf014402985a0abcb074c3db878e9ca718fc72955e38dae0a4422255e1a59e103aaefc63f0b521b4c2c655dd817a576e969818e8ed302440698768abb318e49084829a6c204823b2c6df0aae0ebc286836d10521d92ae2c5572b89575e3dc874e9b9f00b40178dceabab089c11280308cfb1bd433e55d38c5a15aaae8c4370d65573e28a943086af00bc1ab945285330a6401848938d76224a2cfc6f50b3d567635d959cab8f190cae355cd83ca0b52449c6d51125413682783c32099572e04285e8ab931efc11955c78802198aae2c6df10f9570e0e782df05a91d8e41d8762ab831964376859aab7f041408e44458d761112adec3a106b556ee24b8dfaab1b08940f081b6a01756340b9431f8cba0c7c80555b9839e166aadbc517289911a636a8468ab6b104c1af55b3805a05caad8c11302e548d631b9234ab5f1bcc50c55ad81d202daad5c63310c90b0e08582c2a517190c94552f583a24bd2729c5a90cc939267298e3d0b4e3922726c5b11c990f6e5e08b3303a22bf21e9c3d307b6187aad4c6032b4f18441ee55a587420d7aad1c6450cc956862e186e70b350cfe19f835aab3f1b2c2e1930d0afe160c1cb833d0c720d6aacec6d5092e1c02acdc15b0239566602983750061565e10581e8ab2b0224262484d909a21b2ac9c15502614fd60f293f4a6a71bd49a955918b5238eaac7c261243e09a297ac6d30c7e16a42c692f50dfd5636014843eab171c8c218887aa3ef15fc8fb8584aa1b1aeca8648698dc6155c1b694ad10d20ad4414c82908d5514e2c2945303893a4e429858e8cfb194c33e8e93143156260f2957505ba0b54016958782a604c2a07c65b04c2503c2cd55858a3249e2ac1c22503be06da90bd3cb23da0e7490b923d09c156061358680aaff18a435f856caafb55e412584dd09be10f4abdc3b9006155e621d83b709b548862af8a4924f5106620c92209bcf1c946f355778dca1cfa954c65b279607942d192a8aaeb47b4a7193caa84f10dca1355738c06) (ReplayFast.packedGroup 6 0x3712410c519196d1f5e18687568f8f0e9421145998dda16621d8c41707c60f9c9ec83b129d250e20edc1db2ce916be20b867e88d30c3c57f430b882e587c2a4819b280d064e1538725052a1b5c609882108d20b8c3eb830b032613c42798ca286170a9c39282950dae304c410846905c606841854469892e10bc35d86f917a10c2e410842f0fae304c35d86910dae1be414a8725054e221c18584ed09ee32744c1897f0a2e4c6c9359653194230c404281391b3211a4b1d830f0446192c0e881ed0f8e16b42d79673048a48cc894430b8a5210bc14a8725054e328c2758cc70a2e4c6c935854d2ca6333c61c808502b65714187822303a207b43f7830b2252493c85f488799aa13dc65248218fae304c410819309e213cc6bb482198261f5c41084f716a5208660987d710420b8c37c82a7110e0684b4d8517263649acb3e96531c1231c404281d103da45da443c6911826382a410cc9b09ee33023ebcc130d761b5c37c82950e4a20840c9848f094213cc80987d7085e215c44395fb2b391f5e410819309421be4609848f202613cc35d86d7052a1c9466082e30e0222243eb887b08920a8a5e8d59d111221ec7e6901302c2565417f4821986e10bc35d86d7052a1c9441096a3104230dcb438295197a56dc28b932302ca4c6c93586a50e820c34b398bd10aae2c4a5e8c42f0d761b5c14a87250d2a49a43e58bd0997b208465dc4ed1619208661b8497085e5a1c60986bb0dae0a543928b1905c65674444888710f620842ab8fcd2026539498b8bc0986f5a1c60986bb2d2613b461b82e303422e2428b931b24d6587c5c78aef25ea2e4261bc6d7052a1c9465d81a10a2e4c6c93593232c3e32f461b842d2d2232fab49cc1317295a1eb49842f0d761b5c14a87252d0e5a7cb51c2e32b3a22243a9887b2d4317b49ff569f8d222c6ab4ec4f309ca2e8ab4dcdfb09d635dab23c0872c8d4c5e376931b0b3213fc98b5699882e4bbab49cc130d222e5a609cc132c7a5a4ab4bc30f15f15a4eb49819309e65a1ab49cc130d22509cb43968f89ee2d82b46c5c10b01432622690c8a64f020c993564780fe1092928c63f0b524942a0fc643080a198a60ac63f0cc5304eb468c13283e064c279969298275a34b4786ef052a1c94b4984f307d214640d0931b0e7a1d042a7863d061a0ff4b398c150c46304c2d4964710e2198ab4ac09727415a4eb468ba32d1f5a4ca0f968ead2713b427283e90a32068498d854d09265a4c2ab8bc0ad271aec36b82952b16222437e9423978216a45e35251a8464942b48c5a92c755a36348968d17495a3e27281929b8b0a546e2568d8d225a22b45d21306115a262768bcead0f1a445e7541f8a32507a9afc0f726bd5a161118302a51718949455683880a19a2b40c6410cc55596ab28bf8ab5718945fc55a78c9a56aaab2c4f118111f463e8818c92c305044b054c183565302a16c61107c933ee67d87ee8d1f1af4ab244d38d1e134ca12c7250442189c4324d5d880a102c6ae5407898a18dc20b83a90742569ca1c456d8d7218ac2b64691a85a0c4414a86d7284a211c96b87d92d024e643488be305c61af4ab282a305420ae415b81f9280e1e149de54078352501aa16d6810d2250b2b38c4172ce150b6110942d0c9a369ab40c6d70d6e17aab3fc5a92819501e3dc87b103aa4b7c0e046918d761a44a038be3044250b43268ca8acf70884b3d54078dae17aa9c2c64d0a261cda2f5c295062217ac3959385280d59f6b2981610a9959ee320942cacef1824308867aaceb1bcc32d859aace318dc94756538a9a55342a75643882e1a022cec6530b3958ee2ab93c50185587e20b854eac1f0a1419055fb85c62c62af1c6410c9a2dbaadcc4ed167d566605983b507c5186e30d8264aad71bcc245555b829e04ca1f4c3e903262ca29a7c2e3269d5466b1d961a8887211c35d85550885501e2f5956aa70b22542fb92131145110e221887ca6d71aeca034e9387665462646c01f1919380e3ce819090ff194c43f419383262eba700c6412ab537fe32c86ed2b7104de09b84bf2c1d33ee3ec82a08327064c1868b4119f62b52684c63726d533ee14a967299d756642d04c8d80e20472610c21524852fa603f828c97c34d6c44d469185c60c4414a86d10e4a509434895e2884f169c3169660855307443f792d7056d064e5d7842716820aa4b2141918322018c0c942a987d22ca45f48c8d05522eba234c55717c10aa65c5842f1842226c4128847055256745d482af0fa613fc2344c21a6e22b52434c64910d12fa664683e91842342467d8d0b17d222548f7915f19d52fa69b88be898431be4646848f0e4a1aec36b8295062238dc701842f092e404c43e889b26e23082646d62307d22ca41888bb098373a4c4134bfb844a57ea5f0c5a9270525063e592c7018524fe32b87c504be083496c44279682109cb38487f8c6a594a213cbaf191a109c37c848f2ce6587c8e0442790fe32344a084272ce6307461094470c46229c3a98be0884f3f6c49f86532ce613dc213493face610dc27b893e928332341f4967490ff323439283e90d764ac4b118dff2cf234247178e01270a10bc43d8823109e59dc71985a910fe36ea213c4370e5230845fb8bfb241648d43268165043a109a49fc7291842250449f8c1b17ee191c944920b114e05940b8816f2402)))) (q (q (q (ReplayFast.packedGroup 6 0x30660fe82011ea12ffe2af856318312f965f28c2f14a21a8c357855f0ac62ffc18682d5066e3066144828503d12ffe38f947114a2154c2ae855f184a253c6148bf30c524aec5ef864b10c6088c3f888652b2230641d78bfea5770c6495d539b8d461a6c38a427d8402036413e4f7f83b2086a6f9cf4d0ace3dfa6f5cdf31bd629447b2c6a30d5e0a241428fe9064a0b52797c60d0c0a19ea763caaf0b4e2af26f9c32f1bd7168c3028a510c1a19ea6c1cdeb0b4e37ca645c6a30d5e157c2b182d704a24e6a52fcf2f1e3d294634d8bc914a2168c7634a51a03a360c52f8a5117921a8c3578f6505aa0c642ae8c2f1c8a59946454f6594be5c3a6c1ccd514a3294452fc2f70abe15742ef8d8294a35c7c52f8f652e32294458d57198aba158c0e54f659792297c34d8ec792ce390a52fc55d0abe297c03e807b0bc5297eb8f8f9b2e3a11fc2af855d0bbe1a8c34d871507523b1c52f84c10262359c0d08025016e062252fd4710d5a12cc23b812d24f6547c52f4ec78ac21574b8f94e90abe1a8c2ef869b0e2a0ea42f181f11f963e6c23f9471054e3b1c096939724f53b1e35681311ace03d490585272a423b1c7e28f6527e70a7c9f94d8397921a6cb8c4a5f9b0613a452f4d839c2a13d46c153978c2a18149cb571f97921a6c8bf8f9b2e33259cb8c533b87524ceaac8c5630ac256427cdc6a30d5e0b5c9cd83192e3d0a8614982a09d773aec2298f9aae473db47d7822d1d195c867b68fcf053e3b3ab8fc20d1fd15c762ae855f2e37020c04085e2a9d7157c2b094eaae333f1c721c55f1c8556461258ff29c87390c2d885a51c9d390e2ae855f2b22390ab8bc6611f5d1d962198764ab8b57143f7436187c60d82b8ac0092a7d5c4e2d38fc6ae231c541d49258ae1f1a8c2ae855f0d36177c10687152e1b0ea42f1570ba64e5c261d28428adff5bfc5d65665843e5992b83c3a70e615c1630586130cf55c0e28c8740ae03050c0c656ff87d23762960c3a5258145a68b491a3045a417ab7ed2a724fa163ab7dd121208608b489956f987d22eb2b7bd19f22ce08b482e4a3987d228e2b7ac53b0a72477a906c29924195bce372941aade3176c2ee808aaddf425c1f991d4addb47848ed83ed21355bae21b9322add301c403a84c0a69719349a556e780e201d426256e58cb21bb4af355f18b8e57c2b71c04f00a61242b70c29105c61112aeec08f2bb95b7e0a093a0ac6f0ac40eb54f580a653d23a2d6370c221d12742c2011d09228e453920111521f6445587bf136e18b411082930d8e06f464d88a32dbb08bc15096a7054a15bc1c782031ef512be41784ae9f13158c0f78f88848b192c12256db84420c4cb6cc64f0d095b5e10a828cadab0e641bd56d3863a4aea936c6df24d95b4636c873685531b8415456cfa8225b369018cbea63310c498c56cb84da4a2a9cbc0b307c94a062aa862925023be2350c6a106111cc62af855d0bc91a1e4db8c9a8d0b1cc43428687272d1a1693986850e61511e1889446a9c74ac40f44db18c461caa1a1c5a10b360d0ca714245861e37140e88db104895746311956899f70a4c43186c319f549b6324926c8fe7083416946938e52574217ac31904c24a0c09582f505a51a2e349868b06261fcc75456c9a5565a12b63c65916895b1659e819316495b0e0c98b32ad832cfc0c98b268b6b0d2c2da856aa527195494956bf8b4e503279fc6d51e7d5af631b84172d770ecc1ee56b98c7e570ab5bc61d07b95ad68cc856722b14bee36a92faad674ba44cd56b186364ac2ad7c5a306ca16620f1c1e32b5d5abe2d387a6ad5b2d2c694c31315f933a667486911a515aae2d1888c99eb34cc3488cf4ad531a4459156a7846a0354117548fa91e1e42b52d1e10a8e4532399c3130e6533be3488ceead4712841f4560986521a02a04c6290da2169c95388ab115226dc4239608911b194ca1c47358d3a1a5ca04473384462232346c7350e6617dc346536181ee04ec9b053478e4219341d688650fe222ac9a383029837306c235569f8e420a546d488a2ad3706842a756938b4a2efab48c0f1084930562d28c14abd757ac33156878dba17aaae1c89b108e227442986d30d6a1a7c34b858d2b861bfab39c6571c11573634f86972b9901569a9805523d919ce339861eaccf012c024858eabf71954a0d55c98cba1cfaadbc63115ad56561d28344a8db1934288872ea7172bf41368ade9bdb1b449c5966c9bcb57249b84ddd9bba37b42d38de49ae351b46b84e418b52169472052af8d964abaaa3c5d10d014abe32a86e5255d4dae368936aaa6b0e6c1bd52af8c6a1744a658dbd0afa19e49578712a9a70294ad8549387da442aa03c31b297d4f761d394d2a79f48543e3538d8a121b6c948538585ee1bac38a534b8da21cba98bc2910d9221ea3dac78d0f6a4f7297ac08f0175499e09a812f0dd24fda927c70d08e21aca91ad1a12182114c8cc48999132030a919c0fd089251e22d7c6370b5d36ae3168daa9f8f1574b3343578c720d5a704c729246935de10295469a13033ca9a4cbf8db64e1265ecec91a11163e36c858e996f14549c64c9d8d8a3f1a64dc62d269530e61d493ce917706bc45d4c37806e524a424c62d269606f44244c318c6e19ea609c5a71c7d0aa614a82a91b892f4628b86030c12260ea0d897f8d4a136a443c22324ce) (ReplayFast.packedGroup 6 0x53a607c87609ed307247b4530f84324a7a160c60d0c2e157c2b1820b03d207ac91b82c101e24c3a968c55d0abe16c42d48a8c9a33013c68c500d8722103c96884a886c33f9c2ae856129d20d8275bc539032d0d867f38eb706c139d606c80d31ce93546230805886c30d840c5855106c2403430686051aa153ae02580491f013dbeb7c8b7a9aa33dbc5d686791aa240727e0c1491f8151ceaed9474a8bb0fb435454039ba6169c6e84fb5a02251cc7fb49cd9eee27347da53ef81fe25829afc6ad0d5e05fc08a533d8432490a97ad00307da3fda95dc13b26bd09ee047827aa4ef142cb1243619fce0d848038eb7873e3ada925c4cd08ca4e827f8c55d0abe3fc2800c3872a753fc633b92589d970b1476543619e8e3f9c1fe81850c2a1574302856106c13f7e80e9717200d3bd67ef900107da3fc2242c4851dea117422f8eec9deb3fbc2328ef49fd305449a84fdf87de0fcc7f54e038f12380a7bccf791f5e2e147edc4ef16f13ebe27584f717453de65af8b5509da2d427b2c529031d3cbe0698d7a9db71a8c3568e4f809e014c2464e25809a4cf26d5c13d01fe4fba273c4e702d9355e1d284c09aa315742af8e249a33040c93d4d118a5e17f22dac55f0ac25b52175c4a92d4612b20dfc20904a63fa2056c09101aa02b207dc7a10fca1e7c3d5877f028a00d40fe829f2a6e045c17882eb000a003c07e80fb0dae1aec3af81bf0386215c31688430b6933e62a084da99cf023c0564c91878e02c2643c5410981321610c870f2e0d320606592f49887036c0c74c37809207e43ad4c138292491a528c269187609923e8c0d90fa209da4f6c0cd01b23a824e4c20d2e0d25e617b8eca91431a8c34d970f0e251ef62d385a5178911a62ae88a10f7a2eec186897914a22c6c5a6846913da2b840de8c13139127b630686170abe48aca338260939f199493b8db0939b0ad477349c99eaa3da41568e3b1e991ef65288c9114a2273c62189c91a3a2fb410f826b0abe345c2ae8d1112f21a8c34d81bd13da1ef441d957f1b56168c4e649cf93920a144e48979189632124e6c7131a35272652888a1061a157c2b189c903de321c62149c992f222841868a510d46183430b86050d36098471d87130cf63212450c8a1190227244bc86a30d361c543898a511396273c30686051a3a273433f85dd1106342c2798cf8939b29442ae88a113921a8c34d89790e26185430285611a32273467c94e909ee0f7467349cd94a2157c68b863f0aba344431485a307fa50cc77c49c994a2157c4508d170aba344468d85a71f8e3f6c1938a511142346c640860d0c0a197c797867f1c765c1c0f882131aa229442ae8d110d72157c68b85a7139227344bc8faf1f9e3db47c88f47202a03640a48d1d0c523be444e89b70ad60e3461b81bd24953546528855f1142345c369855d1a221ae42d384930dfa22243a98ef91a393216528855f1a2e157468897131a3522864508c81864a3f6a625c6a30aba157c34d97110e2530ee2af8563041207aa530ca611e55228658d88a118760a444bc86a30aa615742af85630d3635645a28d5103962fcc38f86c30dc218a40de8f5505c6304c6ab87d52cc2215c2248d3a98772284609855d15c24b2c5dd4c1392f21a8c302869b0b461f143898c12914322845ef855d190218343028c4b18764b2c2d1867b190938ee2af8563041a07aa6c1c0cd191302ec3b9879d031929865308f22914322842af856314a208dc0f78e4f1f21228664482950abe1574b4287f124d2214c45080c31c763be47284c898abe158c528823703de3e44351869b12f2168c389823714a2157c64481931b05393e5a281d1189525e64bc901d14a23b2c7258323065e25e46f58c85190f3e44b8c8fda990b15742af8c85190e16946404c899c9e346c0e88c889c97183430b832f1ef1390e76d8f329827390c2ae855f178a304c7254edb9e4616247a14ebb9d764072765c55f0ac6513a6f1cfdf0ace3d7a6c1c55d0abe360c6f14ebb9f2216247fd4e319d963ae2558d01d1fce159c7b64a9394be3d0a537cebb1f4925e695d870f0aba157c4bc92e1074e2a4c198855092f325e47188f6492f34aec2ed870f0abe29442b1821903d653aca2e940314a2157c02789cf156225e490381d114de3e1c76d84611f01500e95d82fd15261834302867f083e500aa2ec60d0abe29442b1821903d6185c7bcc32304c12a4e191860d1526185c2af8a510ac608640f5832f04c138c62ae855f074e5172549c55f14a2158c10c81eb06463f2c7188a931ef25accb8f8fdaad67157464096b31ed95c7e2ae855f074e4b8433b971984763eba7bcc55f14a2158c10c81eb1f2138c6528855f1c6231f468581d11ef20c3c6a54a93a5761c3c1988a92ad6730ec0de8bdea577157c2ae85df04324aeab2cc7c104694b2e64d965928212f961d48be49ea30864b834be5842e1cc2528cbe51ea2086452882f725775c1c7b2c60d0c0a0cbc33f4f5197ca29446f5c60d0c0a4b2a614ce691e4e08b478f4c25ad661bfa5ffc23d1e452f96a388a510d461abc5f28bff064e0b5c16a815118492ffe35186af17fe0cb416a4c258c1a1574302855f0cfe19ec1d380ef041a500c2f24be59bd62f9458d8c250aba3ff444e89b719362eea612cb1b14a23d945f28deb0aba391464d884324263564a08830d066d)) (q (ReplayFast.packedGroup 6 0x292cb708994927b005c03c807700f601f44718997112a47bc953807b00f201dc03e88e30bd6005c4cb889523de4d2c49e899b2c0a28824cdc5eb002e01ec03c807700fa238c4cb889523de4d2c50e4997923e24d4318899b0bd524f603d807900ee01f447180170bd659b49a58a24926b24e449880170bd61a444978017123e17ac35b86d100f201dc03d807d11c624d449e89458c82188ca1e493d923e13b401d8041126624f44a2894f876651f249ac07b00f201dc03e88e3002e247c2f5862f2a12193449a45eb928e247c52786c1002e01e403b807b00fa253c47189c30dba17ac4f3494f923e18c44a789c3002e1b7448f8a4f0d8250f43268a28929f247c3188a4f0d82005c390803b00820c64395889d112a26dc42e91ef254e2a949e585a3132e326c5489605178a190494892a90cc61a2410e860b0c3a0ff442f83e114520eb450349178dba5a7a47dd3cb0b4624e464d89888b2f165c8fd45e98a164d2a2c3c50b0c9a50f2250c5a91515112e35b829f1849109e2aa92d4802f005c9118a5d133a005c55f894f084e2a7422584a1034257e2250c1bd02ca27ac14982212d163c02225ca5d09e62a22213c019008257d431c84f71425005e00b894f002e297455e8cff133a2afc18c807b00f201dc03e88e30d7618c4213844b155e196c0f286f5279658142d18ab71b62227444d885d181629b4518864309da507ca078a8115121874924444b957a00fc020844b0b4616a42c08635156d112e55f8abd0d7601ec03e85870632112c2f386352c222af425095c30c9228c2225c03f0082160c2c08635156e5ae46d84427802e297455e8cff13d626741498abf0c621c9435d803f008201ec03e8a9d0d9a15540de8f01084e17a455785e51d8e1b4c22591608bd30c6401f804100f601f49e588fb0bd213dc65e8a12884f109cb3095e9155d12867fe894e802f23a448b801710d601e403e83e92b0a131446c8193007a01044d884970267473c22a90ce802f21ac03c801b00fa14a426480170266116c1bb89d50326269c25093051379128625089dc93ab01f400d845b06ee12844ea831d256227944eec36d23ad04ce099926113b904ce435819311a9005e43589c300f201dc00b801b00f601f418e901725621bbc9138aa506f604cc534849514520db48c09107056a46ea6b2c36d24c5112e225885699ff272c52e8abd032627aa4e6c379092123ee9e586090c3a16149fa82850bd123c66db8c9a91c7273404584ff063e33fca5e88e311d2247c28588fb0a2623c4a1384f711b9343617b833699ff13fc18f89cd011623dca5e851111c5273627f831f297a2734530c8f30a2623924e6c053009e13fc37b8491086e239428888f8905753ec1f695e09013038cb20471781ca44f20edd16303b64c2a2dac6e12c7512161fe854880cb0c6cb81406393da019403181851da9018e032806313da06047a3406380ca05fc031806513da0d841a486ad0d5e15742b18115090a16d474c80d1019e3cd479383a5272a3fc454980c900ca00ec6f989ed1d720d842ae84551486377c95e8a608b6b0614032406380ca1c5c0c289ed00c60d8479c8eb91d32114c07b80d102323cd43be8d750b6a1e24a508f328e2f01949af84858076158c2b08e2480cb3a3406a8485105635d42da80651f3e3b847d2846106c20d2430a860507ca3592032c82b090a35d42da89ed06c20d242ae855f1fe21c5c03282a718760cd476a8f391e86390c79984611c0a519c52f40658e2e3a3406589ed00ca06fc19a8e9880cb1c5c4158ff1090a35d42da89ed00c6019c0328361139a0cd479c8f231c863ccc19d846106e21e4c404800f2915273638b89ed066a3b5238bc82b090a27b44e68c8b18761a8c7f8869b0e2e35d42da946720f215742af8d0d1a2a33fc6f18fb4939b322c61d8a61139a3bfc1588f90939b322c61d832d139935d635186ad1ce21232415ce6d1d19121674680d7200e121474680d5019603241d2882b02be35d4750804d08524eac73f8015018139fe30686052de219ea6bac333105727b47a344859d1a035406580d713da0d841a486150c0a157c242882b1cda151c2da85411daa3a647938f331e7a3fc40df84650792390c1f28d749cdb035c803482ba00e1a8c35685412daa1242242ce8d01ae1a8c3568485091a5b5480344859d1a035406589ed06c239b473f8fff090a20ac7448ed4890b0d842af8f391d5a3e942a28ff1037e12149bc83c91ae93ffe1b083491d6b185430283e4905714a406a80cb13da018c03383610aba157c75a8e991e4e3ccc7f881bf0676118472183711aea3814402834d105612a275ac3611d1315142428d649cff39b474680d706c20d2430a860507c23bc47f58fff08c23ffc1b08d65879211346b24e718732481a736c55f0ac20dfa730c3a502b613024f6ceb501a627b40668e61037e39c4a308ff11d125b5473f858906c2519c73685670aba157c5d94eb5819a487c75a4df380a230ec95e8c8a9bc70d841a48de30b1237cab6ac55f0ac2548a90fc099243e27b27f8c3a71fe1579619d836e869f00341a74e75abca04824f6ce75273a27b2a62d4c5259a1dfcb8a80aead6703640cb557f81f251e2a9dc385253154de1c492989fcf1dfc3cf819086c33f9cab083609b0315742b18f8f272a3602a80d5010eb53b2ea758ecb24a9) (ReplayFast.packedGroup 6 0x56644d983e4807b172433c403b9b8a4aac8f9401987da477200bd0852326090c8b74015817e4272008c2bb124e233c00b803d007e0fc43aa92b10022006403b801512e2255c4b48623007625bc36990d1089645aa00cc03f0082160cab98580802b004400c807b002e249c3aa92b103d202fc00a4011924e1d5495880110032010403d807d0bc6179cabb86032be902fe8e28243231501de493875525620fc415d8011094201dc01d8aa50b4a2a4201dc7550076249a03bca010b4a27fa00ac755002a01dc00b80bf211a006403d8017124e1d5495881e9002a01dc05f88cf007a00fc83f907b20ca08ec14f9085065e42223aac91f11b20fc431187c10eaa08d44674755924e0c6c46a403b80760104abb84538c0650b21f8c011121d0906312823f04824a2cb28886c85c3188c11ac30f2ad101e6186957680db50440de92130fa900463aa801100da18dc03c963f13022afa03cc011119e005c03c8949125624bc1f8893912620a4446e407980f6005c00c81e71d3a01b431b8041103a01e452b89d912be291451f89f30e3e241c49e407980f6005c00c81e71d3a01b431b8041103a00fc03c8eef061a08d44b889c5152e2aa450581bd03a20d348a8423580da18dc00b823509ee0a4c46e8956846b13dc4e840798eaa005c4bb8abf139627ac14887eb11b90046008963f124d004600888cf0eaa01e401f804100f60bfc11a82e1137627144e189cb133e18d447185810e3e58e414989ad137a168c4d8855727050b8611a829108a60b8c4ce86d70eaa01e403e86352c2233fc17086972bf61324b5191b4846b24d414884530d7a08d2229c01712de279c5488dc5258e23da11ac2e30dae08d4170c017007e010451f89d912be18d44718581061e29142d187e0846b1b5c7718017007e01040c9899d12aa277c31a88e30b022d1421885a32c75004600882352c7e27144d684f71346114c49a42358eaa29743aa8abf09ee284c22984ed1501004600b801112aa25bc0c9895e802301ec03c82a705fe233c14886c70aca262445f8ab913ce18a41118dc5061e251c3f887ef2426240c0de89b70f7e1f64780856f054a33ec11a96a7071e051417080110ec1262648f82e3007e3b743148017054e0fc4ab489309303284c27b8a5c92b31c7c10f893d8c960efa49ac9c5135a13b44da49278eaa249a464c6f106361cfa122c2230489128646484a092671b1c9a04907802e088c110892a92072a444f392cb128d23262d885a71541230e1e391968eab1d5448f484b85264e62421c29f21811f0600b88c88eab005c46487550c462364300c31311850efe3178555037a1f048fd83bf0792596430047c18c5e210c425885f0f820f0411a48e98ca657c2461c2232db11d5647480170d82243c481806d0c6e13dc46189570eaa2742481c90712061b4449984f7140d238e31a88e2926713b42298a76920f229c90084f7120e005c4ab898111f62742483c4f31d925be2481c017120658cc939864d12b1240e00b88c90626236247dc31310c52376020881d00da18dcb42921309ee230c46e964d13fd23de01f80410c6a160447185a301862a92471c03f00825a3246ec06d0c6e2602461c6371265005e00b88f7123e13b447442bb923e13dc474401b8b465a0200bc91f11d213dc46e804100760f9c474801708a2115448f84f70576197c03b8015003601f4214942720b2473c1bb80c10a82472c84891d107e64e7a15dc2bb121e114c48f88e909ee13cc4fd4861850a0c6468642bb921e0aec03b80150032006c03d807d0cae0a1403686090c160304924805704c60ddc18c95f103d5005e43088c3123e23a436086310e56225446c91ef002e247c15d88e90d8201e403b807b00fa5a1c46a88cf11c606f495389032a3a241a430c03f007a42ea332c6390b0917ae32086648577005c2f58861057626b434889d88577218415d801700f201dc03d807d11c6265c44e8895136e47bc95388fb1489218615d8017123e17ac35b807900ee01ec03e886111c6265ca04889523de4d2c49a85a32796288249ac017123e17ac36889971136211c44e89b705761adc49a962d2ba5218615d891f126a005c2f58861133e08849b8889d113622544db884723de26244d1893d26d627024c4c5550e42569c4d3493d8082269c27685e9136a5af451c48618576155449a8017123e17ac3688721088a233a229c03b0082253a222cffd05c60a44b1042bb802e247c2f586b70da21c8403c804100f624f44cb889b108e0bfc15d8a3f1376263c17184450e010aee49e80170bd60aec34888d48577265c44a91ef1136211c96b8861127a005c48f85eb0d6e00fc020899b0b06160434b869d0c0618d415d88cf132e226c423893d002e247c2f586b70da2114c4ca870088a7247c49e807b00f20bfc4cb889b002e17ac35b86d10e4201044cf84458fb20b8c14884450546114c7db42bb8da226b452289891496166c17182912cda073c38084ff0576124c08f845f091628ca4cdc9971136211c48f85eb0d6e005c36885a30dfe24f4467899585c6267a430c91f126a18c42f586b710c2247c49a86310bd61adc39580170bd624f436887211136266c4ca899d947e26ec0c989e09337226c423889d10a6005c48f85eb251224f435b86d10dfe216415688d4932b155c01f80410b4616a42c086351382))) (q (q (ReplayFast.packedGroup 6 0x32caed8c8091730c4c9ae4885a62e229a40fc6e70b86203636587128b97191cb6841dd83ba172cb18442b874e10aa3ddc26d2b4516fe01581c48adf0ac46d54199833a066453b451d8ba219e2235c037007218a42b744598dca1c5221cc0eb08490f361cf84248567591c2a540618dca57ea02fd40d24fa457a02ec64706da144c4424001923a245428e800100ba2494482803906c21c9c91186e512021b2c4b387110e26124c25d84b3265e0df411888ef006a017c50a895d13560db40e890bc80bf1b7c38f8557007200d4360842f08b2207c42b805f134a0a444c2405f806a0db4865405d80ba240449285d70d96241431f803906c2017c1be806111c2145c37292230d961c7c159871505ee23bc46988c711ea233436f836d03a210cc3618359852252b2159c4ff0b46124c47788e706da10bc44240618dca488c39386cb267e0c6c03088c700720d8401b803504620acc1ac836d217215e48624359934a261417089d2856726bc4c682e113b508c6084959a80c34cfc37287150656153202fc6e50e4e018202ec9050aae017402f89010ba22432030c4b300ca146421c875924cd017e48086e50d961c4438984bd05f6243440e86350caa266c33c405d8e3e00cc01b80391536230455a85d10c6a1f1402e894d145e25d45088631043e0eb4b2887bb101a08c4ac083cc80030004470405d8d961744b219559140212f454b40018a3a240448286470db22454365894706da144c8af88ab10a6162c2d18967000226ac36586470db222ac429858b0b46259c45b88a9104a10bc93184f724fe124c4d08359152100064828915128e0db432386d922be22ac429858b0b4622a440985132dfa22f43658033006a0eec000890d0eaa01744f888b90c720d649b6921120b6432c1eb89a723aa19848cd8a0b12b90176412842f05663662000c915120a0db432386d922be22ac429858b0b461474000805d00c2017c019865f103a18d43e285bf114a215482d87731f5602ec84942b3856611aa1ddc3150775251e47788bd8966281c45c894709da22f2503c4b30dd236f436587150e22168c48685d70c8e281c55092a709fe1532550c6231156217433183fd0aa12a7637495ce8a3b147448e4a9185fa0bec50384190aa114763148ef90a3a2a4254bc2fd0e312a4601b80390adf1afc2b74a8b89fe5baa224c23f136103f607e8449023120461588828815b03540fa895301590b0636f836d0c9214341d7843310220fd2008c01105812a260088d18950300449604a7f8022564253bc0112de129d600894f494db004490642f580220bd2534c011255d1a0e008868294bb0044675429980220a6252bc0112af5293e008964e94970044aea4a458022592251fc0112c2d1066008841894730044abe4a3380224882518c01114fd278e00889e29453004495e424b8022092a512c011243528860089448943b0044a1d4a1380225012505c0112505281e00892e2928700444a1477b80221dea076c01101d9220e00888829403004495b49ff802249ea4fdc011246d27ce008922c80630044018408b8022022a4f5c1411aa1230e4f583c9118527ae82483c3208d0eee0e889e6814f029c1dd49e7a4da49f465f49e583da4cbc106871893c321aca7149df80220e9495649dd827e04824ecc3d729492756374924e8ecb19243b24971809625c24e8c723263124c615a8930877f1c7c1df49cb81a634424e2c04b2001270e38f928093831b14a0449bd87d233d2225c04b08951d56200875480cb1bbc03248f1844223c24ddc72d24ed0d0e3088342936b157c7c4468b8c9e1a2a154c30f0551045e09d811693670e0caf2480984a620224d8c0cd28e926b63779702934f05640ad871893471b4c92843b18c6e0ec24cfc6d92cb5267637a958890931b1c424499b883a4f224cbc03925f926566cd8360931f0cf4a73498980220ea410b80ec93030804a40411781ee045a4bbc2c525c925c606d953a92df04ec07b8465001a517a4b4c75324020a4c9ff85f30605257e16e82d5021e561a4abc8ff124613cc47649558d2e1a74246494780a6013c21b894692931bdc46b49478dd2123249ec053009e10dca97493991f213a4491493595b22b341b68ad0926308ec0fa87b4925f4b24175448389065a8c5d684951725120e5bd8b77093a2e0a23ec14b1d6d0b1e0a9847d058e04bc09a848327ed24ae2e58dfc924f004490e491f9f16031406084290846028432b8a74921f49dcb1285031749241e00893dc920711946bd444b8712112a47bc3a12769201e019950086df0334abf40bd819a51ca006c779100e02f4006836e91c70844a22942091bb034c06d905c91b3020c04085e691ab1b54321836d0b5221462c5885107e9233e169934305ad225e35b86c3112d22fe2898b8890db034ca6b47eb87160e4c8e447e1806a00cc81347c1908e4b5c36b82e30d1e0adc2d18dfe8eab0eb432183f48b9307dc15882ef299e049a280c627043e09b411742a184420a4c0de86c70c5a227444d8895136e1efc3ec921323f608bcb5382a1054a0c241c78201028a53a2250cbb116520c445a0444b806e4d621f8c14102450aee008808b257a085c3894251802203c490d92bd0e2502fe32d951d2b42515cacf407d8c6a1744aa2407b85ae094416c40778022013c2804041855e518a01fc029076a) (ReplayFast.packedGroup 6 0x408c06e80d5208140a601a8037006640a2164c0292b6506ce0d982c9053541ee83d8bb70b522eca844cb01165a2c745638b2b0b4a23c2842cdf325352386206840511c24a6a841d083234e43f41589178a107420c87b82ad21d5420e15782b522e541fe56b8bb916222bd45958b430c4e08d25b5cb7116722dac5838acd0b6223c283dc5b12d2541e61149073805605ca838c0350072431a837c60b2d6d41a609e814921ed27fe37888ce822b04544ff4dcf8ac2373a832caa708164f1a82ccaa517d2131a3f5c0db031e1e843d1875f12e21faa827c03901b6413a82bc04720b13ffe06c8ffe95732ae43594f3d9e7a3ffa813c143204d386609e8e1903193cf606e8f3c9b5b071401783769913023c9238c890f3e09b46d65055a0ae198482a4aaf955e072c2b186b2a09f0e2ca174807a1ee46c48d5915b209e4464023813d071e07fc06983c9100d416e4d7817290230a7c4085059809601248744ea180a208240454dfda33636de22d930a90074d4488b45358a6a200a400c1ff03f245523f0d017153d0d3e80f87e11bfa0d3c84f90b3215e42c4856813f05620e2c0fb9490869f412408d878310020d3c89290dd226e07dc7504801a1b644d44089122869f20043b6838b29ee0d3c6db500181b64002824c145028604ec86c4be7809a2f9a1a7c3c5069e536a822c771016d40ee0ce842885db0ac417643938726478c1c491d487270e4c1c291dca047408c06980db2091408e81d80d722593e967d29071019640ea80fd023203e4112205c40b080a2d3a80fc0d701a2407a822d041019641ca811c0d301b60334811503d899a13e25efcd0d17bd40e686b910b20d6529c88448bd827a22f2813c149027a4282810c04d01be022a803d3291f55400606690969fff4dec95290829f4b034c06690208337066c0cf808a9f4314ec8cf49cf8c461adc4e74f9fa336430487993a723450dbe899919f0a760dba5f6cbed0e6d0dbe843913321820dbc88b4f898c0e18641f14c4d9df21afc9c041478286051a051c2270146098a3e7c7cf04ed2a9e32f8c4d154e314279ec0cf20e53a861588ea09dc314ec8f140b1845a02c2477c13d11dd3b7602290689d93033c06a901e824b03dc09249eb808e27aa763c39523ad051e0a3813b21bd3ade09e814b21493ab602595369d4305149f8811a9d131b2c9084e7f8f8a0a1402b4e758f12130422d87ec9ce3012c94d4a6588c22992736c15f29b938960ce808a921f025c0b645058a5214144878b749bff040c0a7845b026137f6024804520dd37ce6f98dfd040607d48ba4dfd9be645b40fc918e9be707dc102820122dd378e8bb81f5232136de81c81f7207936ae16d80b69b37055453a4d75840a57ca020c13b055e523c0204d518de61232424c29311e2598c4244009847a00224b7c3f312dd172609f85c89a9705143b047fb87e61fea68ccd19078e0f0c82c4d19a39a0f2482e43efa10e0fb48cd43ebadda0fbc1f590929a2340941f6905a9a1b419c1f690ca9a1707f4100915897bf430c83390ab214e42fc09f8bde99ff13fcb2b487190e2507a67ec64928252a0607496d6934b269420e841f1106249c1448336930715342a4815d82ba03bc483468584421a1240cc6312db5184e30e86130a2e260a40bc04d15011fee065896e881f0f0c1c580d7081e206440b87fb259a48e4a594cfb835a071267ac13b27ad33ae0a593e699af03c433b8cbd874e109263ec0f727650dce1b984b5144931e60af84c098b71c7c99a4c47965e0b8c5e24be9810a2fa20d7c55d0b0a57d401581af27112ade1b6887b1046498a4d7c027156d26ae4d589ae987f2c3c5a08ad525962e9a612d143079241021bdcfa113760dea5f9d10f055e46e25f6c6dd0db21b6c67e49af935e2fca5f3c0e301152f7e158920e97ab15e4a0c4bd381c2038c19b4abf86262bb255ec04f00a20b4a55cc1b504522ade012829a956b0144106808a930305244c04aaf835e072a036c29300d91416294850495531914321863f18b9200e40191e0954f31e42008c5a8fb724cc3ed91fa954b020c044828c9543445c88e8661223d2a6e84b8c8120b914d629a853323bd26be5ea831517cd26ae4d589ae952f00e401b803320892a465488d4b1a160c3c63e4a919522311c18a8cd695230c4c1888c3e945f0c4457f4a21a8ae073413f8260942b16949654a118c5a4b12503c50b268d165e14992cb2822168c3f887ef0e3226dc3ec82df0b2d252e4a58b751762141c5cb494b9296142c2848b6493e300bc11449bb805a00bc14d4505937614145b3443f887e4ff24edc089010a13024e9c8a90b95095e12b8f8b0c3d26be5f6830f17bd26ae189831117a5269e3619686834b06940d189a714ee12ec2a38682934f06940d18a2114ee1074a2549a5883e107449387190cee0cda4d0c22306260c1a41bd415106d266e3259634931b0b8c36b87008417079c105820d0e252616043932c92eb579c553495d8526109a4a6c13d0319251e37b86f5114924c6116946886830e8c1a0835e924b034c6d548f581f24fca477c93129510bae0a0838708c20baa473c2af032a31244ee48d381ae535a466c0ff02d906ae02881ab1471231e2ae86cb0d651ed636d86d9171d002e01a814301b21d42004c1f50f6a1ddc05d8009001639d2460c15b29b9049e1578126917b)) (q (ReplayFast.packedGroup 6 0x2c2068543035e4e742a085290e4e197c00380190e721cec18e831b064a0c8c9988f3d204e41241e983a9218a4d3431c81e7247a4c2c1ee41e7a04e3cf41de85a1040e079c7d585fd03221e743cf87730efe40e433091b3219a4474a4e91668cc319841c586a91a1a03dca994661a236472ca5390908bfb444c8719145228e42dc07c8cf487a716cc86b8811217a07b401a8393210900664f4800b016a10340d7854107a609ac95890bd273a1c9c32f9049218a0a34435865d202e294434b8cfb20f62dac84e801923c50f4e20692b1217a27a49ce8007001615042a18529077a197c79e833718720e4c86b881107a600d40a1942f04de421c8cf945d23350f4e55090d71022050c05e90970f86421a1bdd2b110d642e20d7c9e9081a150c00584bb097a02d40d7804f292a4cc4493810d06360cdc750939286df2b4c5868b3f173628545ce41b5955e53e20d7c40d13d24e74003800b016a150c0599223097a12ec37285410a2e14a4393865f0bfa1cec18d832506463cf4813836f0e1244d455a81b506f643a45ef85a11f5600d40d790eb0bc602ec89681f10f46413c4b891ca835f18e41ab81ae86df3cf47ef90690e26204422a86cb07a60dbc8e9866123990f4e1e989f106bd17f691184bd09764e74294865f2aee4ac430190bd0bfa09ac750828d150207c410b820f05a642fcaa29089223e44622fec3370bfa539417b892713f63ef4868c8cb1216074446b45fd9e7a44cc8799117210e466c8cf85fd25a6529a7d5d56107a527a620685430311103632f92152e1210320f3c1b103cd103624786e5242a5ba4005840d124e0e84ad483230e7d1f0e330909c881b197c2479223242a276c8a8800b051a1b947d589e9030e0cdc18d873b21a2455428f84cb24161a7421d8713298e0ea42d1830d0dca197c883840d2286170c2d08c3f039e101457587c31599450e76e90271e7a48fc2f181ed07ba15e48968bdf0f4200d48a1875e93d3276cb74848f13d21c4c34e920b0a3d45561d9851ea2a3002c21f851ea29f04ec0a290fa887f482c1f3960b08760e84992436fa1ba0dba0dac229005e00ac0da843ea287342c6f1437b80a629d41bd8927264144de6a4806d1c512ffe5ff8e98a26b266408a4ec981b23b22896d027031a02ea892c13d029243ea7ffd11121e619848854f3d9ffe3cf2891d19f230a46cc8859123212d42fe8ab90bf22f645dc8768041853e0102891c0cf027e002288fc2b5056246a288cd0ff21da0ab487d45b38b664ac2883d149223a442c84b9001027a03fc04b88010319420e2009082a20b0bdc18d89fea1a31b94a4a93310056043417b831b21a104263898109284129ce1d0836309821b2c539510183660a6c0da8262a1fb0c7414642bb81d20aea87bc2112621201e8568d19100d43c682590610cc241724ffc86b13fd43464f082d4a0d32a8486b90af10232044860400b801641c424750478a864f52408d0d10cc2433205dd0e3216e44fc89488112241002e83886e50016197c4ed92150175002e32f800b0a821082403cb5f160a2cdcab48ae8801741c4005420bab7a00b408e400b801651640ad86e50e4e23044ed9215098229d41c083a90306061c200906921ae467c82390230416056c118811d0d961c3401581c920aa201c100929aa1bb430422a9198a147435c38794191d1f44fc74790b68017002c838c5171ef135763868336954f5ad48d24801a53a05b2105c65f0abe1574b868fde8017197c90a89db0dca002c05dd0170519002e28f8aa70cbe108490a89db2dd21b9480b80c50802062405b8029004e0094046809d298e56f40e2959309c241c434e800b0e1e0cdc18d820b22923ffc86e400b9dba1b9486b90970b32259c3898fff03d60c8c493838110023ef405d81f50ee652c400590a290034674878880129612a9e3728c7907520c9c19887130e7e1a7430884e0802f2a9c6ae96b5002d16fe55782130b7d43be07182baa1d70c8ca0c8712a1d3452486ed10b223a46142b791b2a1b71684b8d50d7a29e44ca67dc6390afe576467d83d2a16304fc85850cfaac241ba1dac3e700520ed4a8a5083a1062ca459984f3164516ce18d85b2a0df181430a83dc94a3185c5284de78b32379c985906e822b1abc3568114a11b040caad440b8d6e4bda200c40b211a10045b450b18562002276ec0471db91fae3f590b1285d41260449048a18f020c03f84c4a08f00e40199046a18b0ea42f39049810a13125d9d579059116ce98485992b820ddc01781e687c35c241f0440d880610345b445ab8b5616cc5d94db982c20bfa5f3c21717cd35766ae8db91aba10046c245b18b6216a46c54de7a612379a813d027209142f61cd837c9bcf1c9cae08599247a49024c8c2211bcd06b60d681ca8ee352dc3b881728143030401380a1132142e632e92d8955f2abca5a88c6a16700d40a1929aa1630e3c1c491c6817702ec11e823f22f142beb80924d276142b631186272b55393631194332a1539067208e4d1c7131c66308c7119060b0463a4d2f968a34fc69782c11a8542960a49296a0e7519c10793110d6541060139072a05700d401c80332055408e81190409dbb012c76e50a1870a0e2c8805049a092427c09f90aea11b102c5ab50698096011c8825055a0d204f40a490ef0cc243e2823d055208d408e06c9022a083) (q (ReplayFast.packedGroup 6 0xb0600581ed064a4cfa0f6c1e702fe002c98d849303ce161417090bd03da199c1fe83d724d6513416087fb04da16823fdc80d15d50b065688ad9159a0b0456946678016103e2a7848e83db002c0f382e10b0a07b432f840f074a1092207c1e7273a002c98d90bd05c2161432f854f27c61004207881086df11544cb42e183ce05fc005933f0926079c98d90bd0cce0ff41d280eb0cbe109421483d7097a0c6c9428611061a4a1ca2682e114260dbc3fd8b7309da2d8a3fdc7fb0b4209b41ef46678016079c3729007263642f499f9287061a0fac5758b73167217f6ae88b068b0b16cc0f3800b0cbe4a142c286030c2217f40d08e6d07b917f60f3800b250a06840bb861109be1c721f5c3eb2dde5bb22d0d0dd1f3d16161d2854727bd103e1c9909723aa442c8f0919f019e25ba133c0d101ba421a0f5c1eb224507b613380eb0a9d079e0f6815503ce103caa685fc83db002c207926b03ce123c43b886f263642f4b2981392cfa14a4824865f218a199c5f48585063607b46f984e31dba0024a1781910f4216848d28881a13a3224830487782be52ec2fe486fa4be153a406caf10ff72bdc1608aee8ccf00d4019902e881f002c207863ba80e4cc2207c63b0cbe103c23f800b24d6079c2a790588c77079c2d9c1a1091d103e00581e70cbe123c863840f2ca657f42a7440f801649ac0f390c7018a123c294865f2636431482496e7217a057ca5d808b0742103a2d0d3cd0b6e46bc1f08b308b0b52fc6dc833688ff0e94b48440f902243c423f8d1907d6103c6b08d5f0b52474a2bfc0d501ae467a23fc3932216417486691d523c21fec84b43e188fe460a0f3c00b03ce197c94283e108a64cfc191831b0c22180c94386e50b6616840c484bd176656d42c286cb0afe176420c82e185c2236a2f1c66310de48043a9830511024b6a170c8d71246232c17088d08b67002c94293d903cd1616ad293c31019138e7648fa487c3184430184e3242a39b41f044e38a8e4f620f3c00b267e0c94005933f03ce359c98d90bd250e4afc18d84e3176656f419192850c064c6c9438aa9267e0c3432f863b0976153c1fe8425010203240f685b30b461c242f18585037242b43f988a104da140443b866691432bf457484f715d91fce56f8acb09ee2b3a2d9d287267e0c3431d8529204e40ac2d9463b8cbe108440345cf828604f485345b39be63b74004942f0b66474c1c191dc8b670e3c1c491ca89c7138c1d481a118f1138e00592850c224cfc372832b0e261a740d084db0e3910360a181492185079e00592850c22079c34e84e31ef10ed668c91b3219a47548e6814527ad079e0c4800b267e06843728c790752079a00bc3a507cd002e00b800b020a566a1a7c3c7078640fa0f5d10b230a0ac48d94017801605fc00581eb002e431c94641eb876a005c005865f03d60d3c2a0848e869f431437686590abe1c9c1f3826926161032134c3e70c7215d4b0594d283d7005c32f81eb0a8229020f5c017076a0ef40f58269069e14a41f3930b0b32407c1c9907b23c6418484e882b23b909a682383a107cd07ae1da8017001652ac31c848f209214a428b85430a82379c9f493d907ce21e41d084c502c209a482085b303d621ac0f445b3864a16ca134c65f0e7e27fc34b91f7245609a45f485b3a1ae43c46f9803314a110361d49306876b41c41a7c017091d0b2682183c72291005e005817f002d029e1c98a14802f005c25d85410a2e1b940058727014e1c3416490cf076a56c2164d071002d029e00b85410a2e029c9ec8f78814f0d3c365869b002e150428b800b0e4e197c16495a507ce029c911863b014a41e430f434f8dca1c4c00b8543001652ac81384bd0976150428b85290e4e197c16494c7038e40a4206855d06c2558492a80632e3a312c450933b251a07c42b98eb9214611541a7457386c250bc82783831fd5103600b957700161b9438985170e4e044c20693fd0636416a0e3c2130ee25c74a698573038e4cea00bc0170cbe168690a970889af0334069902488ff0ac488443df95ae2b7c5618ac515922b1c310823487a705e419b4017801605fc00b87270cbe0ea4260847f00161b94384811318f20f4c20693fd06361cec91189db20b6136426b960b07be173c91f44d78cbe002c37280170e120ea463c84c108fe0f4c18d8727022610349fe9223061a26ecade8806881b135c80543d3a4461c3c5f4833680334ac43f989fe801344cc83b89f121c600248944017802e05fc0054017a4460064372800b2956197c4ed921525d6407c2d99105002e10342d090fd0e1a0f4a00bc9db244616cc00594ab220a48549758019203e005c2d0870d064a0f4a359c38322050f4e81385b3217a3b741e945a18dca0c8c38940178dca29cc4ed92230a3e16cc00594ab220a07b490a92eb0e4e1cfc301860d1d12005c3869082802f135c38986b311760cbc00b85a08e732dec5d784f716ad168668c96f71595005e8328016881b4f6439f41e786561c4a00cc1790017002c20685410032079c39c85a10e4e433c3308727219e12ec084818713d1294676e8393224a2856800942e93e344fc87182b1225127a61f387c386be00b4acd46618e1208c2084c6cb0211079e20680190a82002c0f385a08bfb53bc1f345a182b613141d0818707cd079e2a09577035f061c9ec401993d2) (ReplayFast.packedGroup 6 0x4eca15fd51f149d09a659f85031671041e5998bcf169659ec56f40098cbe041c0048fdf13320d841a4906f117d002608380090aba157c32f907b1f8d041e08382bf07524eac134817f0cc20b2c134818702fe11dc2368a8714250b2e13482bf07522ae2134c65f020e0afc165970b07524c9caa995cb010a056c0b081550bce062419b86f3176609a41868a510e3a10dc26d8491251a187430894ed04c6201a165c2bf020e16fc239847508da0ea432f95532b960214038815b02c2179c0c48337061a09a438e872909b20b2c89885750aee201c1a3958d04950b2eaa9808526221fca134cf8927b209a215fc2bf030a0afc2df90d702fe061c4088035028628ba15fc5bf020e0afc23b81550ff613241d082cb076a435a165c3e70a5e2eb41f482ca857f16fc08382bf147e435c0af83b582f2454c61242bf8b7e041c23982bf02be0cc40c181790992309421f83a107690afe2df82bf0272056c40890d708b60e4c5258ffe857f16fc86b90f1020e116c2648c250702132c7ff813d057e05f452588108b7f041c4af42cb9a3235a215fd0d7027a2a8404893a0820f0b2c083870f066e0afc23b8952857f0b2c083870f066e1c2400484b9096e06140ce87c3096e1ba425c82bf0e121c7439484370b7e1fca15fc70907ce3e244ab808b0bb20d046e795a4820f0b2c08385c908ee0afc19b895382f219868a98a12857f041c2e482bf0e52284a083c2cb09721ba40c1811d066e041c38686931425172600482cb0dd212dc40880350b920bdc198870d05f6435c0a18a130e5210dc3498dcf262253e4330817f07ce1fce20096f70fe5198651790d68b93002425c86e9096e0cdc389818502f2067434e86cb0b92137490584732c260ed22e4caa110221c7449c8c01077a0f9c045805b2b4a07c401781cb21e200d47ff914f2dee0e4c02380d712a6234a165c32706460c3400486e90df2116c5098729086e2974165866127fa2a1c0bf816f204606cc54e913f225217248714a9da04e06343ce8789153a100488587ed21992a762d193d907ce09a45ea8c3f0a762aba543c4cb24160624200939d220d2976004845b21ae28fc23b847320aa3ffc1c98a4b1022061c0be90f1006628ba525c0350fda2f7c7014a3f94265bac3fd852f0e7128be509843709ba482c239873907262f7a012d39d01820624012959a85af0a6416b4a15880a2dcc2748b6692bf197cb8548bf94fe1c72440c0cd031d00fe059803e8ecb1ac44af444b870a112a1efc14307bd1c8e391876490ef035c64840b181aa02c2428c7232c0d210e3148c4c90570c3c5174127827a049a3ddc6270f751f6e311941e8f9f144445f413b83e64e92092c13b0249178e0a18eb68b6312cc54e4251874a0942221c83b088516ae32488508897035c41543df81a657721ecc72914950dbe3948a3e84e71bcc52e4009896e197c004842127be2a1a0dad037045a4452004c3fd0dd212dc37c865f08b610844dd93df27a229045098729086e34ac5b5920b08e611dc0b2817d02de002436587090e1a073419b902709c6210c0da832107a20a9c2258e8e836b40a48138edd09c608dc98981b5227e42dc89591212df60a7c3e741b5831a28543d082730ebe16ac440400988ee11cc1de86e9096e44c4147931100120b7c387832305ee23340da95d907b2138c1e883df0b625bec55381bd0fb6173c13990bb06de4592004cedd0dd21be422d83370e26168c0d990272052138c42180090bc60a9c70c887721f5178e1868321046e440450a863d0cb6189c13985e3168a4a6c5a68b3906d24dba4eac1892262044c82d45058a0a589215fc70d0972275415f92669427284c5d78b9909da2dea509d69d16f213a45c243b590222a8407c8401076927a6509802128a5210e8ac89e910864642612c4c9074a0e841f3871c97bf14ec7d08ee123aa03641018e7090df21bc6338c6f09d231925b5d6eb08412ae632f93de955f433480291b32012459c07d9700836b373c0da4a87aac23ad2540c6cb0bb21c4a539c213036d24e649c8a3d150e13b45384a51a63a537c2484a41874a40ea020d0cd22ce46cc8df8041221526f65d689bd2dfd28560c687d10f3a08043b990531902422a4f8d19521e60abc8c849e9a1e64aec86049bb81ca5c224b7c2af1c31112e43b818d1c321e8c87a90f908964392466c25f26264b648f891fd08a600bca7c4009a26641dc06780089177025c466486f90de13942798c7490df31cc2768c7a85930b24437487784024292437d077273e410a406c53b18851fee8f093d323451f0e1698ab512cd199e84d939f20bd18ee81694fb20c516c65dc8bbb1686180457a41e78b62079a2d9d04d078e0f248d542618c06182c130434f869e30922d0c0db019a42522c2cab91b55103e01a8f7a87c749bc33443d98c42189c56b43d196362b1458c8b0310322b8a1e6c0e525d5079e6ca8d8e8213356c2768d62801704240f3815b091e002cb2981090b650b061eb83cc8213079c0c381e702fa079c00592850c1a184430186e50e4e0b041f18453074a198408487c285c300b41af42c180164a14308824d89be3de20f6c13d1911079e0f3800b0c75079e16081e703da1614005865f05c216842a783d107b2093420745a18582123a126d265049a4f82207cbe92ca50b8600581ed0582161432f847f081d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6be2798009178d044e08984210396073412c86e9096e108c1a98081035e0c1c1a08caf180635a46d08d331ba2088432683be86830d041ab84f717ed0d5e27b8c9f1b0a0a4c0de8f012426557447d8cdf10c231421a0c4f71a450c1e279824184820c1c27a8bf4860f18c430084f5060d0a8644e82a10d0d0c1e6b58c4f0d7e2184b438cdc848313d469041cd82261f1c0e581130842096437484b7010203bc07581af039a0904ab28c1e84831c8438e82411b76332c6c38dd71a9238a432683ad0c660d3411085550ec647ea120c7210dd209046f08d731972369c69c85552ae206f4149864d075a142c110885f268e1f541868d5c8483584c54b821b048213c46514241ac2609046c88dbf0a160bd41868311066e0bdc68742f58c9a18cc1109411268e49a43449244848306f453d86f9141a358c451850b04820c34188833705ee3392120c62d0dd201b42e587091b2e59dc47484732431086e2788d248397044c0e3cb87038e13dc2798d88838f38dc6fa84f11b3d06be03e86cb103a4c4498f411389721ba425b86f90012044c31b8259083638ac0e384372dd60ecc905891f09fe11dc239816502fe05f40bc816f1dba0f94271834905921f1417a835f004600bc493808b03961c4c1e9902703e2086c81481cf035e1ad4186824123fe2d142e588ab114e214c3a988590b1e0e2477c937284831c844c38241060e2f746138be313421a2c36c9668860f088418387f124d226dc45785cb199e47ec71c424197e2325c5a28d4f0b9624b48fd41af835e090217ac07d118e555ca5a42c98ba254c453b424199aa30bc6ac8ac105260884493808b06122a043f88e45136e47ea0e3c6371c56264c09c8241038e30c43e2863d05920bd46a08c7314e237246088e0f198a23ec493808b0d82155c36c82930fe21fbc54089b710fa383422391fa85eb0bd41a084ed18050d06318822109da374c6d08c670db21444428831311561cda17ac4ed1a650b2627482c91802206443742c989e634c2120ce2b0e36071c3e282411b76332c7098dd7183e38bc6a48c7b075e0a4c364843104421b6418985ef133d090612082c905be0bdc49389c7155a0aa44b942c98df21c4c3658d2905ea385c6638e1b14fa29e41648c1685eb139452a8a591bc237a465c8c090593228c2e542419a86139469c41c7927229da0d7cb8709e62ec209cc13902e237642768e1482e313cc5c341399c4637d42728e368227290408986e9096e002409c84372dd6482c9e889bb27be13fc239816504822f1c0b8830d066e1c3417b88cd062a2cba0b8cbab23fe13cc69b413980122f1c1648e1109da3752089c4b90dd212dc384811304262f54a0c9311038a18e42e18693004200ac4f4808b2b361864308949f2abe03bc0e38188822729043878709096e002419b830d022604e42e18357177a06bc394843716d6482c0b8842909fe05940378a6d165e09042e588a724024ccc6a98d3709e6351a120ce351caa13cc6f841af87ae06bc7088dd509da38ca0d7cc01035e5bea0d9c4e51c3906be297852322d104e61a485a3035e090409c834110862dac905940b1a99044e3848665061a1c242d186e9096e002409c843716d611cc394920b0d264f7c21481130366114c86d4139848204e4164c4f304ab13a46e642419aa638f466892cb185506be6698e3f1aaa4b2c61641399a8e332460e92cb1c4d041e7ac824e81d353ec9d18c808083013487740258b362732004c009064a0ccc197804117a64a840124041808200241928333065e1fcc22d810708ee11ec0744107880246cc8a491bf221640044b740e9880246cc8a491bf23c2401484b9009029240040c685050f3a1e7c21b951f0ee64b34ad68a9b20ba53ec12094cc80830024192804102720cbc5e983330fe6041c1d080e9004904e637787e0820f010432f8009101251ec02683bd06661fcc22d92a1153e4e7412a8a0b05ea04e40ad84b902aa10fc4de8a15020d048e09191490a5e4782091c52d0a764532083d149076a23740c640418fe601041d080890106002432f828d24c203a4083846d2416148a083d6eb142503a60bf83e680830024192810708ea0b2439f86110c06405c393847308ee11b41de8333065e1fcc22d83dd08e215ec0d7865f17d23b7481384d901d20a3475081f1042e02ec020839301b6048c47086a889b3407c33084d88af71844301962688e341cc2bd925a82474c0c202840902465952164c10708e611dc23683bd00120ccc19787f308b6148c905817f02fa407c81385c9031a452498082c8820f0024192847b0fe6041cb75847088f71bbc3a0447180120ccc192832f08b614148a691c3221e46e42d0896e820f00243f9847108f611e499183250e8205540278a0b065e132433380e905763a8434f86cb05aa0f441f58c0120fe041cab78aea8ccf0ef41f585050ccd1fce32f959500111f0e320863f17850c56415831515cd173e4bd823b047e4202091c5cf0ee61e2481c81230fda03fc85546f3989231f2330c5c90319176610993108b931e743cf8789259a1724a7d857520d5172681787ed206503ce4028370818f031c07944d9a16e410c88984d921c516fe19083368aef508c5e545758f3a1e7c3c492cd2752048a26cc7ed1b96535a1dac79d0f3e1e2496683b510da43543f690a8876b40d481882cb81fe) (ReplayFast.packedGroup 6 0x50bc4188f3917be296a5d9cbb3183207ec7aa4bd397a63f0479c4bef809601147534be39d8a51ba5efc361069238c25eec6f906c23f5c75f8c411e211e9649f925500c60d8401c8bdd0f4a1d741c1818f1e652f763f482f11f9d2f4e0a6814b1e552ece60c8f9696d73bd43e78eae95af07ec0fa8f4c955f2eb41f49402950b2dc45578b2095072eb454185a715092ac6558972315ad1cc603a80730e6124fe49f8f2b027e3b5249fc13d02923b9a02bc057127d2a0632a8a808ce746fc29e91c08cdb19b43394a5da2320abc52e4ab988ea2f3a557cb390d222dd2553cb2f2d2e2d1a550c14915410e761ce8de2954304fc0a690de953b2a7436b86dd17992a7659886d116690bce8bd911f21fd0b7618d82f30de20b7254dc15102192a5e025804721a52a1e6238b1495031a049f2867e94fb0e0c1c68fee94f718dcb05494fac3a253a4f0c00900150b764f082dc85532be45de82a9168d29e65648ae1158e1a4456e4a71a4760de2086c131026a00ac086942894bb0ad48bb49f3890e27cc38c4a5997fe3c9a2e7c5cf232a45c412190868bc7182c6d941cb8402072a0a3c5e3028d14d6870912f2276449c46e9074828f051c29a8141213d095612a859311b11f1611681c08973052c3e244b7897212dc0454a5582c21302528d6cf19e5293e364842f2b89292e36f8d6490e349c42f88870931b12744c64a41ab5e3cfa51fd1852a92460a140c31305025a1251ec6bd1319147631a851c945f1b7c3718d16942b190c2d495ea837306e4af64a0d8cae16ba503ce210326341a119c62704da087c1194667844a199a4ffce411c9127a696e897d1ca1275635b86fc939f054c9fc49cd8b460ff472643fb84860fea4dec36d25f526ee39282930d924e1a4dac08b140224aa4d7c36d24fd26866318c5f0d2230f24cfc6cb0e2125ee217895290d310bc14886c910d125ce6778dc092df10bc30c47c185221f02426c84d0cc5258e35387148b570db42d549618cae0a14a65495f9df256dc395495d8b52273a4acc6470b1a10bc9e249538d86316a496d2f3115124a6371829510f9071e18981c710c5247e30e81b691c33f147578fa71dee26d446ec0cf2161233e30486110cf1233635387128fab1a74352871285af2af416b45358bc6051c85a439d83ee08048b84255873a526c55a41b384aa13cc0d94087810e1f5212ac2551bdd14b62968afa8a63233429a8530919b14d48a545d38baa174c04548b9873e4c72439c39f067d19be7c586750cde21ca437c3a31569214627984f513e916263438588905753cc01494e685b70074010822905b514c68a685312291204645d944326f9201e15789dc8ff703dc4b047f3a5a64df23f0c6c305261a823eac07f08511f160a087c48f8f08149e647c5829a43623b1c3131d5115ee2bd8bc88e371bac46746ff83ca0b4a10dc21b179115ee2bd8bc48d172ddcb628b928d131b0435f86c319610676318819c8d0f13cc27a8b508ccf078413146658da2500437f46618d721bfa23ac475179518ce80a85391e8d1866392895c8b930894b3945a18d3a1a94388459b88361054045458fadea452c29b91488b132d7c2788b848b0b16148a6853923c90b262ed82c88b0b14ac297914a8af72d1c3488b2e8a772f345a68b3503262e1a296caed15ca064c57344d98c12184433f447596961a44599447186c20d247b68f912e422ac4a42446d84fa0364914420986364ac44ff82d304120cda229c36107920f0c740443f81ca247a210d109222216248764401a3b6479c2c4918887a718c411086a0877f41ac11e90ec876b056c6a243b387520e9434040178742005a1abc361071e0e0c7fb43418d7a1aec65c429b947a2a0c1a689fc839b010440b867e80db284c036895714fd031e1978c4a80db12dc25c806d018e0734135832f064a0a2c5008285157a3a8446d89b912c63a741228a84839b031c0e64281a4d2546a13dd6850606088456140c7818e01b419296231425031e063806d097212dc13d8a01050a236c49188c51032232a13dc0c700da12e425b8929140106be14082870115031e03684b9096e00240d780c684372d1c1898af8818f37c46f78d37149a282c6368819180d01b603680c7043509066908c9317de34d45a289591889086eb1e871c818f01b439384b90dd212dc0638655241258fc31b8c3108da19fc2ee93fd083629dca5b80210535031e0048b81018e00242798baa818f01b400480c7178e195461840c7a4461c9c25c86e9096e1c241188bc70caa482451b963f018e586c2369131064e106c4d7858513a9072e11f827a838f480c45c419d8c522b5a089c4f718ad01b625c86e9096e044c0e586812a8e168c384870f018e067419b830d038e01b410d8341195e300c69992cb1ba1086e6c38ccb183e18cc89b406d8d021c3c19b830d096e12e438480c70b8e168caa3806d0482551c34085a30b8e1c2425b84b9018e1c3c19b830d09e601b637489870436378465c8c091a7255c4036421b8dd2086c1ab84f117f10d5e11083570c66281c65492cb1b7d0d5e6c88ca3060f18b4036419d92ae0662063d5470d0218dc33f928f0c220f74164835f033a02d401480c6839700240e58bab00122f1c0d784f51add072e0e581cd80122eaa0e5c009035e32d46038def1a6e1b0c149863104421a840b292ff04a9)) (q (ReplayFast.packedGroup 6 0x442af855d00b218cc557405980ee007c1b080390aba18142af8f43202227b414d838d089a052c6e88a3b14fe37246eb871d09de300403d8059132e116c43c8ff680f715742b181f103763da203bc01f00220d841a4855d0abe15842ef8041077a41bc20a8ff11ea227241bc863317a606fc5d683e91ba636847fd833b132e0db44f682cd1e71010645f801f80221a8c356807700f6007c2a080dc803f00443988053009e14a41b0855d1db6010420b80ad13ee3ed400f84f7069a2a6200fc01f003a00442ae8a3314a6169c521404180221cc40298051009e0d84351860d05763604054804125a211349bc897481530d5c03183610072404477e80a91fed01ee00880770e621834302867900f50376b7196e6815b014c02780110e623b6c4fb8fb500a2157c5048a0308a6125c9bc407b80ee0d841a4906f009e018c008873100a601440218529007201ec0f383c31b023cd4778813d0fd501ee026805306c20d2483780110e62400c75983c325ea27ba03bc0fb00ee02b406e86050c1a19ec0e683a514021a8c357855f0ac6056c0aa946700f630ec12840dd8c2a18142af8561070629c41c185410d4600441b083490d5a037422a8ecf02b65534248939715110e0e1d2836107060f2421c8e8c870700440f38fc681f73d1c03b80ad2daa150429489ed00222724a759707042607c40428c850c2a1ab426d860d0d461cf44c983610072154caa6849122fe2954a17819707063d7c7dd80fb1d85079e008855f0aba079c6c687bd1b2501de03b860d0c0a19e41b0834920de004453f83e51f8d01de056801117ca01da229c0110aba157c6b643e5802215742af89ff0082265427b84ed1af902b653f8551015a105c7bc40ad86c202b406ec01101b90d3e76d80110e62014c028804f0abe405477f8ebb14ca3fea15dcedb00221cc4029804f0aba157c5338a8f15461ef47da425186c200e47a3901d1f2211c44f68a55071e1eac61b41cd81e20e9451441bf87ca3dcc1008f7681bb01047e34077802218342ae86050abe19fc2ef4041802215742af8d71002215742af8ddc8023010403b801100da03742a396e881bb0104036807700a6013403a801106c20d24306906f02f206147f98c790a864a14234845316d627ba063c1851d6902b62269014815311344f54077802201040af806d00ee151c6ab407786c20d248378a0480834e6c198801186c20d2405680dd00221a8c34d92c300ee01b402080ad02b60ea4260404180ee02b40ad80110d461a6c0208c8d04a10106351869b00224b0c2af856100ee01b4a9a82bb015a056c351869b002212ec02081cd0a520d3c0be86170c2a02a45448063037e519c387893f191630ec06342bb86c20e0c1c58fea818f0d8401c8bf5285d02b600880770d461a6c05690cf1fe24b0a056c07700da02b4351869b018e0aec6f58712857701dc00881cd031212f4351869b09760104294855f0ac201b4a9a81bf28ce0d8401c870f1fe2153c1a7901f295629546458c3b17ea15ca063c0c70021073625d84bd0d461a6c15d801d2b5903760c38eb48023073403b806d0022398406e41cd80ee03741d2801100da5ba42608155039a0d841a48eb502fe4e5c08a41cd80ee01b400880ac81bb004403b8361069241bc03680adadd222fa008c6a30d3600440568713030e38b44bc40ad80ee00440be85290abe1584036953506c200e43878fcb1766061c4c5917f127e49547cd8e3b01ba3c9c7998f051cd230a479183830159037692a8361007250bc1c18eed1f763c542b78f80802301dc25d84bd0a52157c2b0806d2a6a0d841a486a30aba1a6c06e81cd0e2638b41ab8ecb00223e3c767845514c60d8401c89ed028650ba0e6c60d00ee03742a0928508d2181430a86ad09b612ec25e806d0d46185c34d870f0b2a16bc2ee81cd1106013ca388f4913ee2384289850f143516567e58bb30a52157c2b0953506c20d2430686150c2e1574302856313325c74b8794eb084a56d49cb8031273a03d413187a51d72165452c845518691e964f68a5506c200e4a17819707061e7c761877f08aa54fa06ec60506c20d24306867f20de03747ef87a5140b29fc7bc47a586c215745268a05069a2a3a06ec54f01ba0d8430686050cfe01dc294855f0ac201b4a9a86f900721c3c7e589992e1e2ecc53f94eb0a4e55dc18d9331204e1e942b9859480db12cc0364a558286052475e497986c20d242ae8ab0889701b452a407780ee4e6a0dfcbef037e53aa1f2c1f703ea3e5a03bc07702b256fc1b083490c2a18144bc83e51fe6112a4bcc18700ed0a6e29c901080ef25e403b86330c0a0d841a486150aba05fc1f2829b117d108e03a806f084525e6319897894c72a4c7218dda931727b479380d51cd125e603b860d12f20bdc1918e4b2aee2a445ee444b80ee1c7206ec9ed1e6a03747934077a73629f403b81592b7d01de5f185510a520d841a486a30aba157c34d871113163fc410c92e1083e5b5403b8ecb0896018c7e5897917be2b5c5fb8a6f17e127de1b0855d13ee28d41a68a6294fb1a8c34d87150aa21a8c2ae855f0d361c444c592e1082e3fcc7bc444b94fa0d821a7c36106923cd4734834f1e66112c74c4bf79e3e07cc7914bf59eda07cc7c84bf18df20d8401c8197285e1e844178a5b1ec607cc7c34bdf97c61be41b080392532) (ReplayFast.packedGroup 6 0xf2c84390c1019a526234dc5452266052c29480d305d61a6c0c791170f3e550c96690871f5e53ea1e5c52902f64e7488b9087019a35ec8bf90f2867f0e7c29c83cb20960f5c0bd91172616466c1c3846127de2d4c27b84eb263a0cfc2708dfa87970bac1e0c17d222d0bae0a5853901a6063c3cf869323321dfc3ce878926ee43048bf90f301fe35eca508dfc81af412c0a5853901a6063c3cf869323321e84417879d0ee613fc7d88fad02fa445c4b1876928aa467c1de83cb07820e7ca929087017a5334328821f23ea203c1fa838705d6035c6ff90f28d270e3422694b8823b46848d1811d21e6117c39885b182fa430208ec10b0b6243040a7811c8b63062c2a691a10b0714e42288b7a8adf4e74825447388b611944c7919a885739d43ce43a387220e141c591a123364664239930a86c7034c066904b042f4e74843420b871a0e1c8cc919b03870cf49bf40c1819203020dac149027a050c8c890f32182040ca1041a98a5e2202042c3bd042e02148cc83c9271e412a042c3bd011202140d4856506c5021610b82192322084c8ac8085010201cc04487af0f621e0c1b185d3036a070c860949d251a445a0e1c085041506d610b8219232205241099159006e08348b8804903e202040c591a10b0610ac8cf839101b61d720d4c217043246441099159041a45c40d481f1010a02040c581c103860a7c9c790c1209606d4116886f074601345f3930f226645c48c8817d0292445c8bf811d21e600b407a82b106b64fb41de876710d906d643780ab2242455c06985b122b205f40da869320fa0134987915d0ade45fc87346938b6245644379157047a26c40748773078e1e748b38c1322ba323448345b1842e323494f43b18c8a16a442695de866b19dc2a8421589661ba41d889f90d3a393c38c82150d261a0210ac4b307621c6410a86e913f21a7472782fd14620cd21d8c3b106bd0f762778de88763176c2e385b11f0649221afc0b51ef10b2646f88ed09d623e205ad69907620d7c20b8637097a0f74b5d80b505910f761d8835f0bba0f7405a877a87bb0f741d8835f0bba176c25e90210966105c29388e500a60faa1eec6e50caa28dc19285ae87630d7c2e883b086bf25d40d28417119e18dc1ee8075004625e4aa2835e92f3008403981c492eb105c467863707ba15444ba807300460084ad281c500f925d6b2184170aa212f425d8a00866b1c6419a855092c70f1c3b444a988a212a249fc23f1b0524beb1e8a1291eb2dc40c98b6291df2ee42798b7c91cf2efc0c98b7e91c34204158906a917f12cc00547598eb215ca2d6c49313a90da61b485ad26dd115607b84550231160e65e8550845f18c4287956d045d154e46386cb0b0643dcaf740198d4e1aac34f831b05ee259c00c855308b10fee36f83fa91331ba42b048878e4a221a43cc6252b8d21ce3248557075e1c9431882211322133ca0e47eb8b822864a2b94fe8f9f18fc4ae47bd8d6e1b44b1747a5a54e2ef23bcca31140219fa1fdc36d0aae1c9421983af10f652b4a0e880f07f617ba3b2c77928e91cf63618be11ff9143e318872a81a31b6c6fc850f086634f2006c0d107da003239cca13241601ea398c14101ee1fb422893ac8d5f12c425a8a008d5b0f945bc4063811e018a351c69f05a90976a90825d2a421f3c2878b648d37034c67542bf857e349a349c32303cd1a165978bc50cdf2e040c98b468cdb064c580466b8d962a9492c4667861e2bb2319c6d7269d187e17b87188c2f2cdc58f819316b916ae5a58bcb2d862e12245c9af197d111636f85aa86f310dc20e86f72862122c1bc812b088909763e78b6684af497c12e82568c2b155c11188988c1b14445b94011802219aa302c0110cd9177e00889ce85b7004416d45c9802219ba2cac0110b9115ce00894c88acf00449fc40a38022028a12bc01104ad08c60088230858f0044163443f802210fa2b1c01114d9158600886928abf004493340a5802202922aec0111c11096e008825a849f00441274553802252ba238c01124a511a6008861e88a7172c6e1444583ba28c220ac6d314290f96b608ba0878b0ebc46a4383967a1a4459243619082540a1abcbcd170e125c5cb410795ee0c4c5a240e3953e00440718106869f5aa459d43419726457c5b8433b8db625ea176cb4906222cc2166c69f12c50afe27b8d3a85772d845c384f7179d018e1c580628537142492e42818c9e0a02128c6b1057d079e0d289a4837f04f44734041827e01020ddc0d911dd06b63528764822b1b6c51740fb8cb6199a079c6b7068103761e78872814f001c05340d7829624ba063c71f088902b60d68a2081531b7c60d407b8b121ce203bc6310d0901060fb82ec803f07f447a40118022007c03a8071008213241a7801f94fe010400f83610692031c38e4063878a035ca6d92cf082101060d0801f80220d841a4855d0abe158c020807300a2014c398801f1c863d0c54681c914bd007e020801100e201cc03a801f0aba157c2b18063150614e40e284c900221cc4029805106c215742af8f6326f2159c546406380220104398805306ae013c031807100a2010c03a801f06c200e477e813d1b0250bc264829a80b303cc3a84041803e00441b0834900b2010483783a528ca01041b08349272e016483783a51d6a007c00884c902aa05fc08a4059803e))) (q (q (ReplayFast.packedGroup 6 0x16c3c287e90306430404291a1012a04d4153801f803e35dc8ac821323490256042911708b646840a8804f00ce467c077808b00b61e0c3d782df0306430407c8095041611442558fa904262ad48ac9171003e0a7ca4282a70aca0b840974095a34200148d180950a563dba04ac6e90e2a3f74243408582a2013c033919f01de022c002802b13b5016e0c190c101f2019c8cf8151000a046486e9377073e016c8d04067830643040a8800502f2445c07c8331232205140c2904b078e234c3b5878102324ddc86e91a10742016e63c802b80da1322006d4e1210d001600281a12266016c87981430179001602d90f3000a468400691172956468c0d091330a52153caa1908711021e743b9810b2772466c1f994cd0129003602d90f30a520684899800d00ce421c0b2802a80cf03343f98880801b00148d0800d0a82468c2668165034244cc02d90f30a5200ac843809711020fcc3ce919b0f2a4ee407a816c80574e748bf8188801b068489980052342016c8798529233e153c4b18477209600340aa8131273a00b4a6383ee801b0684899919f101a1e743b9852912c6412c06d937d042d00160d080052182124c02d90f30a5244cc2a6855106c6082c015845b001a33aa015c05b21e60014a2c90c0801f0e9c55a40058926016c879852908a200140a9800f226615342a88363041651e4a4c80f902d5003e00284510926016c879804f0a5200ac8d18549130646941ca806708b62ff42549117106620b408582c30f721dfc9728977232a0a9c8b881f90232003c0e993fb046e0f348434067a34a0e5402d90f30a523fa488b8bfd08ba466c1cc93bf286900ae02d90f3000a054c22880350a523ecc2a282c7233e0e44033911726ee03e45fe877f02e6116c8259435026a00ac162917100920b943b08c3703e646949dd915880cf15148cf845101ce0212002c06726ee445c0bc800481cf544c133408580b643cc7f4845b02a2042c29485452a0a467ca8983ef201a0f1c042400580ce464422880350926016c8798529226615342a8953f06c6082c08d8005031e50bc3d082e7095d019e294877f0f3e019c8998363031d019e8c881a9209611442948787106a54e48d287830f5e016c879815101ce019c0ed83a713c62ad40f8821322e24564024829f290a51dc2b2919907ae55420edc06700b643cc0a891910352412c22885290f0e20d4a9c91a50f0600d47d9919f072212a422d9435026a4e740039299073a342c167949705a211c2033d1910352412c02d90f308a214a43c388350ff21df43ca80670952116c7f4911701f2076c8cf82e5a73a099a0edc5290a8a468c266903d077a4e3c4879086835311442948787106a54e43bf879f0ff21e0c3d781730352019c06980cb095244cc843845b0a8a20ac8d1845d233506a68d283a700b643cc294818f226605442a280ef13c605e455a91a30426445c8b884cd22b240f427d829f290a0f2442141738f0e20d43c1876d0926016c8798529233e15441c883c702a212a4469816b88b6200a082c2051d5902f68bf90c080b7068402d409f82ea4302049d35729f902160bb904a80b744cc02d80930a8202148d09199020a4c2c19f919b21821184398409381261542042c03900b644cc09e80470a5215048d0844d071a021484380cd2986063c675942f21821e7c3d0846103e21a4c417919b2096296c029839901d605ec921911723220b94a44408580b615048d091332a86445c175856e80b744cc29491a30a9a153c0b9805b233216c409e8fe708a9016e239852900b6064437990c080b702f4843809f027a056c0bd8817209607c401980d313961e8c02d919b08ca3ab42ba80852349016e8b1952d00b617140ed40bd827a03340d4879d0f3e1dcc96680bd2096023ca7d94cd29660ef41f9919929be466a05ec13d03521e743c480cd02f64304ab187ed21ba1194a93919a812744cc09e919f0a9e20343cf92cd017a445c049908729fa02560bf904a812704f440687a310361e7c41c92cd01b614a47d88fad07464e7482583c710ee15d405786a90822116c04a80930016190c313885f0a4e225426584f926e213f205ed133027a467c2a784ff0a5205944b1839720961344267821701b635eca4486e308b603fc09e880d0f3e1ff43ce87950ee6124c7d88fad294e025c05e937d2336119c0b5865104460e6c9858377104e208c14a91990672219443d83c3071615a41a84397a26604f40b9919f101a1e743ca8529222e258c82588bb042d05ce88b80ff226615048d184cd02e6412c4e58091100105ce88b8541234613348998173072e5134b0f8b9f001609721cbd133222e15048d1817301d604f405b8029011a531c925919a82e714a422d8e030595003622d91a1089a46648bf90f3001a468c2a68549091205d4a9391172096133404896de801b45fc87991a108b604148cf8551072205cc0ba919b222e03fc1f8878b0f1e4b34006908729c24e74046904b0afe53620b9c545233e0e4424090f308b614a41cb90c102ea05cc88b9199089a4fba1cbc4510ff505ce1cb8545233e0e4424090f30282011c029845b02ea445c07f83f10f1206040cd904b03e24faa082c51508b614a47d9854522660f2c0338395070e082c8d2919b21e60cf43988d7b0b2215c48609117014a04140b943cb8a8a44cc34d904b273a) (ReplayFast.packedGroup 6 0x665a088ff175e2dec7b786c10032488c5d880391652128436e8ad52aba007c9348a1300f62eac457859516d233fc51c403995aa2d0401c8293161d00e65878b4104422ebc5bd86c10c621a840b2850f11361f6444e87bf136e0a9c1f488fd00722e9c0de8933193647ecb5382a5040a0d2c2074039912a47bc44d8f6f0032488c5d88b7b175e23fc365951d2aae2ea45d592a71b3200e427f8b8b04a2226200cc0410032016c5d48af316822c3c5bd8baf0526218c3f7892f1b322e2a00ccaf300b62ea43258f6f00821b945bd8baf16820c341878b2905ee4cfc27f801916d2510416a811f039e13b45cc851b171610bc1b680a880b701047b7865900f22c3c5bd8baf16820a4cb3c404196822bcc5d78b7b17622c3c14984f716ae212c36d8b8b05022a2c509401f803e2ca201ccb991682188c47f8bb10c824ffc300889d112a2bcc42e91ef063259ac5c580311752589495340318dee4aa40f291ed0cb62fec113837504e60a640969352803f12847008bb0802f042c995400d801a422c1989077001a422c0289081009e41ac191832f211e06ec002400d80a2013c83588e1002e007c018800d20cd00c600f801700a2013c470908103ee41ac09f8031030205ec83b906d291e0b2a00fc02100e6007c0e2907c806300c40c190768063005c028804f11c241ac26b8e18802f013c8358053212601c403a845b08c2119484c909b190e005c027906b00a6424c230909908b60144470908103ee04fc038807500b61f9c26286f905dd005e027906b00a6424c230909908b65b9c00b8039009e0b7c02880230df21bac16c8c8d0d3e419c389829f006241f49e190908073005c01c804f20d6014c84984612132116c0289081002e016c3f380410df25b9a02dc0532126425c1c28051009e238445b906b08ca426c2309099210207dc09f800712e24a6483b85431372101c4d44039809e41ac029909308c2426422d90972dce014c8498385009e014416f82d320d642040fb813f000e1be402087e7116a016c94c4031a12e013c02882df05a641ac0299093210207dc09f8007007200c402087e729ee016e4b88267065a41da018c04f05be014416c801f0bb241f200fc29f191a419a00bc0532126013c8358461213201d4038845b08ca321c84d400da6c20492002c0172266007c87980312342050402d80952182027c2288005222e05dca89904b00ce421c049919e800b005c899801f21e600c48d0814100b60254860845102321df43ca809f08b602648d180050a3e132c0b688bb011a003204fc0952182005c89980312342007c39890f28133025486080312342005c899801f21e6117c3984095802e060c8994067802e44cc077801f21e6001422d846123360e64985923d28fd00c601880172266007c879832700ce27c40c183a1218243746ef4067a322019c00b913302be007c19389f11c4a021655e88d680cf005c899815f003e001404481f1064e016c04286f9099100c600b83312265005e0338fa10062445c04a817d2182019c8cf809f2096034c04c91a1036a00141e38b57298a005c22596f8812b019c8cf809f2096034c01981b5000a46444068fa1078e1e8447e8b571aea0f9c1a48baf10862e9c31c960b1425019e04c91a1074a019c29791a31f66001421f9087012a430404f904b011e00c488b94ab21e6034c0da8fb11f5a02f405780e90ed61e043c680fd277a045ca3187ed08ae13cc14886e30d2a49a43e58b4a817b0014059c3bd00f5019e03390c1012b00c41e04067813e412c06981b5031e1e7c9668031222e02648d083a5000a3ecc05990f32956468c03380948167027c82580d3246606d40c7879f0efe1e743c48031013246840028fb11f5a03dca61842b02424ecc08b845702c21b8c14891910d2a06fc93483051681027e018817f222d00c61b1809f02ca02648d081b503160014018904b031245fc87980ff016646641da806d118102ce04894b307921d9c3b4879509ca05b2018d39d210e025c0038363013e059404c91a1036a0014509807b0e72132c97f80b3087a10ecac996e9006243cc0d380ff2d2a204445d879b0f2e531c3cf919b031e0dac279891d0e99027e1b180992342027c0ad8099234200145bd8fa1074a00ac260409fa15e430204cc09f017a03348438099018102f606b809f017a445c0c390c10a7255fa06bc09f030e1144860409f817a027c0c5800501ae062205ec00502fa160c860409fa34614cc0da809f08b611748cd80bd031e1e7c3bf845f21e651648608493023a4ddc88b40bd81b603348cf882b210d027e24991a30a6600145c591a3000a04748a994d5222d019e066817f209614bc04794b307be46641f98066810b43cc09f82df232a27c4a68880680cf23dc8cd405b803e43cc07f80f7013e445a00fc1790306430400f814500b5007e00f805b8662464200fc1832182445c07c8067233e0b7c02d87850fd2007c1c083a5074e0e7c8d09235234a3ea46bb84ab054e116c9b2401fa22e016c3be880500ce467c0778151009e00147d9808b010a466400f89db08b611e423b919b234626cc1f98095887e421a00fc085233205440278067233e03bc045911700b61e143f482df0306430407c91a1246a0e3400f82a726ca116c2558fa9156a45c41568327232902160a8804f00ce467c077808b222e)) (q (ReplayFast.packedGroup 6 0xc6446d88d72aba2312027c7d519f1010e32083e2801b248c4ab801b001a105c08c400d9226007401c86db0042255c00d83fd00a6013402786410c464a44455885d0cd2198c101800d019e01bc4ad88b300861504b52910f23b6253409e8ead0f45010e01c8957034214a40298043009e4bc4038942f06ce3b1a038c13d02964432011d0ed0046460a037c04d001a00e401089570036014c028804f077e08f48c491830a82008e23091868043008c01040638a124e343d2405b8c42305201cc8f30047248c01c802311f100e6031804f0072006c02984892a8200740378075284e236c48d805b0849018e029804f00721224038807501d224e201cc01b00de01d403184290072248c0b284ff003a236c8ff801d061a0c4c03b403980c60074396803925fe148a031c51511f2248c011c4ed11d90086530801d92ae039c00e9223009e5b9403991050242014c02888e51216235c46588f303a23ac200ec0630caa58fc06b801b082e5b9400e82c917a2024c33d88db02ca168c48588d71282232a00ec0630caa035c00d84170e4e01bc00e8021004601d433a83250eae3e4c114846880c75b9400d83fd00de01cc0318325135a0a3493584ff0a2e239448588f91236244c1e288f280c7018c0d0854d280e124c491891b11ae234446286310131018eb7280710042013c03984ff0a32145c03182ff10d6232416e863d051e248c47988e5121623e448d88db11961adc033406380e6145c038807500de068400d84250ee21c9c19b873b063a0b6c64681888073108c00dc03912262394085812509fe0134006807100de014c03980750236036ca5e801b00c6090c15a88cb11ae03dc04291ed12360b7c48588d10d7a16a46f6401b80e601bc06d811b009a003401c80530036045c15888dd11ae001418c828c803701c4039806f00ea042ca5e812509fe0c3441f88ab10ba22c406d811b009a0034029804306560ca498180051e7a04f40fa823d0fa24a6c313840300360e4a085c8e50072042cb728053009a003408d8063063a0c6c868412591ca014c02683ea8243014c02785192a81042eb728053009a01cc03a810b024a1be42f3812112da25ac2d4800d23ba478c1f6895a824301ccb728075024a1be42f3804d1226048400682430235049608588cb11b60c3418780f712350486b7281210b52288a090c30d00a2013400a411d84da0012085c30d2dca014c03980752b921bbc37285e702162acc5568a2d14d6048455d410badca0c34ae486e5009a014412f826b023a042a090c5a91fa10476186804d00a2097cae486e504d621acb72891b0242192408e4121937e046c15a80da823b2574489410b944e288c3e78a2a807300e447240db809a0034029804f021500e601c80da8217524c88440db82360134006805300c6090c03bc0f51195018e8df83ed237900e601c8053009a13fc0854039807228b403b803915825b94039807501b601dc01c8ac10caa018c31b80fd864a19fa031c07700722b0432a851d141e01c4037807500e64114011835d0042072401c865f00c6473454c834d12760c94b7b4063809a003402983ed07fe344403191ca807301dc038806f00e601d4a5e80fd061a00e408d804d001a035c1928005047a232a01cc6550a3a287c31486bf2c7e035c4d4895b13ae0a5401c411b809a0034029805123060fb48c240fd80ee01c4037807300ea52f403980752dca036e1928a8080ef03f4026800d061a0144027807300ea01dc41f88ab114e214c08d811d024204b454c813107da442c8c282b1138e036c2f28125155904c60298051009e0f84b5789c701b62ab2096c7530d6e257a092c5a72d5e0fb48f1411d861a20fc45387531152211c326804d001a014c08b811d15763be454a411d8da2049435b811d0cc9049602980511532198496f85a30b3a2ab208dc923275e242c07e811b1235048607e891a82370c3441f88ab10a61adc1b481210236013400680b918460b7c186805300a2013c09285a300be4dbc06183ed221607ac70c832d26050496026800d0172014c0288043009e1a04210832d027e4c0c458929a82431934026800d00a6199408b811d8b46582208dc635251e232a08bd1b307da46ba03bc30d145628b49aa88ab115226dc4238117143e4ebc51189370c8e0c3403b89d6822f1b440298051022e168c2d3859d1445045e31489d525f2113450b410b87d6239207ec0fd016a255a07ec0fd141e008c03a811b06b6346207ec0fd042a008c03a835b00a623a4186810b11522094455885300a2045c2d1811b1a322d4c50189ef13ea25442268a4a823701bc00e80b68233237c27b88ec822f045c27b8a49142e017c51a411796a6280ca0689ee82174a9c41f8a2281fb21444fe84f716f503de46b82f7010903d6028804d262903a649e84c881cf01c4037807300ea52f206dc05300a2194caaa40d7ac7e1954b72804d00e60a1418e92d88183190cb4140bd8dc2266a054d38b178d027e1ca960281334ffc9748a3c812b1b24aff40938a2e137c26e86110d4a506a046c619115101e632a855c80cf088c1fd405b8d221cb425a84b109661ca421b851500ce1abc02d957909b6182430e8611077213647c587790a8e08642ea820d066e1b3413185630641019e4a496e280b71abcb3b9248808319cc8a04039ad921caa00fc51b0015) (ReplayFast.packedGroup 6 0x2c47b540af8066156c2ac8fa31de63cdc06a8047027a05f478b809103c203fc3a5879d0ece1e640c784e710d901ae01a801b1d9a45fc0a680af0926060c0198f2501aa3b4c023806a829b02bc29c81cd077a034c0a6803302fa074c22d930b031e1da43d08f19152e54f20e9c14d03a63bec7978f18839b037424982df29be22e438c8217041608640e6420b96a2082c10cc17d09c1085e37d901a841735fc2768d9c839b0b7c24987190aae07fc6a8820b09d6073480d420b96f213dcadd8e1e83ff07fc5bc84f71c3507fe27583dc830b0524069855b0aaa08b405881c1077a1eac3cf87cd032e09f4294865f130902be057817d030a07260698ef31e2e070e0f0820a830b05f4069839f005614a40da8f1b0f3a06140f08efa836b05240c741858292034c019879d0f4207843e3816c815f0b7c019817d03063c0c8958f411e4a3b4c04881e101aa011c09f87670ea202bc1c483bd29be3cc2065c1831e89012e0258387130101ae7a08f37029a092a00dd01b1d9a006c0c1815b0232083c1d280f11d420cbc745803300d6032c7988f291e5a3c8478e817d11ee3c0c769813b812204ea065ce8b00360cbc0658fb7074a03c40ad8ea11efa04641078f5b006605f47898091027645fc774413b8092156c2ac8557027603fcaeb40cb874a00ac0be852901963c6c1d2802b0a5206144c78ff8830b052422d8f2f02da23dc7fc416d830a3baa065cfb91e1a263c47b845b1e5e3b92035cecd1d16006c0c1815b02320e94197806b1f6e3ca401580d302fa14a42a08f0d1f86240c8bf8ee480d701ac7a2402b82b600ac460406b8712012c01981f10ab2155c2aa80d3029201ac405885b06e216f422d86f92091006e197816d03fe006c73b8e831cf606d473e814d03921bec1ca8841106214e46db84ac8037060c00d80cb0a9a3f940e18ff88197404c00d87190196085c5d686fb1f99085e7fc848104a24c2c79640cb8e323f3437d85851759006e0c1803300363fb47dc8eeb1e620e5425c804701a6085a00dc03304323cb47698f371e52006c19e80470392092c42a80cb03c23a5c78194e722c60f341299674849f034c047818f0f3e4b3405783bd2d2108be72d833d29ce1c5c22d83d5079e35ec12783cd1e19086612880d30432063c117879d0f4207843ff8ef303923b92128c5392025092e1ca8216845f08640c787a10ffe05f478681c91e2d07fe0b6832f1d0e3f8c7e48ff5030607fa0f0c0470066156c2ac81e083ff403c7a08539029a05f478c8185aa561da20b6c32f01e205b47438fe3201e3f24019839f029a07fc0c280d303063d020ffc1fd03ee3d9ca2b8f8c830b0e1c025855b0aae1d7402c81430f72116c77d814f211a3a8415381d71f1905b619780f10ab615642ab838902da0e7c0c281ff1cee3a0c10281c910aa20143d9837103ce116c731814f211a3a8415381d71cdd07fe10c8389009603c401980d32026085c11781f903fe3dd4a2b8f52845f012c1c482170ab601640a1845b1dca053c8468ea1054e52347ba42198292052c7df4217840a20f40e441b58306399a0c2c18503063cda0c2c3890ab2155c0c18f2903922154402837103ce116ca2c8ed282db0e242ac85571f6e3f840e48855100a0dc40f3845b28b23ba20a1c04708c2016207cc22f0a8e057c01540b18ab6155411681c10f5a1dac0584043841e010a01ac035030e3b3201ac1b5042e00d40bf8f12806b050c01a80f9030a3cb410c855b0ab2011404b87470e9a1e743cd816c845f0e94117416d812e03340b684e5031d08be2a38c7884334e7475241b5842e050c01a855b0ab205fc78980f9273a3a9402280970369050e0a181851e59085e1cf83d729464f02105c79d129907d62bc88e283d703c40a841e78ab2155c230837083c3024407f874680b315642ab838700b106c619e85910ae250dc2c981b12abe11a20edc1d50f6e06520e9c6fb072a0d840e441cd8392552ca9c41c98aae155437d8205072a16f20e2d051236e46348d680d504063ab20dfc51f09c21844abb852482ef170c0bb4199886e0664a1841bbad122e1a0dac74d28d506be1498f00835307841a141a78526125c0d2c42f0aae1b7c55b419b8d2e543a0ccc2c7091905de36589670b9a207c4fc959f261a0bec6d64161807a194c0b0808102ed00f6329841d0079062e09086810aa20a2c144804c81eb0884117405580a647b418c805527ea11bc1ba869f0d56089c07a403189021492006c00d0061060600686ae82f700341bc4177801a1de20b9c00d03990576006815c82d7003425b4161801a26d20a9c00d0ba505460068c20828b00342cd4135801a06ba098c00d033504b60068372824b00340f34121801a069208dc00d0331046600689de822f00344c4410b801a4cf207bc00d14ed03d6006856281db003434140e9801a29a2073c00d14ad036e00683d881af00345224099801a0dba045c00d083102160068a3880ef00345184075801a092a039c00d144901c60068a1c80df003494f4053801a282a028c00d12850136006877a808700340764039801a220a010c00d01150076006892680372a8425c9138801b003401c801d003603d418680212d9a239200dc01b1225008600680530039006e006801d00721b6c010801b07fa014402686410e5e229c90089230c46010c135825f00a7)))) (q (q (q (ReplayFast.packedGroup 6 0xc9417b833305120a14145808b01ee19dc2e3871b02560554028808e812306ec711408f8a4a14c400c408b85ee1bac14482850516259c38c819b02aa01b453a88e9021901be46386070af901ae2798b0880d32c0c1898ae280b32fcc8e1404b94ba0bca024c5051159011e08b80730a91011634b86a2806f2d345dd8ae111e22c6a01ac4f3003202d4019c4f7166d00ae190812480371ba40368714800700d4766801b1fca000c8bf83a70ab615642aa8045008e00ac01b804902fa042c0ae8f0301ca399c04881e101fe3a5c019874b0f521ddc6848f2129823c740fd87c4809300dc2ad85570aaa39dc79480ef02ae003c0378f7503e2084c7a9822d03821ea43d981e103aa3c3411b823d28a23a8a01bc0371f2a3ca40ab8072806f05640ae80731e4900ae02283a70056012401b804b17aa3d4a025c15900e62f547a740499ce607ac73b403781a600dc0be815900e6070c785403781a600dc09e83a71f2a19dc039815b1f7e14e41278ea3045e3ee40a1846103e63cbc7ba8f0d04a60f32015c55b0aaa0364024803703f6012c116802b03821eb43b5805902fa3c3202cc3a702fa042c072808a8097011c1d3855b0ab239dc0be810b1cca039407f8e5f012e1d243ba8449064639e2024c0491cee07d4735404981b205f40e18bd51e0d01167728e6302fa05640ae8ed100e63b4c76f802b17aa3b5a015c55b0aaa07ec116876f1261000e7f28003019600ac8bf8e62805705241d3803301a600ac022804b029e01cc02c8f7103ee012429c8f9d067a05f478594f10ed101660a485392d661e743cf87b3259a01640be8f09126221b47a583bd27210166100814f0206156c2ab81d7054e04ba024c0490ab6155c1c380590eba116c3dc93b72119012e01581491db207dc0348edf03ee00cc0a4855b0aae14e4b59804b0f3a1ecc0ea8237047a3a4407292eb02da3b42034c0d30a72156c2ab9529046e076a022c02b01a600cc0a482df298201a4022806b1dbe19dc0398539032e1e844e280a51dd501aea608ed700d2156c2aa822d03821eb43b5946902fa3b42022c0d3006605242ad8555029e01cc43780e500d605f4022822d03821eb43b594690117339c74a40459d3e011429c942f070e049c7ce406b829e21bc072807329823d3c74d808f1cb2034c0198149182624fc3d08f57138a0b3c0d88f5c80d307f406a8ed7029e01ca015c17d074e01a4015806a80d301a48bf8ed080d301a4035d17f1de501a6294814902b601cc8bf8edf0ed251541de822d27223b5a001cfe5074e01ac00180cb01a601a404f808b1f0a00ac0be85291e1205340da409f83fa2f547a5408b827e027c0be8f0880d33f9400180cb00d2530419283a7041a022c29c813f29820c9406a83a7041a022c04f80d3031e1e7c3d5817d0ab615540c18f0a813f034c01980470ab6156404881e101fe1e743a88749031e1e2c24d82ca8117034c09f811f011605940f081c90f3a3d94015408b8116034c09f817d1e163c5c116815b0056205c2948e9503da11b2045c17d1e0d01a6a6080030196034c034807310de035407280af01163d5c74d81ed0395022e0698033027e011c08f82df074e156c2aa822d03821ea43d5878903c21e7c3e6875b04ee04ec04f80b11cba022a09dc13f028208fc09d8eaa828305f478740b1808e04fc3d5875b0f3e1ea43c48143013e3f4a057cf99055e24940a04069a982032c0018069015e03540588127867a53b206ac1fd04023d3a058c0d3006604fc0a18f9d030a3d72057c15b1f463d84100818480d3056ca608003019601a47ea82af124a05f478b408b81163c3a04fc13f013e049a034c67701a600cc09f82df016220140f0806902863fe4052c59304aa47ac4524069823e0b7c03481fd03ce39647838f5d01170cf42c881b10ae202944a382d6800701ac1d38e6f041a000c73380ef02ae0082001c06b1cde08341d380031d06056c015808b01ba05f42a0824c800701ac73794c11cd607f401b813f015e39cc33b83251cf20abc00180cd1012397a057ce57027e03640a180031cfa0a9c0d840038ab2155c0578e7d070e050c23080030f2502be19e85932a4501ae0578e8b00d61ee41d380d5029605d20c1c7c51e0d05d60be81831e05052e01980470ab6156404880ff0e9d0356019806b0f6607dc09f804701aa1d443ce87e305620bbc09d817d027e047c0e484a52d6504ee01585292d6502be057806b0f661e7415883a71ce6065409d8f2501a6052c7d1802b0a5206d209dc033074e03bc01082131e9e05d409d8f0a832b056c0ab8fa31e4a052e0698539291205060be8f0a815f01cc0ad8157015e3a0c79b806b0f6602c63ce813f248d02be03587b90f221ecc3ce81f7027e011c1928e8b1e8a3f6401980d3024e1d4404fc49b032901ae0fb855b0aae58da00dcfe5003600d4745401b806a006c766806b22fe02bc0c1803302fa073406a809f1df63b4c76883950406052c29c9455285e08b40248ed728ae3b6204fc0d50066011c0a080b11e063c6429c809e8163050402380d50066156c2ac809103c203fc3ce874908fa02c47a041cd9e4a3c2c76f80d308fa05360f0879c81630e54101875a815f0e7c0c180af005605f429480b11f2a3b947948f0d027a07843ce80d5031d02c61cf802b02b6566c01695bd077a022c0f88211000a) (ReplayFast.packedGroup 6 0x1fc38787090e06159c02e8657050e178c2a784ff00020cdc5c3830d0462409c0388dc71b46291c6598ddb168a30144518cbe80e308dc06485cb1156214c3d388592cce073c13180df0b66230c6118e85257203bc15886b280bb000c05a8b5109de2de40c585dd0bb604c42a8870f0122018401b85be802319c432b8011015e036c1128074806b168c0c585a3000602d45a884ef16f2107c20e8035097a1504026808500ba1f54052804f09b63a84107891e80bb107c026854102e603da01ac5a3005b00e438c4003807e08540908037007201f4074855100e2171c2d184ff066e0c34048802d00ba113c2288441089a000c01a808b13d2034c08181171981040e39081031152229c04e9317192d040e65f845281a7356466a810b185d00d609080e90aa200dc01c805d08a211340018441089e00fc10a807d00e2171c2d184ff066e0c3405a84f701a60aec048803f16a6045438f8103006a4c5c48b88a70bee2fb2081cce10916336a074c49300bb00fc10a8121006e00e403e80710b8e168c27f8337061a024401680b501d213dc5a98109057610bc048810319c2017466d4103885e1b040818034821315542ab8d8a8207245c1108aca81d3022c4f4898701d22d4c6d78e0b181e34fc17a8cc081d30aec217872101d2211498b8ca3193a3332074c8a7197e2dca03ec54d01f2153a01cc121042a0bf417d803900ee53942a8404f8d0259dc027404388a24322016c5d100fa00b438c821100730bf403b818a805b00b42e884bd09761504076402d8df202d440e94df11d20004074863500fa17443658565042a197c089802d06aa55e408d84930086153c01c81f123d2276417c9483041e566cafb94cb0312195c1e6810309d613dc0ff8dfb1c4631d46da83bb1a09040e27194df20ae409c0899579132614a45a981030a6a065ca17879f0f421e8c96687e50ffe071431d82f108ae0a740848367034a16ec8ec404380fa151c02195468237153438c82110261044eade835b073e1522081cb4f0a262d8207cc4bd083e01dc2a0803706be03de25e80f72e0a59dc25d84db0d621f5410889fb036e0212077c2011d0a4ae4850838b070a0ac48be40d584421f82063c26f04e24a6205bc6e5133d02c62c78551003102b6a0b96150d010246056830d0122031c05a8b19160a13dc58440ad806e040c1d982f7066e01b40908c78812302b405b801901aa168c01b868107fa0bdc3ea9677015a040c2499557007e085405a811b00e2136c12e8091016258045c340b1807e09743da80ef038e2282048cc711a5e02c404840d58206555c01b80d5042a046c07c81128237171c0ee80390d01044e56f8b4b02171c9414992cb2822378471c8a4f1c0d035605680b72aae035407c8e291a924b2c60f40f9806e040c1d980ad016e555c17b810b023603e4340410b82162b9c0898c7725962f6a089c0b51141042e01b806d007e042c00c80b5022604ac27f854f0072177412e96770faa136a085c019016a03ba081c0ad2aae00dc01f82f70e32545c2d1811b066e0c340638215016a040c085854d09fe044c093812b168a09042e588ab10a613dc5a9940d1a3d04ae47d81c70fe21b6436d89b71c0a326c606412795ce049c27b8c690b2e2f62093cc530b2e2f5a089c2bf170e044c149886309ee35e43f74117981e381c2cb8d3e82172b7c5dc85971695040e58c80d3816a085401f85510a9a0ff427f80d3195a32cc5a8810b194d034e08180d3198632ac652810b875a1112081c4f71941034e2e588ab10a613dc5a9940d1931031e05680b7003102b632b88610632555c01b82f72c52046c05686810c3e39fc7bf8816816f00fc1e88529006e0bdc06980b7018e555c01f82a70df22f3cb568b4b10c6088c3f887ef24d226dc3df8853115e040c5dc87d90216172c2858b7282171b1c1498905184e18b40de96dd2595040eb338aaa816f031caab819d0206180405b4103807e05c2077c0350481035601b82f701a7171c32995170d0230c403693ce818f00dc06385c70ca630c43438c6f09e23152063cafd2aae2bd4aab819d15c62b9c01f80c68197155436182930e4a10bc42b81ae818f15543618aff15ee2b0c32386d90442270c274943d12a60eac57884ff085a136a058c97d038d00fe01f811b0caa00dc618803f1dde0cac01b868106a61c62057c43b068d00fe01f86e52412026e7bc851700f500fe05a892f006e195461885dd0c6e19fc07486e5028a168c71580b504b24824911963f22aa147c2348137007e08a4017809b02fe061c9058163085a3bbc186963f01d2488c3728019015e1c7c34480b1016e031c1498863242623bc2798a11159d031e5808b13052a16d205bc035167502c63728ae315ea2b9c1838ac2815f1b945dc8b1916960c1c56f4037806e0c9477740a58d3e233204fc7290331027639289288137253c53d409782d627ca047c6d7018d022e6808d1d17d633645288c8e806f0a2c01b832f066605fc144808b011e3a4c509408f84b202dc04d809d0c0a1f540474037812e18dc199828b05120cbc045803714261494991960b0cee1f5204bc32f06660a2c144808b00f5023e270871c8117013419a8718806f0cbc199808f0516022c144816b050a1c6433b826b0e32168c3748dbd042a006401b8041062a01a44d58b1d10922caa047d60f0117)) (q (ReplayFast.packedGroup 6 0x1bc428b85510e4e01fc095832f154a2fa475080450ae5042e28b810a82574ac4095812d023a2b62096c9ad025604b408e8ad0825b155c09586df000a02a4136862315a62b242198953158904ae57e8af109da2bb2093caa517d2131c1a2858e824b16a431195df0762214c447853713a9048e0698bc48147003c18c80a280ef01dc0074121979e2e1c0dd8ba50237509cb47411789fe153427f8505003249e423d830d04d2045c5d18af10c4655a458641178a062dcc2fe8aea81fb195407e41158dba4e62089cb3b16462c245c289a7170d040e5738aff15ca2b8c4d38afc8203037c149842f0d92040436a8111022a040c08941158be617ec4a941138e3e1a8418485ed1b510446149871f1152229c43e87532d41040e081853b0202037c14986d50326040c0898165022210bc4a985f50aae116c9cc950922be13fc04284dd09be26844b986a50351044e08181010daa037c149871f085e1b2408a85ed10fa22a408941158206040406f93ff112a47bc089c4ed140e457c67441038202064c24b86d509e63dbc06f842f0d92116c08184ed07c904463188ac682070a4c28b81030bde0c34085c7430e8218444bf4103a6360a4c9ff8953112a17ec2ab901324260c0c005830d0eae344a080c4f31ede037c149842f0d92040408185172636042c371811112a6155c47341118c4617bc3eb8bc4821710bc22d8d150aae1b7c4a9862f0c46338c1858bc4820713b45d0410181be0a4c21786c90202346c36d82ed2c55040606f89a71799037e06f8b0280fb1bc4afd40798c2601e201dc03b020201f45e24101807604045c28b810e3e188c08188212b0a18f432c8b6315da2dfc2d480651676003c5918b79075e1852081c10116ee00ec5c0800b170a188c08184ff0a2e2de45b183af0342154459d83fd11aa2dfc37696b1202e2c8c29682351611040e0058b850c464c6ca03926b16fe2c8c576848507610406002803b02020444081810b04da2b42081c109280e040c00784ed2d81044635d809a82172bbc435868a8213145c28c8b8909da2e52080c45b0d7600ec080809b001601c2081d4070b55040601d8101178e2dcca868bc12d6216aa080c03b0a2e1b5424b842f08b61aec04d800b0c46404c2768b3f12a62c3204dcbc70e3e2e045a3866f165e0194b58940716de2e445de84ff034e2c5201dc03b0136482437885aa807719542d7810102062d4401d85171fb500ee59d92090de22c8c935803b0a59040e04d86550b5e482437884f701f5040632a85af170613dc5ae409b8caa16bc04d40fb8c2e2d42015c02b165903e600792492af201dc02396770d9a05ec20f84b502a503de92f93630aa103be24e86d5104e223c520846681d307445a240af82aa02ba067d1c1238614cc8a0409d885e1b1404e40c38c96088c11b871f165e2a9c4868911162a0a540e886e10d86218c15e82a9048a1fc43f7813f04021f2442993390492030c05e8101019e118c1c492a281bf2c5c3368b0880ff01fc07580de81cf2ce447a8b208087010c09940afa6621bac2b940478a9e152426c88cf02be011a01cc5c924be00e4a794077a856145403b80ae81bf4d44a2c818881bb2e8c3068bce804b14ec0698025164e1a4459f402581a62a7432086b70c460d3c2798019001e0e0c54285130049034e5e5807d175a13cc5c140a38a2a10dc92480852a3e560a03ecb1717962d24a85889523de034c5e6865f00fa2e84051816528560d0203ec0d3179a2f2c5a4950b112a47bcb358b932426227442e86230c022bec4d38b310526190456e807d063200345df85570db2254a06dc4ed1705034e0698ba1170613b45e540d38a2e4c6c5df80932c7a55e40b7800b17262dc41bf854d06da475c8ed943508be4422038c1a10a99005e00b851700e101de35882970222039a012d43d08e9003e28a942b01a614540428017196e5a6cb1e857b083a107c92486110c3a182428a9579086e036c25a8077001e0094353892b2a461242007c6110c3a0094b3b800f14e500960968ea1041e009435381b681ab012c59740178a2a5a6c00b865f0a2a509c06a819f0a8e44f424440d5a4923e2c28a801701ba184430e86092af2021465b865f284e14a406a84b108fe10e4212961b000a037c296826d14f1037e32f823704c603ec0d588d90b0229e483d96fb20c2427445e911081b71454abc84372ad61224a91854881ab145421b956b0912548c2a540178cbe1454a13942b002e1484159925681a7005c290854c8193033c13c40af8dee1582056c9690fba18ca051cbc5162e2b7431180d481170ebc1b6850d106e135203ec22109a60c2201cc657007101d6307861a80e3002c2a64061923a11ac480405d8246153c00c404f810a009c112951103be184492481ad09b500e611380a304b6099201acaeb0a222bc2015c8e7168900461928756800700dc19b40018002000c05a8b51002213bc5bc85c7006e00e4027951680030004008c0031709000601c80010022024400180b516a213bc5bc80610055004600180b516a213bc5bc8215000210741be806104b2195c01a94cb015a049418680f9170e1c64338801104ae187413181cf16fe2ddc4f38b62806b107405a8cd7026a12f438c4001812200d400180b516a213bc5bc80610df2096410a865f0316176c2ee85d1282e4f6c09880510aa2) (ReplayFast.packedGroup 6 0xa9c00f8bcf00b62f0432386d90aae2c64148801d0b461c1438580df01ce22ac45488530b160d945c2809f13a22e8a073c2fd003e2f3c02d8bc10c8e1b6493a8737178e13fc12c855f12c9037e2d1801f179e016c5e08647172a02f46fb8bec817b22ac429940d009d007658c8291003e2f3c02d8bc10db21c8405486cb0e221ba45ca801d178e49d44548095170902cea088b4a803b007417e805b1782007c5e7802d01da006420d850916be013c2e588150bc102a65a58b190117022c5dc405b803e2f3c3738b1900b61c4430f86cb16662ee45a583110117165c56f405b8b862ee458c801f179e2d2c02d82f7270a2b7c2cb830d2b9a5ab2032c7210db64bb49c6405b96322d2c14985c317721b1c2e38bc70c42168c00f8bcf0e422ccc36e831124ea22ac45489b7084e15ac2238b8480871b9418d82f700860cda00fc0b310ba039c57e8065178e007c3dd8ade803f01945e3808b0032013c202805b003e0c6c059885d1026039c57e86450b4615dc2cc87d306ca13fc1fa85f10152030202dc01f0636022c00c80b310ba01945e392b1178227840279385080a1b2c02d8bb8803f02cc42987c900ca2f1c0738afd0c8a2ccc00f80df17820f6c37095df2ace163405e8bcb1772168c1b286e5267e1b2c3898b4b061a013c997822304920fcc20040dfa636007e08480df1666022c00c80b310a601945e380e715fa19145e083db0dc2577cab3858d17962ee42d180b7003e03ba084c06501ce0c940548004816702cc00c808b80ca039c054808a816701945e380b3080a013a059c0b30fe204245d18503009d042627f810902162e54283804e821701945e3843726462d7c312831b267e1f4c5e58bc113462e12084cb4b01ce2bf459987cb02ca013c2839519172902ce5a580b301df2e8c2728b848167013c05987250a52209c0328bc7170a01ec6958b95001612542178a4b17821964abb831b1632404c59992db0d921b8c43340b3809e2f2c0328bc701662d7c6958b95170a1aeca86842f01de2f02059c5290165039e43580f2816b57a45e04065807e58fc2d5404f809e00645b984f316c5013e5b980b516de188c02780e700ca2dd4af18b0716724ffc3008293113a226c575885d01460c640068b6716da155c36c89d116c5013e5b98b65016a2dbc3118b070d8604245ba95e30db6042c59c884b2c5e50f4575830d09fe013c12e410b96ea2dcc5838b21134e2ce2084cb73016a2dbc3118007063a0c6c59c8aeb046a2c8205acb6316e602d427b8b4e816b59c45758b73016a58fc0848b7481fb03f400341099672206456640f3863a197401340e796e602d60798b6f016a225490991ef16422ce4073944716ea001c911830d15d6218c58340f38002039a05acb6309ee2d3c0798b6f016a039a079c62327fe2c1a02ac5c103c500d658c803515fa12cc0918b850d7616ac5a58bc70da212d4258849305260154a118bc10dfa155c44788892b1621745d1942716be21e45b940358e5a08dc259812302421b4407b803315fa2d2c4258b188067190407986d12c5e188ca848035284e22841898033167500d6084831300690426adc8b3a81ef2be45a3965d162903ae16683a90149037e32c8026813b155404e40bb92d2229c34692ab240902860de883b0fb2326c8fd8933054a08141c78d4a81270c94002408b800a022619280068103048c003801901022cbc5e38b6f173e2ef45a38e47192a1adc4398ada810301fc5e084e9173901fe2d4807f011202042748b0c81030204347408989d22c9a040c8890ea6542a03fc5a90c7e155c5a58b3316e62e8c58c83af0d1e223c02bd42515bd00e63a98ffd15b5009e00392b10e7e1bbc37280270057120c342802b0d16039c2d5840b01a5009e003873f0dca1bbc9588019090600ac34580e7091e0db48eb954927b6477c94983ff01f5001e040800724ca21ac9588727050a022402b807f0a8a00e4a7996d304c2009ca274081800e21ac932851709fe1974abb92b1135a1ab4040802b01ce16ac1d7803b0666022c5e293370135022e00580d30aa20ff446a4089800e21ac32e92b101060224050837a80ff001c32e9577256219fc5408681041a0982033c053066d001e4d692b1000e3bbc32a96190eae145c51b86ad1dc61b3c27f803b0b5600ac34580e70a5a09ac325843301be225c033807f1639001e003808b02162e7a045c007256226b45e38af9177a2dbc5c88b470ca214340338b1480ff194412281d106da0d6458140678d860a4c033404b866e1c6438a83a723f1010e17b861f270a0b34a208045041a2a6a003c1a1011609ac00389ad00164ac42a68551008606240788aa528b2054403f92252a52012c38c8b33165a1f3c069408b800e024c09540078342001a021c9ad00164bbc28b92b1155226b4005954901d60b040c3804301022de45768b63170a2cec5bf84330dbe0ebc1b686230446155c4a98887219620a4391408182122dda003d2b1135a002c2a8854d01ee145c8208aa907fa05940458081000e01fc25f4081810203c40f485ce800f26b4005817d028e153428b80f702fe4ac4554855107fa05940459041000e14a403f81ef02560a34a94954f065e07c438c8015017640a406985b709ae50ba045caef15ee2bc40458aea80ff26b4005807f0412153428b832f025501fe4d6800b0a9a))) (q (q (ReplayFast.packedGroup 6 0x141402c910f229a426c0668e1880b7046453a8a9f00b5019e00c843726461622032c019170e13cc02a4061864e0684198848f18f24cfc1d487d502f206fa02dc3eb009d015600f8bce80a70004277800e808f036c007c00f007a016c029804f008e2ddc0308055170d0186317864d0a26542202ac0890075003e01e805b001e1594366807709ee2de2007c04716f2003c5be4047807a13dc02d400f8a2a011c007403d80b6014c5d1803d001e14540308bb9008f02149248077008e03e402a955f03021cd2030c5650d9a01da01ecb95003e2f3c027864d22be22ac01e863515be2ee42aa966f169500f60308653172a007c5e7804f22be22ac40989b7114e19341d68df70e521c8401e80651772155431591f5043a11a41db837700ce19e42d18c9d1709019e00f8bcf0c9a1c842aa915f114e0eb431591f50d7222a442388251156204c4db86d1123a24841fe83f507ee0d9c03395070dea2ccc5c2842f2c1a5674155887a80cf1ae4368865f0b4619dc33286fd0ada0014100849f045608e40644065803e2f3c32693af10fe17041fe83f506ca541c2ce86970dea53fc142820680c32e5400f8bcf009e457c45488251bee019202dc05300b6007c5e78b5f174618dc20b94272d762e541a4804f1bee457c454882500c22ee49d78065970a26f45e04061803e2f3c8af88ab10a626dc35c96bf1782194ca1c85a300bf574c56f405b80a6016c5aa805f00c2014c5d286d1082e1adc02781a12c3e154427f84930302590c496934a80c3105c31b805300c2013c12e8527261640642a783eb01c628349b1406197122e9420b804f22be22a442380610b4656a4a1c406191262de202fcb55082e18dc07e405b80b6017c31b84172c164e7402794272d764c2c1f584ff015601e45cb967115fe0d5c5c3842f00c216bcb2186530b4633f45e1406184d62b84318821f1bc9017e02d8b6100fa03ea02dc05b009e017c44a91ef2696457c27f8b532af2003c92480f9008e06040bd405f80b61adc2878aca80b7013c32686d1082e18dcb05939d284e5aec98583eb09fe1cbc4558853136e0d2402d805f0c9a1b4420b83eb09fe1cbc45589b700c222a442388250a52019403388932c1a56742d1813f040a1a0405383332605019e5c789c11719019620b863702c222340d185a30b5a02c202fc6b716ee2df431496bf0ad65aac5bf405b809e193436884170c6e582c9ce94272d764c2c1f584ff0e5e229c3a988a9104a1adc9d7850f159e1adc287893525f62b42029c65f1796246448a8ba100a62d7431b8079082e509cb0596bb179a2e4c9ce930b009e0d0428988ab1152229c42988250ea63be45db93af177e2e0c02f926d14960db40fc83950932424c9ba91d480a72f2c27b8b82805b2f2c5e78b190da2071a00ec85d0182013a001cb19005a000c00e806d172a007c5e7892115be014c0488b330522016c4b08b4b17720884aae8555037a18b436387f10fde245c3df809d086a5a9c050405b8122007c190405395be0064186801f179e2f1c9c688a7240202ca016c02d0aaa155c5dc8177178100b65a5801d09662e545c2842f003e2f3c36d8003061a00b418c8afd13762c62016cadf1696088400e84b3172a2e14217801f179e2ccc58c86c9122d000e00f8bcf169600b459986dd1632000c4258afc8007000c58c801d0e0e1c345a5802d16662b7c00f8bcf062259ec1838bc712c22ee2001cb4b003e2f3c0168b33003a01b40298adf2cf62f1c01b8003076631e2029cb4b005a2ccc00e805315fa12f425d81a100cd014e14a801f022a2f3a016c01d003e2f3c17b806d172a1b6c016869f0d560a3c07580a5015e168c169820d00a64e6457e4053839e007417b806d172a02445e3801f179e07945e0885924e222a49c68019097a04c4033402d9632007c5e7801d05ee01b4a209593021e37dc0aa9393039e2e5436d86eb01220a4c0e38afd03ca07640168bb900de231c03380530042038403a402d9782007c5e786db178e1c842aa86c72462213c9b48b84803b007c5e7805b17821b6400e830d005a1ba40328719059a1c543658bb916965ab41888b3301224e4c5e391eb2e36073c0ec9231012e49c427f88a92521019600e801f179e0bdc045402d805a00645ca805b1782155c00f8bcf1632027c0489385178e2d2c5c286b5052610bc032409f803a007c0458bce805b2e54016809f1631022e0458b32813f1c642d182cd003a0c3400f8bcf00b62f0436c85570e42027c599938527262d2c5c286b5039e0a4c4ac409f803a007c5e7808b86222d2a016c01d00b62f0417b8b1903422ccc5ca801f179e1c842a684ff009e21a45c2401d8116187c599871916320a4416f801d003e2f3c02d8bc10db2027c01681a125de2f1c2a6841309fe013c5af85cb115622a440992d70eaa0ae41b6811f01522e5204fc08b0c3e2ccc38c8b190522007c5e7805b178200645c284e51746027c5ca80a925ce4bfc2788b5e8153022c37487110d962ee42d0801d00b62f0400f8bcf12aa22441cc85a5178e00dc340409f8e42142404a89d2811700742eb80a8803b0074599938516962c64365808a803b016c5e0801d013e2e5400f8bcf0e32168c06f80bd0b95037e00f8df7179d027e38c85a3003e2f3c02d8bc10c8e1b64374871516321b2c5dc9273115626dc64d8ade803b) (ReplayFast.packedGroup 6 0x34494a836506da0d9c07f8bc123da2bf40268b852b3a224c95a89dd0b462d2c3c7859f018e073c399404d807a1bd402a800317961b4402685a3008a1bf435c8bb880c32e540018bcb0032007c2928055091e0a6a02ecb19172a01845a588a7240222a402a82930ec62bf402e8b8480c72b7c1108b1905260c22030c05500562e5202ec84700062f2c01e80550e421aec2178893268a02d201ec0030b5500be32f802e8023197c0084023807a008a029c053004500060008022806b197c01a405b9116008a007c00f0045016633e8022807f00fc0114051acbe008a026d5070045012eb388022809358fc011404781ae008a022c5c10045010e32a8022808318dc0114039882e008a01bcaf1284e2ba2018c6c30221005600a8122805f1ca40d080108047008c5c0402d8c720262011cbc709e6008a008c2f70dd60c6419b801104fe0a0c0f28051009a012a010d57523da07944ce865b0041008e00c8bc70d8213b427b8b9f16b6509c5a38b91085e008c5e2809b0daa2f2458a81110057457c0274023a84e2e445e3802b2de6488c011865915f2030c5de402b962a2e445e4802b15b5008e18d802280572f1c38f86db00560a4c5da802d11362254423809524262ef4aae88fb165e2be49e580bf0b46224c5e2402d9ffa2f1a015c1bd019500a636d896e80434c2c014802f0d3e514c305958e803b02744544015808e2f2a005c40d22fe4492004ceef003a002400a800b172100567778015003a00245c840158dca5724958804500862794004801d000e00640278b8f15de2c9420281d10b9e497c8c2400980460084004836d009d002600486e52b924ac44f28031004200ac016801d0e7e180c99f8727006e00548de91830476090c00280e32125005600486e52b924ac44f28031004200ac016801d0e4e5524a43945b114a4f6c2e78553002a0ccc2d2804119da0c3c696403789fe101401c85a30b4a02dc59581d1147d00c60048021005600b400e86e52b923bbc958802313ca00c424a91c1230e07441218cf121320db4a4391d68063002437295c92562008c4f28021005a3bbc01b803106da369201bc0090dca5724958802313ca00ac016801d1dde5524a4385cf066633dc020830f1a6d00c68c181d1165d008e00480450085002600e8021005a3bbc003806100120bdc958800b178e030c5a3400980120cda010c01d00424ac4777800b17790086018802d003a1b94ae492b10e4e00840228005008627942e79363066e1c2c01185df047600da021c01d0dca5724958804280471c2c17b85df13ca008a010c7190dca4ac4015802d2b92187c17e82fb13ca011400285cf0092008407080e5008208ec8c391850a7a44a2024c083018901160038008806300b400e86e52b923bbc958948706fe0df49ed802f0e32565c55285ce805b001c00c801d005a002c372933f09fe57249588031008a00e42d185a5016e31fc2798c68808b320c2798c6a807310142228871281900c637295c915ce00b49588c5d006230ca01bd2b3237900c636f855718c2188c4a9842f18b100b637295c91dde2be2015c00700310076003892e80372d3458d8ae10d860f4a008c6eb008a0b4c00d87588013007401b8285005a00e40048add1796206457d4009805a1b4401c801d050a004400484ff065e0c9413583d1038e2bf45618103017600ac3188af52a12191c08386f50fd617040cd80312a0d00e6016801d001213fc01b828515ce193c5648b492c962d2a016c01100c900ae35f802c803b004400c802b0246000c0b8802b0246000c00484ff0032007401c8623065e09ac024889d112a21748f785eb00c64a9c2d18b8f00da1c62024c003002200241978db10d6a006c292403989e62e0200ec02b0246000c197881f10ea0cbc0158123103e000c00c826b00722d1c00e8ef9168500e6197802b0246207c001801904d61a24395889d009e21740608b1515b62ed4016c1bd01e900ae00880090df200ac2bd8ab926920092015c0090df2004427f826b0056015456f8b4b178e189c016966d15fa22ac42e8e53016a17aa015c011003209ac35b802b1792188c6d8801d803a2272015c26b001213fc008802b0d6e1b444a28019065e0c9419980f704fe0a0c37f91ed1b3648bc2c7402b8d6e00ac5de8bc915b61b4c323943e80571f0c31187cf2a122f0a008c009065e0c9419992b100221be401580392c4649845528081068a082423b80b0807309ac19292b100221cb402a86f9065e006401580590666012401c886b024d016658a87cf162500e636a8019093a1cb402a86b700b21c048da888913c200e202cc6f9150e0b8c3e78b2c80571954b1f80268023004414292230245004619292b104d6004401b963f15f62cc45df824516910046091832525620cbc199801100da27840158209244a0352015c6e5256205544ed810c80231164335871880130c940048011280e4ac499f847b005501265c887cf171d00260048059006e0124241894b23c90126004804900b30ccc00c85850666565402e4049806e123a004c0190092016400480670365012602c83330a62021c02c832f066614c4078805b04fe025c03980670092048a02dc333064a033c298805900ce0cbc02d80730e32086c08b88ad0245016e5f4805986661614144828b050a019c22d832f064a0ccc02d8155153e)) (q (ReplayFast.packedGroup 6 0x2d1400680328023013c32086d10006188c35b8b092a161ef44a2889d061a144c429885d16ee10545bf800d157e2cea005c641000a000400a80030c46013c28895088003000c008801b0026004401180030012000415396872b72044a004c1a100090006009801100121b2c002800109664e1400540018006001400080231b6222548f78641003e00a44b389cd0a9d004e01a80118046002436580050006000403b801116362d346d88293113605dc0094011800a1b2c03b81a10e52008c00180010c4600646d8889523de00ac59e89a70c022c940088aee80331ca40118b030006001400086232d0e1804580801115c5002600c8009000600140008623003a00d4016800317362cfc5bc8b890aaa0cea016c0050006000401684ed16ed00b632080030db613b42198df9167602345be402989fe008c0028003000200a45c486db128900a60028003000219040138b7716761b6c21980311bf1009e2768002803b000c00dccbb161100660048003000a000425981a10162013c1fe864300164e1430f86990b46004472683d08017000c08984ed174a2c3459389a7167d00260028009096614540384009800a000c0008023001200bc6d883d1113a22543df885d23de002c57f8ae100720aea005c00500060004311804f22be2cf43008aee8013001401180030002188c08980090032002c027401996022c0c5888b0b003a511a005c00300162cac5928b1d1b6200a444d400b80061c7c4d386dd16862cf42aa842f110a457a004c00317762e5c58d8b4d166a1554371897a800b00140168064800b00f4027801900060014024831b0012034c35b86230e56227c26188952426227442e82a7005a101406087db0b4616e42db85a9001608dc18f93cb09fe2d14482890915b20a4ca088275062e1fd43af82e9094e1cf4859853e80170014024831b0012034c00180190d6e188c395889d10ba1f6c2d485a30182190c202881300162b0c5648ad92ba21f4c2cc823f09fe4d9a005c00500920c6c00480d30006006444e885d0fb616a42d186230182190c20288952426204c35b82a7005a09b413a8ae715ee0a4c1e994110fa6166418b84ff06ca1fdc3b283f8800b006c002800b0012034c02180268017002c001830d063a010456e8ac31592574401f4041863a0c9418680031ffa22549098045282200fc08e8ae680172c5c562803f24460024571826d0125001600d80030d6e00145808b03158a143c44a92131b8a03cc571400580061adc00c86f9003600140058b1d158e0a4c1e9816500822c940808b228083016c01387450cb2010403f8d028017006c0018019000a1b5c026800b15ce011c02d8027024a5b1a005c00b0326199a026c0f30035011e00186b7008d002e079800a808f2b2459e8ffd25d22632005c2e30522000c35b800b04f625a405687ef11121f6451e898d0e620a8a005c2e305221b5c0018ae715923ff444d92d70f8203a415b400580060c34192831d000a0c8c19380470dae0a441718fcd227e002c06c818d0f3e1dfc0268ac91ffa023c39e889b277a1f7a026c2e30522000c35b827b032602b43f793bd26b5011e0018b1d158e59145724045962e2d244318afa8037000c0168b1b008a2cd4148801b02ca3a4c15d4045805a04e201cc0032ade14043dd81b9177500d60dd8ba4805b006400184f31676284c00c8035007a01ec149800309e61b0c56788eb10323ff41e982a115da0594477865b005900d60228003007a1b0c00c804d0db200e401a8ad280730064001803d009a1b64279805500ae0a4c3618039008e05941e98ace808f006400184f5008e2b2c01ac6310069015e149939915d9015600c800309e62cea028cb3d10962bba01cc0030db21b0c01c404d800600642798b7e808b0064020c4e9000500f600c806b000500e631180358b0e013a011c0030d861b04584401f964a59ac593401380061c7c5e18b97012a2e1a001c03500aa000c5e586d1009a004c939872f0046007cb5680a301b900d602a80031796004c00c85e9009d004e5a588a72402018c0118165006a2d7c0288013006a2d7c0018bcb170a1aec0b288a71152015436884cb08620c045098039007a2f042ab805c807b010445587c9007a015402293cb2d5a015a022c00317962e1435d88a9108e22ac4db80550da2168c02286fd1772113402f4057809a00f49e5805915f900d60b280351709004e0098165115217e402b805d16bd015e1d6804e80272e140b28057002600d67d7802309e250ac00c401382ca008c5af92ff0aae156c2ac800317962e14011845b00aa00f4153801f124224745d1816902ce139400987490032202c3cf878b006a04a406e819103423cdc79d8ed3094611448bf848106e23b0202bc8ab009a015a02ecb85004601540018bcb0da22c6414989d100a34bfc5d1404d809a0152011c05500460136326804e804701745ca805500062f2c368803d054e248448e804f1bee457c45588a90f92204c42e8825108e008c5e086f5170a10bcb0692fb2b3a224c0288c0b01fe0d941b392b513ba168c32d859f0f1e2bf40e780c7020a02e420485ff048d008e02684cb00c201545ca804f22be22ac4298003179659fc011404d972a000c5e5804d092e2e12026c0551bee013c5ca915f174610cc4548847104a01740018bcb0da200f41538921123a) (q (ReplayFast.packedGroup 4 0xc6c004800b002e1b94001831d06461c6438a85a30d96003c2768b0d15e22e6cb328ad2801f00040058005000e0c745768b0916fa5994567400d801600140008089117e00ea005c001000a022401f803a8003001400080150016003c00686d1004e2c24008804b15da013ca3688a7240223ec59d4011800a0004005800f004e000c0298b50801b2e1c00280010016009c007400b800600040058b87001a13b4012400d80162e1c00180050022046c027800b001a155c5e18555177617d42fd80111636000c3118b4d27fe1f8444e81650f7e217490b8ae115fe09b4b6582330cd22d8405583fd0c72582a006c00500162e1c0088003001a10bc009400d800a000400a800b170e2c6c00880190006188c0064019800a000c36a801382362e5a008c00b006900364a98b4c8017000c000800b004a190400280150da2188c35b804f002236c43de8945113a0c34289885310ba2c2c20a8b13001a01a2008c0050002005400186410c4654240278513000a000400a800b0006009400886410da2188c38f950b0f7a227444d830d10a6217420a80130c020a4c221801b09ee00dc00c800d1739006e5c78b8d0042014200cc0030c460014a138ae9001a2d62009c005000200540058003004a542c44e88530c46013c42e84150f7a0c342898641167a) (ReplayFast.packedGroup 0 0x140008089007600340028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30852 : (runProg 6 (evenMask 217) (s30852,get4 s30852 0) p30852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h64 h78 h79 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30852 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,Z6662,(R u1 Z4 1)⟩,⟨(R u4 Z987 4),Z4494,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2033,(R (R Z5149 u86 86) u106 106),Z2033,Z2033⟩,⟨(R u53 Z2736 53),(R Z5800 u126 126),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3840,(R (R Z6970 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1215,Z4646,Z1215,Z1215⟩,⟨Z2233,Z5302,Z2233,Z2233⟩,⟨(R Z2910 u128 128),Z6006,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4097 u15 15) u79 79),Z7265,(R u1 Z402 1)⟩,⟨Z1464,(R (R (R Z4937 u15 15) u79 79) u90 90),Z1464,Z1464⟩,⟨Z2402,(R Z5479 u126 126),Z2402,Z2402⟩,⟨(R Z3075 u64 64),(R (R Z6232 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4266 u90 90),Z7613,(R u78 Z689 78)⟩,⟨Z1818,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1818,Z1818⟩,⟨Z2609,(R Z5685 u126 126),Z2609,Z2609⟩,⟨Z3415,Z6422,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,Z6719,(R u65 Z26 65)⟩,⟨(R u53 Z1032 53),(R Z4534 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2077 u103 103),(R Z5177 u86 86),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2754 53),Z5836,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3879,Z7042,(R u65 Z213 65)⟩,⟨(R Z1310 u30 30),Z4694,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2254,(R Z5358 u90 90),Z2254,Z2254⟩,⟨(R u121 Z2935 121),Z6054,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4115 u15 15) u79 79) u126 126),(R (R Z7410 u64 64) u128 128),(R Z514 u15 15)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R (R Z4955 u15 15) u79 79) u103 103),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R Z2450 u79 79),(R (R Z5522 u93 93) u106 106),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6297,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4321,(R (R Z7681 u64 64) u128 128),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1859 68),(R (R Z5033 u15 15) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2665,(R (R Z5710 u103 103) u106 106),Z2665,Z2665⟩,⟨Z3471,Z6468,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,Z6787,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1143,(R Z4567 u106 106),Z1143,Z1143⟩,⟨(R u46 Z2137 46),(R Z5220 u126 126),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u53 Z2808 53),(R Z5860 u126 126),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3970,(R (R Z7117 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨Z1372,(R Z4732 u126 126),Z1372,Z1372⟩,⟨(R Z2290 u106 106),(R (R Z5388 u90 90) u126 126),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2952 57),Z6141,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4164 u86 86),(R (R Z7460 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u65 Z1694 65),(R (R (R Z4972 u15 15) u79 79) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,(R Z5559 u93 93),Z2485,Z2485⟩,⟨(R Z3260 u128 128),Z6341,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z887,Z4354,(R (R Z7790 u64 64) u128 128),Z887⟩,⟨(R u46 Z1933 46),(R (R (R Z5049 u15 15) u79 79) u126 126),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2693,(R Z5744 u103 103),Z2693,Z2693⟩,⟨Z3534,Z6514,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3803,(R (R Z6883 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1177,Z4599,Z1177,Z1177⟩,⟨Z2198,(R (R Z5266 u103 103) u126 126),Z2198,Z2198⟩,⟨Z2878,Z5954,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4077 u15 15) u79 79) u103 103),Z7199,(R u68 Z365 68)⟩,⟨Z1396,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1396,Z1396⟩,⟨(R Z2346 u110 110),Z5449,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3014 57),Z6186,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4220,Z7544,(R u68 Z592 68)⟩,⟨(R Z1763 u106 106),(R (R Z5001 u15 15) u79 79),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5660 u103 103),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,Z6381,Z3355,Z3355⟩⟩,⟨⟨Z956,(R Z4398 u93 93),(R (R Z7841 u64 64) u128 128),Z956⟩,⟨Z1973,(R (R Z5081 u86 86) u90 90),Z1973,Z1973⟩,⟨Z2714,(R (R Z5777 u106 106) u126 126),Z2714,Z2714⟩,⟨Z3577,Z6609,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R (R Z6671 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z4504,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2040,(R (R (R Z5155 u86 86) u106 106) u126 126),Z2040,Z2040⟩,⟨(R u117 Z2740 117),(R Z5809 u126 126),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3859,Z6990,(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),Z4670,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2237,Z5311,Z2237,Z2237⟩,⟨(R u57 Z2920 57),Z6022,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4103 u15 15) u79 79),(R (R Z7277 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2407,(R Z5492 u126 126),Z2407,Z2407⟩,⟨Z3092,Z6241,Z3092,Z3092⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4274 u90 90) u106 106),(R (R Z7631 u64 64) u128 128),(R (R u78 Z700 78) u110 110)⟩,⟨(R u4 Z1828 4),(R (R Z5021 u15 15) u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,Z5692,Z2623,Z2623⟩,⟨Z3422,Z6438,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,Z6734,(R u65 Z30 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4542 u103 103),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2081 u103 103),(R Z5186 u86 86),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2758 53),(R Z5841 u126 126),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,Z3883,Z7062,Z225⟩,⟨Z1342,(R Z4702 u126 126),Z1342,Z1342⟩,⟨Z2264,(R (R (R Z5371 u90 90) u103 103) u126 126),Z2264,Z2264⟩,⟨(R u121 Z2940 121),Z6076,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4120 u15 15) u79 79),(R (R Z7422 u64 64) u128 128),(R Z519 u15 15)⟩,⟨(R u96 Z1637 96),(R (R Z4959 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,(R (R Z5534 u93 93) u103 103),Z2454,Z2454⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6305,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4328 u103 103),(R (R Z7704 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),(R (R Z5037 u15 15) u79 79),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,(R Z5717 u103 103),Z2671,Z2671⟩,⟨Z3488,Z6484,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,Z6823,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1155,(R Z4572 u106 106),Z1155,Z1155⟩,⟨(R u46 Z2143 46),(R (R Z5233 u93 93) u126 126),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u53 Z2818 53),(R Z5864 u126 126),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,(R (R Z4054 u15 15) u79 79),(R (R Z7151 u64 64) u128 128),Z334⟩,⟨Z1378,(R (R (R (R Z4907 u15 15) u79 79) u86 86) u93 93),Z1378,Z1378⟩,⟨(R Z2294 u106 106),(R Z5399 u90 90),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2956 57),Z6160,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4182 u86 86) u126 126),(R (R Z7478 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1712,(R (R (R Z4976 u15 15) u79 79) u93 93),Z1712,Z1712⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z5570 u93 93) u126 126),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3319,(R (R Z6348 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R Z914 u90 90),Z4365,Z7801,(R Z914 u90 90)⟩,⟨(R u46 Z1942 46),(R (R Z5053 u15 15) u79 79),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2698,(R Z5761 u106 106),Z2698,Z2698⟩,⟨Z3540,Z6525,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3809,Z6910,(R u4 Z157 4)⟩,⟨Z1181,Z4610,Z1181,Z1181⟩,⟨Z2212,(R Z5271 u106 106),Z2212,Z2212⟩,⟨(R Z2883 u64 64),Z5970,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7220,(R u68 Z372 68)⟩,⟨Z1410,(R (R Z4925 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u46 Z2351 46),(R Z5456 u103 103),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 Z3028 121),Z6201,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z619,Z4234,(R (R Z7565 u64 64) u128 128),Z619⟩,⟨Z1771,(R (R (R Z5005 u15 15) u79 79) u103 103),Z1771,Z1771⟩,⟨Z2577,(R Z5665 u106 106),Z2577,Z2577⟩,⟨Z3373,Z6394,Z3373,Z3373⟩⟩,⟨⟨Z966,(R (R Z4416 u93 93) u126 126),Z966,Z966⟩,⟨Z1978,(R Z5095 u86 86),Z1978,Z1978⟩,⟨Z2718,(R (R Z5781 u106 106) u126 126),Z2718,Z2718⟩,⟨Z3586,(R (R Z6628 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3683,Z6682,(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),Z4509,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2056,(R Z5165 u86 86),Z2056,Z2056⟩,⟨(R u117 Z2744 117),Z5819,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3866,(R (R Z7015 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),Z4682,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,(R Z5326 u90 90),Z2241,Z2241⟩,⟨(R u57 Z2927 57),Z6033,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4107 u15 15) u79 79),(R (R Z7292 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1566,(R (R (R Z4946 u15 15) u79 79) u90 90),Z1566,Z1566⟩,⟨Z2415,Z5498,Z2415,Z2415⟩,⟨(R Z3099 u128 128),Z6258,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R Z4291 u90 90),(R (R Z7642 u64 64) u128 128),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1836 4),(R (R Z5025 u15 15) u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2645,(R Z5696 u126 126),Z2645,Z2645⟩,⟨Z3428,(R (R Z6446 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,Z6758,(R u65 Z34 65)⟩,⟨Z1099,(R Z4550 u103 103),Z1099,Z1099⟩,⟨(R u57 Z2089 57),(R Z5196 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2762 53),Z5846,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z3898 u15 15) u79 79),Z7074,(R Z254 u14 14)⟩,⟨Z1349,Z4708,Z1349,Z1349⟩,⟨Z2273,(R (R Z5376 u90 90) u106 106),Z2273,Z2273⟩,⟨(R u121 Z2944 121),Z6092,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4134 u86 86) u93 93),Z7432,(R Z541 u79 79)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z4963 u15 15) u79 79),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2459,(R (R Z5543 u93 93) u106 106),Z2459,Z2459⟩,⟨(R Z3233 u64 64),Z6321,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4334,Z7721,(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),(R (R Z5041 u15 15) u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2677,(R Z5724 u103 103),Z2677,Z2677⟩,⟨Z3495,(R (R Z6491 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,Z6836,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1160,(R Z4579 u106 106),Z1160,Z1160⟩,⟨(R u46 Z2149 46),Z5251,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u53 Z2822 53),(R Z5868 u126 126),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4060 u15 15) u79 79) u90 90),(R (R Z7172 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1387,(R (R (R Z4912 u15 15) u79 79) u86 86),Z1387,Z1387⟩,⟨(R u46 Z2304 46),(R (R Z5413 u90 90) u126 126),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u57 Z3000 57),Z6169,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4190 u90 90),Z7493,(R u68 Z577 68)⟩,⟨Z1735,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1735,Z1735⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5576 u93 93),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3327,Z6354,Z3327,Z3327⟩⟩,⟨⟨Z935,(R Z4374 u93 93),(R (R Z7816 u64 64) u128 128),Z935⟩,⟨Z1954,(R (R Z5057 u86 86) u90 90),Z1954,Z1954⟩,⟨Z2703,(R Z5768 u106 106),Z2703,Z2703⟩,⟨Z3548,(R (R Z6532 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3828,Z6934,(R u68 Z161 68)⟩,⟨Z1192,Z4624,Z1192,Z1192⟩,⟨Z2219,(R Z5283 u126 126),Z2219,Z2219⟩,⟨Z2897,Z5978,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4086 u15 15) u79 79),Z7232,(R u68 Z379 68)⟩,⟨(R Z1420 u32 32),(R (R Z4929 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2359 46),(R Z5460 u103 103),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 Z3038 121),Z6210,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4246 u126 126),(R (R Z7577 u64 64) u128 128),(R u78 Z634 78)⟩,⟨Z1789,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1789,Z1789⟩,⟨Z2598,(R Z5669 u106 106),Z2598,Z2598⟩,⟨Z3380,Z6401,Z3380,Z3380⟩⟩,⟨⟨Z970,(R Z4473 u106 106),Z970,Z970⟩,⟨Z1990,(R (R (R Z5113 u86 86) u93 93) u126 126),Z1990,Z1990⟩,⟨(R u53 Z2724 53),(R Z5785 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3594,Z6642,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R (R Z6708 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R Z4520 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2071,(R Z5171 u86 86),Z2071,Z2071⟩,⟨(R u117 Z2749 117),Z5827,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,(R (R Z7030 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u121 Z1277 121),(R Z4688 u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,(R (R Z5352 u90 90) u103 103),Z2246,Z2246⟩,⟨(R u121 Z2931 121),Z6042,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4111 u15 15) u79 79),Z7347,(R Z462 u14 14)⟩,⟨(R u96 Z1584 96),(R (R (R (R Z4950 u15 15) u79 79) u90 90) u126 126),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2433,Z5505,Z2433,Z2433⟩,⟨(R Z3103 u128 128),Z6285,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4303 u90 90),(R (R Z7666 u64 64) u128 128),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1851 68),(R (R Z5029 u15 15) u79 79),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2660,Z5701,Z2660,Z2660⟩,⟨Z3445,Z6457,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3743,Z6780,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1132,(R Z4562 u106 106),Z1132,Z1132⟩,⟨(R u121 Z2123 121),(R (R Z5206 u90 90) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2785 117),(R Z5855 u126 126),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z291,(R Z3934 u106 106),Z7088,Z291⟩,⟨Z1364,(R Z4722 u126 126),Z1364,Z1364⟩,⟨Z2278,(R (R (R Z5380 u90 90) u106 106) u126 126),Z2278,Z2278⟩,⟨(R u57 Z2948 57),Z6110,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z546,(R (R Z4150 u86 86) u106 106),Z7439,Z546⟩,⟨Z1659,(R (R (R (R Z4968 u15 15) u79 79) u93 93) u103 103),Z1659,Z1659⟩,⟨(R u46 Z2467 46),(R (R (R Z5549 u93 93) u106 106) u126 126),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3256,Z6330,Z3256,Z3256⟩⟩,⟨⟨Z864,Z4344,(R (R Z7731 u64 64) u128 128),Z864⟩,⟨(R u117 Z1917 117),(R (R (R Z5045 u15 15) u79 79) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2684,(R Z5732 u103 103),Z2684,Z2684⟩,⟨Z3505,Z6505,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3797,(R (R Z6862 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1172,(R (R Z4583 u106 106) u126 126),Z1172,Z1172⟩,⟨Z2160,(R (R Z5258 u103 103) u106 106),Z2160,Z2160⟩,⟨(R u117 Z2843 117),Z5898,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4066 u15 15) u79 79) u93 93),Z7191,(R u4 Z351 4)⟩,⟨Z1391,(R (R (R Z4916 u15 15) u79 79) u86 86),Z1391,Z1391⟩,⟨Z2336,(R (R Z5429 u93 93) u126 126),Z2336,Z2336⟩,⟨(R u57 Z3010 57),Z6181,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4210 u103 103),(R (R Z7511 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1750,(R (R Z4997 u15 15) u79 79),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5586 u93 93) u126 126),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3341,Z6368,Z3341,Z3341⟩⟩,⟨⟨Z948,(R (R Z4382 u93 93) u106 106),Z7830,Z948⟩,⟨Z1966,(R (R Z5063 u86 86) u106 106),Z1966,Z1966⟩,⟨Z2707,(R Z5773 u106 106),Z2707,Z2707⟩,⟨Z3566,(R (R Z6597 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3833,Z6946,(R u68 Z165 68)⟩,⟨Z1205,(R Z4641 u126 126),Z1205,Z1205⟩,⟨Z2224,Z5294,Z2224,Z2224⟩,⟨(R Z2906 u128 128),Z5993,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4092 u15 15) u79 79),Z7246,(R u1 Z392 1)⟩,⟨Z1429,(R (R Z4933 u15 15) u79 79),Z1429,Z1429⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z5472 u106 106),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3052,Z6224,Z3052,Z3052⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4252,Z7599,(R u94 (R u78 Z681 78) 94)⟩,⟨(R Z1814 u103 103),(R (R (R Z5013 u15 15) u79 79) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2602,Z5679,Z2602,Z2602⟩,⟨Z3386,Z6414,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z980 4),Z4482,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2002,(R (R Z5136 u86 86) u126 126),Z2002,Z2002⟩,⟨(R u53 Z2731 53),Z5790,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3613,(R (R Z6649 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z6666,(R u1 Z5 1)⟩,⟨(R u4 Z989 4),Z4496,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2036,(R (R Z5150 u86 86) u106 106),Z2036,Z2036⟩,⟨(R u117 Z2737 117),Z5801,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3841,Z6976,(R u68 Z170 68)⟩,⟨(R u96 Z1216 96),Z4652,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2234,(R Z5305 u126 126),Z2234,Z2234⟩,⟨(R Z2911 u128 128),Z6009,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4098 u15 15) u79 79),Z7266,(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R (R (R (R Z4938 u15 15) u79 79) u90 90) u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2403,Z5483,Z2403,Z2403⟩,⟨Z3086,Z6233,Z3086,Z3086⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4267 u90 90),(R (R Z7617 u64 64) u128 128),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u4 Z1822 4),(R (R (R Z5018 u15 15) u79 79) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2610,Z5686,Z2610,Z2610⟩,⟨Z3417,Z6424,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z6725,(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R Z4536 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2078 u103 103),(R Z5179 u86 86),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2755 53),(R Z5837 u126 126),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3880,Z7047,(R u65 Z214 65)⟩,⟨(R Z1311 u30 30),Z4696,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2256,(R (R Z5361 u90 90) u126 126),Z2256,Z2256⟩,⟨(R u121 Z2936 121),Z6057,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4116 u15 15) u79 79) u126 126),Z7415,(R Z515 u15 15)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5525 u93 93),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6298,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4322,(R (R Z7686 u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R u68 Z1860 68),(R (R (R Z5034 u15 15) u79 79) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2666,(R (R Z5712 u103 103) u106 106),Z2666,Z2666⟩,⟨Z3472,Z6473,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3775,(R (R Z6792 u64 64) u128 128),Z88⟩,⟨Z1146,(R Z4568 u106 106),Z1146,Z1146⟩,⟨Z2138,Z5221,Z2138,Z2138⟩,⟨(R u53 Z2809 53),Z5861,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z330 u103 103),(R (R (R Z4050 u15 15) u79 79) u86 86),(R (R Z7127 u64 64) u128 128),(R Z330 u103 103)⟩,⟨Z1373,(R (R (R Z4904 u15 15) u79 79) u86 86),Z1373,Z1373⟩,⟨(R Z2291 u106 106),(R Z5389 u90 90),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2953 57),Z6142,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4166 u86 86),Z7462,(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),(R (R (R Z4973 u15 15) u79 79) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,(R (R Z5564 u93 93) u126 126),Z2487,Z2487⟩,⟨(R Z3261 u128 128),Z6342,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z888,Z4358,(R (R Z7795 u64 64) u128 128),Z888⟩,⟨(R u46 Z1935 46),(R (R Z5050 u15 15) u79 79),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2694,(R (R Z5745 u103 103) u126 126),Z2694,Z2694⟩,⟨Z3536,Z6521,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3805,Z6898,(R u4 Z152 4)⟩,⟨Z1178,Z4600,Z1178,Z1178⟩,⟨Z2204,(R Z5267 u103 103),Z2204,Z2204⟩,⟨(R Z2880 u64 64),Z5961,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4078 u15 15) u79 79) u103 103),(R (R Z7201 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1398,(R (R (R Z4921 u15 15) u79 79) u90 90),Z1398,Z1398⟩,⟨Z2347,Z5451,Z2347,Z2347⟩,⟨(R u57 Z3015 57),Z6188,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z595,Z4228,(R (R Z7545 u64 64) u128 128),Z595⟩,⟨(R Z1764 u106 106),(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5661 u103 103) u126 126),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,Z6382,Z3357,Z3357⟩⟩,⟨⟨Z958,(R Z4400 u93 93),(R (R Z7842 u64 64) u128 128),Z958⟩,⟨(R Z1974 u110 110),(R (R (R Z5086 u86 86) u90 90) u126 126),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2715,(R Z5778 u106 106),Z2715,Z2715⟩,⟨Z3581,Z6621,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R (R Z6672 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R Z4506 u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2044,(R Z5158 u86 86),Z2044,Z2044⟩,⟨(R u117 Z2741 117),(R Z5816 u126 126),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3860,(R (R Z6991 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),Z4674,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2238,(R Z5312 u126 126),Z2238,Z2238⟩,⟨(R u57 Z2921 57),(R (R Z6025 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4104 u15 15) u79 79),(R (R Z7282 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1473,(R (R (R Z4943 u15 15) u79 79) u90 90),Z1473,Z1473⟩,⟨Z2409,Z5493,Z2409,Z2409⟩,⟨Z3093,Z6245,Z3093,Z3093⟩⟩,⟨⟨Z758,(R (R Z4275 u90 90) u106 106),(R (R Z7632 u64 64) u128 128),Z758⟩,⟨(R u4 Z1831 4),(R (R Z5022 u15 15) u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,Z5693,Z2634,Z2634⟩,⟨Z3424,Z6440,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,Z6740,(R u65 Z31 65)⟩,⟨Z1077,(R Z4544 u103 103),Z1077,Z1077⟩,⟨Z2082,(R (R Z5188 u86 86) u126 126),Z2082,Z2082⟩,⟨(R u53 Z2759 53),Z5842,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z3884,(R (R Z7067 u64 64) u128 128),Z228⟩,⟨Z1344,(R Z4703 u126 126),Z1344,Z1344⟩,⟨Z2266,(R (R Z5372 u90 90) u103 103),Z2266,Z2266⟩,⟨(R u121 Z2941 121),Z6081,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z529,(R Z4122 u86 86),Z7423,Z529⟩,⟨(R u96 Z1638 96),(R (R Z4960 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u46 Z2455 46),(R (R Z5535 u93 93) u103 103),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6306,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4329 u106 106),Z7706,(R u65 Z840 65)⟩,⟨Z1871,(R (R Z5038 u15 15) u79 79),Z1871,Z1871⟩,⟨Z2672,(R Z5718 u103 103),Z2672,Z2672⟩,⟨Z3489,Z6486,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3783,(R (R Z6828 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1156,(R Z4574 u106 106),Z1156,Z1156⟩,⟨Z2145,(R Z5234 u93 93),Z2145,Z2145⟩,⟨(R u53 Z2819 53),Z5865,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4056 u15 15) u79 79),(R (R Z7157 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1379,(R (R (R Z4909 u15 15) u79 79) u86 86),Z1379,Z1379⟩,⟨Z2295,(R (R Z5401 u90 90) u126 126),Z2295,Z2295⟩,⟨(R u121 Z2974 121),Z6162,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4184 u86 86) u126 126),(R (R Z7482 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1726,(R (R (R (R Z4977 u15 15) u79 79) u93 93) u126 126),Z1726,Z1726⟩,⟨(R Z2502 u110 110),(R Z5571 u93 93),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3321,Z6349,Z3321,Z3321⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4366,(R (R Z7802 u64 64) u128 128),(R (R Z915 u86 86) u90 90)⟩,⟨(R u46 Z1944 46),(R (R (R Z5054 u15 15) u79 79) u126 126),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨Z2699,(R Z5762 u106 106),Z2699,Z2699⟩,⟨Z3545,Z6526,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R (R Z6916 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1182,(R Z4616 u126 126),Z1182,Z1182⟩,⟨Z2215,(R Z5272 u106 106),Z2215,Z2215⟩,⟨Z2891,Z5973,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4083 u15 15) u79 79) u106 106),Z7221,(R u68 Z373 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z4926 u15 15) u79 79) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2353 46),(R Z5457 u103 103),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u121 Z3029 121),Z6205,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4236,(R (R Z7566 u64 64) u128 128),(R (R Z620 u14 14) u15 15)⟩,⟨Z1776,(R (R (R Z5006 u15 15) u79 79) u103 103),Z1776,Z1776⟩,⟨Z2581,(R Z5666 u106 106),Z2581,Z2581⟩,⟨Z3375,(R (R Z6397 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z967,(R Z4418 u93 93),Z967,Z967⟩,⟨Z1982,(R (R Z5100 u86 86) u126 126),Z1982,Z1982⟩,⟨(R u53 Z2721 53),(R Z5782 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3589,Z6630,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R (R Z6685 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),Z4510,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2067,(R Z5167 u86 86),Z2067,Z2067⟩,⟨(R u117 Z2745 117),(R Z5821 u126 126),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3868,(R (R Z7021 u64 64) u128 128),(R u1 Z181 1)⟩,⟨(R u57 Z1242 57),Z4683,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R (R (R Z5330 u90 90) u93 93) u106 106),Z2242,Z2242⟩,⟨(R u57 Z2928 57),Z6036,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4108 u15 15) u79 79),(R (R Z7306 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1568,(R (R (R Z4947 u15 15) u79 79) u90 90),Z1568,Z1568⟩,⟨Z2418,Z5499,Z2418,Z2418⟩,⟨(R Z3100 u128 128),Z6261,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4294 u90 90),Z7658,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1837 4),(R (R Z5026 u15 15) u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,Z5698,Z2649,Z2649⟩,⟨Z3430,(R (R Z6448 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3730,(R (R Z6763 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1100 u30 30),(R Z4554 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2095 57),(R (R Z5197 u90 90) u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2763 53),(R Z5848 u126 126),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3906,Z7076,(R u78 Z263 78)⟩,⟨Z1355,(R Z4716 u126 126),Z1355,Z1355⟩,⟨Z2274,(R (R Z5377 u90 90) u106 106),Z2274,Z2274⟩,⟨(R u121 Z2945 121),Z6094,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z543,(R Z4142 u86 86),(R (R Z7433 u64 64) u128 128),Z543⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z4964 u15 15) u79 79) u126 126),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2461,(R (R Z5544 u93 93) u106 106),Z2461,Z2461⟩,⟨(R Z3234 u64 64),Z6322,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4336,(R (R Z7722 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),(R (R Z5042 u15 15) u79 79),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2678,(R Z5725 u103 103),Z2678,Z2678⟩,⟨Z3498,(R (R Z6492 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R (R Z6838 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,(R Z4580 u106 106),Z1161,Z1161⟩,⟨Z2151,Z5252,Z2151,Z2151⟩,⟨(R u117 Z2833 117),(R Z5869 u126 126),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4061 u15 15) u79 79),Z7181,(R u4 Z345 4)⟩,⟨Z1388,(R (R (R Z4913 u15 15) u79 79) u86 86),Z1388,Z1388⟩,⟨Z2313,(R Z5414 u90 90),Z2313,Z2313⟩,⟨(R u57 Z3001 57),Z6173,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4196,Z7494,(R u68 Z580 68)⟩,⟨Z1736,(R (R Z4993 u15 15) u79 79),Z1736,Z1736⟩,⟨Z2507,(R (R Z5582 u93 93) u126 126),Z2507,Z2507⟩,⟨Z3331,Z6357,Z3331,Z3331⟩⟩,⟨⟨Z938,(R (R Z4377 u93 93) u103 103),(R (R Z7817 u64 64) u128 128),Z938⟩,⟨Z1957,(R Z5058 u86 86),Z1957,Z1957⟩,⟨Z2704,(R Z5769 u106 106),Z2704,Z2704⟩,⟨Z3550,Z6573,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3829,Z6940,(R u68 Z162 68)⟩,⟨Z1195,Z4626,Z1195,Z1195⟩,⟨Z2220,Z5285,Z2220,Z2220⟩,⟨Z2898,Z5981,Z2898,Z2898⟩⟩,⟨⟨Z384,(R (R Z4088 u15 15) u79 79),(R (R Z7237 u64 64) u128 128),Z384⟩,⟨(R u96 Z1425 96),(R (R Z4930 u15 15) u79 79),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u46 Z2360 46),(R (R Z5462 u103 103) u126 126),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u121 Z3039 121),Z6213,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4248 u126 126),Z7582,(R (R Z651 u79 79) u93 93)⟩,⟨Z1799,(R (R (R (R Z5010 u15 15) u79 79) u103 103) u126 126),Z1799,Z1799⟩,⟨Z2599,(R (R Z5670 u106 106) u126 126),Z2599,Z2599⟩,⟨Z3382,Z6402,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z973 4),(R Z4474 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1995,(R (R Z5114 u86 86) u93 93),Z1995,Z1995⟩,⟨(R u53 Z2725 53),(R Z5787 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3596,Z6644,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R (R Z6709 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1018,(R Z4524 u103 103),Z1018,Z1018⟩,⟨Z2072,(R Z5173 u86 86),Z2072,Z2072⟩,⟨(R u117 Z2750 117),(R Z5830 u126 126),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3876,(R (R Z7035 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z4689,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2247,(R Z5354 u90 90),Z2247,Z2247⟩,⟨(R u121 Z2932 121),Z6045,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4112 u15 15) u79 79),(R (R Z7376 u64 64) u128 128),(R Z466 u14 14)⟩,⟨(R u96 Z1586 96),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2439,Z5507,Z2439,Z2439⟩,⟨(R Z3104 u128 128),(R (R Z6289 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4308 u90 90) u126 126),(R (R Z7672 u64 64) u128 128),(R u78 Z797 78)⟩,⟨(R u68 Z1853 68),(R (R Z5030 u15 15) u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2661,Z5702,Z2661,Z2661⟩,⟨Z3446,Z6462,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3749,Z6781,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1134,(R Z4563 u106 106),Z1134,Z1134⟩,⟨(R u121 Z2126 121),(R Z5207 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2805 u86 86) u126 126),Z5856,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3935 u106 106),(R (R Z7094 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1365,(R Z4724 u126 126),Z1365,Z1365⟩,⟨Z2285,(R Z5382 u90 90),Z2285,Z2285⟩,⟨(R u57 Z2949 57),Z6122,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4152 u86 86) u106 106),Z7441,(R u4 Z548 4)⟩,⟨(R u1 Z1663 1),(R (R (R (R Z4969 u15 15) u79 79) u93 93) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2469 46),(R (R Z5550 u93 93) u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3257,Z6337,Z3257,Z3257⟩⟩,⟨⟨Z877,Z4346,Z7777,Z877⟩,⟨(R Z1919 u103 103),(R (R Z5046 u15 15) u79 79),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2688,(R (R Z5736 u103 103) u126 126),Z2688,Z2688⟩,⟨Z3527,Z6506,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3799,(R (R Z6868 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1174,(R (R Z4584 u106 106) u126 126),Z1174,Z1174⟩,⟨Z2189,(R Z5261 u103 103),Z2189,Z2189⟩,⟨(R u117 Z2845 117),Z5910,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4068 u15 15) u79 79) u93 93),Z7194,(R u4 Z352 4)⟩,⟨Z1392,(R (R (R Z4917 u15 15) u79 79) u86 86),Z1392,Z1392⟩,⟨(R Z2342 u110 110),(R Z5443 u103 103),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3011 57),Z6182,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4212 u103 103),Z7516,(R u68 Z587 68)⟩,⟨(R Z1760 u106 106),(R (R Z4998 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5655 u103 103),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3351,Z6369,Z3351,Z3351⟩⟩,⟨⟨Z950,(R Z4385 u93 93),(R (R Z7831 u64 64) u128 128),Z950⟩,⟨Z1969,(R Z5066 u86 86),Z1969,Z1969⟩,⟨Z2709,(R Z5774 u106 106),Z2709,Z2709⟩,⟨Z3568,(R (R Z6598 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3835,Z6957,(R u68 Z166 68)⟩,⟨(R Z1207 u32 32),(R Z4642 u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2225,(R Z5296 u126 126),Z2225,Z2225⟩,⟨(R Z2907 u128 128),Z5997,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4094 u15 15) u79 79),(R (R Z7247 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u96 Z1438 96),(R (R Z4934 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u46 (R Z2371 u14 14) 46),Z5474,(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨Z3072,Z6225,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z683 78),(R Z4254 u90 90),(R (R Z7604 u64 64) u128 128),(R u78 Z683 78)⟩,⟨Z1815,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1815,Z1815⟩,⟨Z2606,Z5680,Z2606,Z2606⟩,⟨Z3388,Z6416,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z982 4),Z4486,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2003,(R (R Z5141 u86 86) u103 103),Z2003,Z2003⟩,⟨(R u53 Z2732 53),(R Z5794 u126 126),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3620,(R (R Z6650 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R (R Z6669 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z4500,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2038,(R (R Z5152 u86 86) u106 106),Z2038,Z2038⟩,⟨(R u117 Z2738 117),Z5802,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3854,Z6980,(R u68 Z171 68)⟩,⟨(R u96 Z1217 96),Z4656,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2235,Z5306,Z2235,Z2235⟩,⟨(R u57 Z2914 57),Z6020,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4101 u15 15) u79 79),Z7272,(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z4940 u15 15) u79 79) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,(R Z5486 u126 126),Z2404,Z2404⟩,⟨Z3087,Z6234,Z3087,Z3087⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R Z4269 u90 90) u103 103),(R (R Z7622 u64 64) u128 128),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u4 Z1825 4),(R (R (R (R Z5019 u15 15) u79 79) u106 106) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,Z5687,Z2611,Z2611⟩,⟨Z3418,Z6429,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R (R Z6730 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z4538 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2079 u103 103),(R Z5182 u86 86),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2756 53),Z5838,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3881,Z7048,(R u65 Z218 65)⟩,⟨(R Z1313 u30 30),Z4698,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2259,(R Z5362 u90 90),Z2259,Z2259⟩,⟨(R u121 Z2937 121),Z6069,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z517,(R (R Z4117 u15 15) u79 79),Z7417,Z517⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z4957 u15 15) u79 79),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z5530 u93 93) u126 126),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6301,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4325 u103 103),(R (R Z7687 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u68 Z1862 68),(R (R Z5035 u15 15) u79 79),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2667,(R (R Z5713 u103 103) u106 106),Z2667,Z2667⟩,⟨Z3473,Z6474,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3776,Z6798,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,(R Z4570 u106 106),Z1151,Z1151⟩,⟨Z2140,(R (R Z5225 u93 93) u106 106),Z2140,Z2140⟩,⟨(R u53 Z2810 53),(R Z5862 u126 126),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z4052 u15 15) u79 79) u86 86),Z7145,(R (R Z332 u79 79) u103 103)⟩,⟨Z1375,(R (R (R (R Z4905 u15 15) u79 79) u86 86) u90 90),Z1375,Z1375⟩,⟨(R Z2292 u106 106),(R Z5390 u90 90),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2954 57),Z6150,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4174 u86 86),(R (R Z7467 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u65 Z1700 65),(R (R (R Z4974 u15 15) u79 79) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R Z5567 u93 93),Z2489,Z2489⟩,⟨Z3263,(R (R Z6345 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4362 u126 126),(R (R Z7796 u64 64) u128 128),(R (R Z911 u86 86) u90 90)⟩,⟨Z1937,(R (R Z5051 u15 15) u79 79),Z1937,Z1937⟩,⟨Z2696,(R (R Z5752 u103 103) u126 126),Z2696,Z2696⟩,⟨Z3538,Z6522,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3806,Z6899,(R u4 Z153 4)⟩,⟨Z1179,Z4604,Z1179,Z1179⟩,⟨Z2207,(R Z5269 u106 106),Z2207,Z2207⟩,⟨(R Z2881 u64 64),Z5965,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4080 u15 15) u79 79) u103 103),Z7204,(R u68 Z367 68)⟩,⟨Z1403,(R (R Z4922 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u46 Z2349 46),(R Z5452 u126 126),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z3026 121),Z6189,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z599,Z4230,(R (R Z7551 u64 64) u128 128),Z599⟩,⟨Z1765,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1765,Z1765⟩,⟨Z2560,(R Z5663 u106 106),Z2560,Z2560⟩,⟨Z3359,Z6390,Z3359,Z3359⟩⟩,⟨⟨Z961,(R Z4402 u93 93),(R (R Z7847 u64 64) u128 128),Z961⟩,⟨(R Z1975 u110 110),(R (R Z5087 u86 86) u90 90),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2716,(R Z5779 u106 106),Z2716,Z2716⟩,⟨Z3583,(R (R Z6625 u64 64) u128 128),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,Z6678,(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R Z4507 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2047,(R Z5160 u86 86),Z2047,Z2047⟩,⟨(R u117 Z2742 117),Z5817,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z175,Z3861,Z7007,Z175⟩,⟨(R Z1231 u86 86),Z4676,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2239,(R Z5320 u90 90),Z2239,Z2239⟩,⟨(R u57 Z2922 57),(R (R Z6026 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4105 u15 15) u79 79),(R (R Z7286 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1553,(R (R (R Z4944 u15 15) u79 79) u90 90),Z1553,Z1553⟩,⟨Z2412,Z5496,Z2412,Z2412⟩,⟨Z3094,Z6249,Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4277 u90 90),Z7640,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1833 4),(R (R Z5023 u15 15) u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,Z5694,Z2635,Z2635⟩,⟨Z3425,Z6441,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,Z6745,(R u65 Z32 65)⟩,⟨Z1088,(R (R Z4548 u103 103) u126 126),Z1088,Z1088⟩,⟨Z2083,(R Z5189 u86 86),Z2083,Z2083⟩,⟨(R u53 Z2760 53),Z5843,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3885,Z7069,(R Z249 u14 14)⟩,⟨Z1346,(R Z4704 u126 126),Z1346,Z1346⟩,⟨Z2267,(R (R Z5373 u90 90) u106 106),Z2267,Z2267⟩,⟨(R u121 Z2942 121),Z6082,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z535,(R (R Z4126 u86 86) u90 90),Z7428,Z535⟩,⟨(R u96 Z1640 96),(R (R Z4961 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u46 Z2456 46),(R (R Z5536 u93 93) u103 103),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3211,Z6317,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z843 65),(R Z4330 u106 106),Z7715,(R u65 Z843 65)⟩,⟨(R u53 Z1874 53),(R (R Z5039 u15 15) u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2674,(R Z5719 u103 103),Z2674,Z2674⟩,⟨Z3491,(R (R Z6489 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,Z6831,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1157,(R Z4576 u106 106),Z1157,Z1157⟩,⟨(R u46 Z2147 46),(R Z5247 u103 103),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u53 Z2820 53),(R Z5866 u126 126),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4057 u15 15) u79 79) u90 90),(R (R Z7162 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1381,(R (R (R (R Z4910 u15 15) u79 79) u86 86) u103 103),Z1381,Z1381⟩,⟨(R u46 Z2299 46),(R (R Z5406 u90 90) u126 126),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R Z6165 u64 64) u128 128),(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4185 u86 86),(R (R Z7487 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1729,(R (R (R Z4978 u15 15) u79 79) u93 93),Z1729,Z1729⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5573 u93 93),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3323,Z6350,Z3323,Z3323⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4367,(R (R Z7807 u64 64) u128 128),(R (R Z916 u86 86) u90 90)⟩,⟨Z1947,(R (R Z5055 u15 15) u79 79),Z1947,Z1947⟩,⟨Z2700,(R Z5764 u106 106),Z2700,Z2700⟩,⟨Z3546,(R (R Z6529 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3826,(R (R Z6931 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1186,Z4618,Z1186,Z1186⟩,⟨Z2216,(R Z5273 u106 106),Z2216,Z2216⟩,⟨Z2892,Z5974,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R (R Z7226 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1418,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1418,Z1418⟩,⟨(R u46 Z2354 46),(R Z5458 u103 103),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 Z3036 121),Z6206,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4240,Z7567,(R (R Z621 u14 14) u15 15)⟩,⟨Z1782,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1782,Z1782⟩,⟨Z2582,(R Z5667 u106 106),Z2582,Z2582⟩,⟨Z3376,(R (R Z6398 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z968,(R Z4470 u103 103),Z968,Z968⟩,⟨Z1984,(R Z5101 u86 86),Z1984,Z1984⟩,⟨(R u53 Z2722 53),(R Z5783 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3591,Z6633,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R (R Z6686 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R Z4513 u103 103) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2068,(R Z5168 u86 86),Z2068,Z2068⟩,⟨(R u117 Z2747 117),Z5822,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3873,Z7024,(R u1 Z182 1)⟩,⟨(R u57 Z1248 57),Z4684,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R (R Z5336 u90 90) u93 93),Z2243,Z2243⟩,⟨(R u57 Z2929 57),Z6037,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,(R (R Z4109 u15 15) u79 79),(R (R Z7319 u64 64) u128 128),Z436⟩,⟨Z1571,(R (R (R Z4948 u15 15) u79 79) u90 90),Z1571,Z1571⟩,⟨Z2428,Z5500,Z2428,Z2428⟩,⟨(R Z3101 u128 128),Z6266,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4298 u90 90),(R (R Z7659 u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1838 4),(R (R (R Z5027 u15 15) u79 79) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,Z5699,Z2658,Z2658⟩,⟨Z3441,Z6449,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,Z6773,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1101 u30 30),(R Z4556 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2099 57),(R (R Z5198 u90 90) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2780 117),Z5849,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z3910 u90 90),Z7077,(R u78 Z269 78)⟩,⟨Z1358,Z4717,Z1358,Z1358⟩,⟨Z2275,(R (R Z5378 u90 90) u106 106),Z2275,Z2275⟩,⟨Z2946,(R (R Z6098 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4146 u86 86) u103 103),Z7436,(R Z544 u79 79)⟩,⟨(R u96 Z1649 96),(R (R Z4965 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2463,(R (R Z5545 u93 93) u106 106),Z2463,Z2463⟩,⟨(R Z3235 u64 64),Z6326,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4338,(R (R Z7726 u64 64) u128 128),(R u65 Z854 65)⟩,⟨(R u117 Z1907 117),(R (R Z5043 u15 15) u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2680,(R (R Z5730 u103 103) u126 126),Z2680,Z2680⟩,⟨Z3501,Z6498,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3793,Z6857,(R u4 Z144 4)⟩,⟨Z1165,(R (R Z4581 u106 106) u126 126),Z1165,Z1165⟩,⟨(R u46 Z2154 46),(R Z5256 u126 126),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u117 Z2834 117),(R Z5871 u126 126),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4062 u15 15) u79 79),Z7182,(R u4 Z346 4)⟩,⟨Z1389,(R (R (R Z4914 u15 15) u79 79) u86 86),Z1389,Z1389⟩,⟨Z2321,(R (R Z5417 u90 90) u126 126),Z2321,Z2321⟩,⟨(R u57 Z3002 57),Z6174,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4198 u93 93),Z7495,(R u68 Z581 68)⟩,⟨Z1741,(R (R Z4994 u15 15) u79 79),Z1741,Z1741⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5583 u93 93),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3335,Z6358,Z3335,Z3335⟩⟩,⟨⟨Z940,(R (R Z4378 u93 93) u103 103),(R (R Z7822 u64 64) u128 128),Z940⟩,⟨Z1962,(R (R Z5059 u86 86) u93 93),Z1962,Z1962⟩,⟨Z2705,(R Z5770 u106 106),Z2705,Z2705⟩,⟨Z3563,Z6581,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,Z6943,(R u68 Z163 68)⟩,⟨Z1198,Z4628,Z1198,Z1198⟩,⟨Z2221,(R Z5290 u126 126),Z2221,Z2221⟩,⟨Z2901,Z5982,Z2901,Z2901⟩⟩,⟨⟨Z387,(R (R Z4089 u15 15) u79 79),Z7241,Z387⟩,⟨(R u96 Z1426 96),(R (R Z4931 u15 15) u79 79),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u46 Z2362 46),(R Z5466 u106 106),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 Z3040 121),Z6214,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4249,Z7586,(R u78 Z679 78)⟩,⟨Z1805,(R (R (R Z5011 u15 15) u79 79) u103 103),Z1805,Z1805⟩,⟨Z2600,Z5675,Z2600,Z2600⟩,⟨Z3384,Z6405,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z976 4),(R Z4476 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1998,(R (R Z5128 u86 86) u106 106),Z1998,Z1998⟩,⟨(R u53 Z2726 53),(R (R Z5788 u106 106) u126 126),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3609,Z6645,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R (R Z6710 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1023,(R Z4530 u103 103),Z1023,Z1023⟩,⟨Z2073,(R Z5174 u86 86),Z2073,Z2073⟩,⟨(R u117 Z2751 117),(R Z5833 u126 126),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3877,(R (R Z7036 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1291,Z4690,Z1291,Z1291⟩,⟨Z2248,(R Z5355 u90 90),Z2248,Z2248⟩,⟨(R u121 Z2933 121),Z6052,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z4113 u15 15) u79 79) u126 126),(R (R Z7387 u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1588 96),(R (R (R Z4952 u15 15) u79 79) u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2448 u103 103),(R Z5508 u126 126),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3105,Z6293,Z3105,Z3105⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4310 u90 90),Z7676,(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1854 68),(R (R Z5031 u15 15) u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2662,(R Z5705 u126 126),Z2662,Z2662⟩,⟨Z3469,Z6465,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,Z6782,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z4564 u106 106),Z1135,Z1135⟩,⟨(R u121 Z2128 121),(R Z5211 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2806,(R Z5858 u126 126),Z2806,Z2806⟩⟩,⟨⟨(R Z303 u15 15),Z3942,Z7100,(R Z303 u15 15)⟩,⟨Z1367,Z4726,Z1367,Z1367⟩,⟨Z2287,(R Z5385 u90 90),Z2287,Z2287⟩,⟨(R u57 Z2950 57),Z6126,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4158 u86 86),Z7442,(R u4 Z551 4)⟩,⟨(R u65 Z1689 65),(R (R (R Z4970 u15 15) u79 79) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z5552 u93 93),Z2472,Z2472⟩,⟨(R Z3258 u128 128),Z6338,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z882,Z4350,(R (R Z7781 u64 64) u128 128),Z882⟩,⟨Z1924,(R (R Z5047 u15 15) u79 79),Z1924,Z1924⟩,⟨Z2690,(R Z5737 u103 103),Z2690,Z2690⟩,⟨Z3530,Z6508,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3800,(R (R Z6873 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1175,(R Z4586 u106 106),Z1175,Z1175⟩,⟨Z2194,(R Z5263 u103 103),Z2194,Z2194⟩,⟨(R u117 Z2847 117),Z5918,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4074 u15 15) u79 79),Z7196,(R u4 Z353 4)⟩,⟨Z1393,(R (R (R Z4918 u15 15) u79 79) u86 86),Z1393,Z1393⟩,⟨(R Z2344 u110 110),(R Z5444 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3012 57),Z6184,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4213 u106 106),(R (R Z7521 u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1761,(R (R Z4999 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5657 u103 103),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3352,Z6373,Z3352,Z3352⟩⟩,⟨⟨Z952,(R Z4386 u93 93),(R (R Z7832 u64 64) u128 128),Z952⟩,⟨(R Z1971 u110 110),(R (R Z5071 u86 86) u126 126),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2710,(R Z5775 u106 106),Z2710,Z2710⟩,⟨Z3574,(R (R Z6600 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3837,(R (R Z6958 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1208 u32 32),(R Z4643 u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2228,Z5297,Z2228,Z2228⟩,⟨Z2908,Z6001,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4095 u15 15) u79 79),Z7259,(R u1 Z396 1)⟩,⟨(R u96 Z1439 96),(R (R (R Z4935 u15 15) u79 79) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z5476,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R Z3073 u64 64),Z6226,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z4258 u90 90) u93 93),Z7605,(R u94 (R u78 Z684 78) 94)⟩,⟨(R Z1816 u103 103),(R (R (R Z5015 u15 15) u79 79) u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2607,Z5681,Z2607,Z2607⟩,⟨Z3412,Z6417,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z984 4),Z4488,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2030,(R (R (R Z5146 u86 86) u103 103) u126 126),Z2030,Z2030⟩,⟨(R u53 Z2734 53),Z5795,(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3633,(R (R Z6652 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3647,(R (R Z6670 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),Z4502,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2039,(R (R Z5153 u86 86) u106 106),Z2039,Z2039⟩,⟨(R u117 Z2739 117),(R Z5805 u126 126),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3858,(R (R Z6981 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1218,(R Z4668 u126 126),Z1218,Z1218⟩,⟨Z2236,Z5309,Z2236,Z2236⟩,⟨(R u57 Z2918 57),Z6021,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4102 u15 15) u79 79),Z7273,(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R (R (R (R Z4941 u15 15) u79 79) u90 90) u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2406,Z5487,Z2406,Z2406⟩,⟨Z3088,Z6237,Z3088,Z3088⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z4270 u90 90) u103 103),(R (R Z7626 u64 64) u128 128),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u4 Z1827 4),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,(R Z5691 u126 126),Z2613,Z2613⟩,⟨Z3420,Z6430,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,Z6733,(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R Z4540 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2080 u103 103),(R (R Z5185 u86 86) u126 126),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2757 53),Z5839,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3882,(R (R Z7052 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1341,Z4700,Z1341,Z1341⟩,⟨Z2261,(R (R (R Z5363 u90 90) u103 103) u106 106),Z2261,Z2261⟩,⟨(R u121 Z2938 121),Z6074,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4118 u15 15) u79 79),Z7420,(R Z518 u15 15)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z4958 u15 15) u79 79),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5531 u93 93),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6302,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z811,(R Z4326 u103 103),Z7699,Z811⟩,⟨(R u68 Z1863 68),(R (R Z5036 u15 15) u79 79),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2668,(R (R (R Z5715 u103 103) u106 106) u126 126),Z2668,Z2668⟩,⟨Z3475,Z6482,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,Z6821,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1152,(R Z4571 u106 106),Z1152,Z1152⟩,⟨(R u46 Z2141 46),(R Z5228 u93 93),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u53 Z2817 53),Z5863,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z4053 u15 15) u79 79),Z7146,(R (R Z333 u79 79) u103 103)⟩,⟨Z1377,(R (R (R Z4906 u15 15) u79 79) u86 86),Z1377,Z1377⟩,⟨Z2293,(R (R Z5395 u90 90) u126 126),Z2293,Z2293⟩,⟨(R u57 Z2955 57),Z6158,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4178 u86 86),(R (R Z7473 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1706,(R (R (R Z4975 u15 15) u79 79) u93 93),Z1706,Z1706⟩,⟨Z2498,(R Z5568 u93 93),Z2498,Z2498⟩,⟨Z3317,(R (R Z6346 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z913 u86 86),(R Z4364 u126 126),Z7797,(R Z913 u86 86)⟩,⟨(R u46 Z1939 46),(R (R (R Z5052 u15 15) u79 79) u126 126),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2697,(R Z5756 u106 106),Z2697,Z2697⟩,⟨Z3539,Z6524,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3808,(R (R Z6900 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1180,Z4608,Z1180,Z1180⟩,⟨Z2210,(R Z5270 u106 106),Z2210,Z2210⟩,⟨Z2882,Z5969,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4081 u15 15) u79 79) u106 106),(R (R Z7214 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1409,(R (R (R Z4923 u15 15) u79 79) u93 93),Z1409,Z1409⟩,⟨(R u46 Z2350 46),Z5453,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z3027 121),Z6190,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z618,Z4232,(R (R Z7556 u64 64) u128 128),Z618⟩,⟨Z1770,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1770,Z1770⟩,⟨Z2576,(R Z5664 u106 106),Z2576,Z2576⟩,⟨Z3372,Z6393,Z3372,Z3372⟩⟩,⟨⟨Z964,(R Z4410 u93 93),(R (R Z7852 u64 64) u128 128),Z964⟩,⟨(R Z1976 u110 110),(R (R Z5088 u86 86) u93 93),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2717,(R Z5780 u106 106),Z2717,Z2717⟩,⟨Z3585,(R (R Z6626 u64 64) u128 128),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3682,Z6681,(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R Z4508 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2052,(R (R Z5163 u86 86) u126 126),Z2052,Z2052⟩,⟨(R u117 Z2743 117),Z5818,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3862,(R (R Z7008 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1235,Z4680,Z1235,Z1235⟩,⟨Z2240,(R (R Z5325 u90 90) u126 126),Z2240,Z2240⟩,⟨(R u57 Z2926 57),(R (R Z6028 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4106 u15 15) u79 79),(R (R Z7291 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1564,(R (R (R Z4945 u15 15) u79 79) u90 90),Z1564,Z1564⟩,⟨Z2413,(R Z5497 u126 126),Z2413,Z2413⟩,⟨Z3098,Z6257,Z3098,Z3098⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4290 u90 90),Z7641,(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1834 4),(R (R Z5024 u15 15) u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,Z5695,Z2639,Z2639⟩,⟨Z3427,Z6442,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R (R Z6747 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),(R Z4549 u103 103),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),(R (R Z5192 u86 86) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2761 53),(R Z5845 u126 126),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3886,Z7071,(R Z250 u14 14)⟩,⟨Z1347,Z4706,Z1347,Z1347⟩,⟨Z2268,(R (R Z5375 u90 90) u106 106),Z2268,Z2268⟩,⟨(R u121 Z2943 121),Z6090,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4130 u86 86),Z7431,(R Z540 u79 79)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z4962 u15 15) u79 79),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u46 Z2458 46),(R (R (R Z5540 u93 93) u103 103) u126 126),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R Z3232 u64 64),Z6318,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4333,(R (R Z7717 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),(R (R (R Z5040 u15 15) u79 79) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2675,(R (R Z5723 u103 103) u126 126),Z2675,Z2675⟩,⟨Z3493,(R (R Z6490 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,Z6833,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,(R Z4578 u106 106),Z1158,Z1158⟩,⟨(R u46 Z2148 46),(R Z5248 u106 106),(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u53 Z2821 53),Z5867,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4058 u15 15) u79 79) u90 90),(R (R Z7166 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1384,(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),Z1384,Z1384⟩,⟨(R u46 Z2302 46),(R (R Z5410 u90 90) u126 126),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z2999,(R (R Z6166 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),(R Z4186 u86 86),(R (R Z7488 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1734,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1734,Z1734⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z5575 u93 93) u126 126),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3325,Z6353,Z3325,Z3325⟩⟩,⟨⟨Z917,Z4368,(R (R Z7811 u64 64) u128 128),Z917⟩,⟨Z1951,(R (R (R Z5056 u15 15) u79 79) u126 126),Z1951,Z1951⟩,⟨Z2701,(R (R Z5766 u106 106) u126 126),Z2701,Z2701⟩,⟨Z3547,(R (R Z6530 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3827,Z6933,(R u68 Z160 68)⟩,⟨Z1189,Z4620,Z1189,Z1189⟩,⟨Z2217,(R (R Z5275 u106 106) u126 126),Z2217,Z2217⟩,⟨Z2895,Z5977,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4085 u15 15) u79 79),Z7227,(R u68 Z378 68)⟩,⟨(R Z1419 u32 32),(R (R Z4928 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2356 46),(R Z5459 u103 103),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 Z3037 121),Z6208,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4242,Z7576,(R u78 Z632 78)⟩,⟨Z1787,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1787,Z1787⟩,⟨Z2585,(R Z5668 u106 106),Z2585,Z2585⟩,⟨Z3378,(R (R Z6400 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z969,(R Z4472 u103 103),Z969,Z969⟩,⟨Z1986,(R (R (R Z5105 u86 86) u93 93) u106 106),Z1986,Z1986⟩,⟨(R u53 Z2723 53),(R (R Z5784 u106 106) u126 126),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3593,Z6634,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R (R Z6688 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R (R Z4516 u103 103) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2070,(R (R Z5170 u86 86) u126 126),Z2070,Z2070⟩,⟨(R u117 Z2748 117),(R Z5826 u126 126),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3874,(R (R Z7026 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u121 Z1276 121),(R Z4686 u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,(R (R (R Z5338 u90 90) u93 93) u126 126),Z2245,Z2245⟩,⟨(R u121 Z2930 121),Z6041,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4110 u15 15) u79 79),(R (R Z7342 u64 64) u128 128),(R Z461 u14 14)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R (R Z4949 u15 15) u79 79) u90 90),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2430,Z5502,Z2430,Z2430⟩,⟨Z3102,Z6273,Z3102,Z3102⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4302 u90 90),Z7661,(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1848 68),(R (R Z5028 u15 15) u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2659,(R Z5700 u126 126),Z2659,Z2659⟩,⟨Z3443,Z6450,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R (R Z6778 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R Z4558 u106 106),Z1129,Z1129⟩,⟨(R u121 Z2121 121),(R Z5199 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2782 117),(R Z5852 u126 126),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3914,(R (R Z7081 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1363,Z4718,Z1363,Z1363⟩,⟨Z2276,(R (R Z5379 u90 90) u106 106),Z2276,Z2276⟩,⟨(R u57 Z2947 57),(R (R Z6100 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4148 u86 86) u103 103),Z7438,(R Z545 u79 79)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z4967 u15 15) u79 79) u93 93),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u46 Z2465 46),(R (R Z5547 u93 93) u106 106),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3237,Z6329,Z3237,Z3237⟩⟩,⟨⟨Z859,Z4340,Z7730,Z859⟩,⟨(R u117 Z1914 117),(R (R Z5044 u15 15) u79 79),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2683,(R Z5731 u103 103),Z2683,Z2683⟩,⟨Z3503,Z6501,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3795,Z6861,(R u4 Z145 4)⟩,⟨Z1169,(R (R Z4582 u106 106) u126 126),Z1169,Z1169⟩,⟨(R u46 Z2155 46),Z5257,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u117 Z2836 117),Z5874,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4064 u15 15) u79 79),(R (R Z7187 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1390,(R (R (R Z4915 u15 15) u79 79) u86 86),Z1390,Z1390⟩,⟨Z2334,(R Z5424 u93 93),Z2334,Z2334⟩,⟨(R u57 Z3003 57),Z6177,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4206,(R (R Z7500 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1744,(R (R Z4995 u15 15) u79 79),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5585 u93 93),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,Z6365,Z3337,Z3337⟩⟩,⟨⟨Z941,(R (R Z4380 u93 93) u103 103),(R (R Z7826 u64 64) u128 128),Z941⟩,⟨Z1963,(R Z5061 u86 86),Z1963,Z1963⟩,⟨Z2706,(R (R Z5772 u106 106) u126 126),Z2706,Z2706⟩,⟨Z3564,Z6582,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3832,(R (R Z6945 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z1203 u32 32),Z4638,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,Z5292,Z2222,Z2222⟩,⟨Z2904,Z5985,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4090 u15 15) u79 79),Z7242,(R u1 Z389 1)⟩,⟨(R u96 Z1427 96),(R (R Z4932 u15 15) u79 79),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u46 Z2365 46),(R Z5469 u106 106),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u121 Z3041 121),Z6222,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4250,(R (R Z7587 u64 64) u128 128),(R u78 Z680 78)⟩,⟨(R Z1813 u103 103),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2601,(R Z5678 u126 126),Z2601,Z2601⟩,⟨Z3385,Z6406,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z978 4),Z4480,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2001,(R Z5131 u86 86),Z2001,Z2001⟩,⟨(R u53 Z2729 53),Z5789,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3610,Z6646,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,Z6716,(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),(R Z4532 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2076,(R (R Z5176 u86 86) u126 126),Z2076,Z2076⟩,⟨(R u117 Z2752 117),(R Z5835 u126 126),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3878,Z7038,(R u65 Z212 65)⟩,⟨Z1302,Z4692,Z1302,Z1302⟩,⟨Z2252,(R Z5356 u90 90),Z2252,Z2252⟩,⟨(R u121 Z2934 121),Z6053,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z493,(R (R (R Z4114 u15 15) u79 79) u126 126),(R (R Z7397 u64 64) u128 128),Z493⟩,⟨Z1597,(R (R Z4954 u15 15) u79 79),Z1597,Z1597⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z5521 u93 93) u103 103),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6294,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4314 u93 93),(R (R Z7677 u64 64) u128 128),(R u78 Z799 78)⟩,⟨(R u68 Z1857 68),(R (R Z5032 u15 15) u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2663,(R Z5707 u126 126),Z2663,Z2663⟩,⟨Z3470,Z6466,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3762,Z6785,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1137,(R Z4566 u106 106),Z1137,Z1137⟩,⟨(R Z2131 u106 106),Z5215,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2807 53),Z5859,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3963,(R (R Z7106 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1370,(R Z4730 u126 126),Z1370,Z1370⟩,⟨(R Z2289 u106 106),(R Z5386 u90 90),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2951 57),Z6134,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4162 u86 86),(R (R Z7443 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u65 Z1692 65),(R (R (R Z4971 u15 15) u79 79) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2479 u64 64),(R (R Z5557 u93 93) u126 126),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3259 u128 128),Z6340,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z885,Z4352,(R (R Z7786 u64 64) u128 128),Z885⟩,⟨(R u46 Z1929 46),(R (R Z5048 u15 15) u79 79),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2692,(R (R Z5741 u103 103) u126 126),Z2692,Z2692⟩,⟨Z3531,Z6513,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3801,(R (R Z6882 u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1176,Z4592,Z1176,Z1176⟩,⟨Z2196,(R Z5265 u103 103),Z2196,Z2196⟩,⟨Z2859,Z5953,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4076 u15 15) u79 79),Z7197,(R u68 Z361 68)⟩,⟨Z1394,(R (R (R (R Z4919 u15 15) u79 79) u86 86) u126 126),Z1394,Z1394⟩,⟨(R Z2345 u110 110),Z5447,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3013 57),Z6185,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4214 u106 106),(R (R Z7538 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R Z1762 u106 106),(R (R (R Z5000 u15 15) u79 79) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5658 u103 103),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,Z6374,Z3353,Z3353⟩⟩,⟨⟨Z954,(R Z4390 u93 93),(R (R Z7836 u64 64) u128 128),Z954⟩,⟨(R Z1972 u110 110),(R Z5072 u86 86),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2713,(R Z5776 u106 106),Z2713,Z2713⟩,⟨Z3575,Z6602,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3839,Z6969,(R u68 Z168 68)⟩,⟨(R u96 Z1213 96),(R Z4644 u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2230,(R Z5301 u126 126),Z2230,Z2230⟩,⟨(R Z2909 u128 128),Z6002,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4096 u15 15) u79 79),(R (R Z7264 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R Z1444 u90 90),(R (R Z4936 u15 15) u79 79),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2401,Z5478,Z2401,Z2401⟩,⟨(R Z3074 u64 64),(R (R Z6230 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4265 u90 90),(R (R Z7611 u64 64) u128 128),(R u94 (R u78 Z686 78) 94)⟩,⟨(R Z1817 u103 103),(R (R (R Z5016 u15 15) u79 79) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2608,Z5684,Z2608,Z2608⟩,⟨Z3413,Z6418,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z986 4),Z4490,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2032,(R (R Z5147 u86 86) u103 103),Z2032,Z2032⟩,⟨(R u53 Z2735 53),Z5797,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3635,Z6654,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30852 ok30852)
