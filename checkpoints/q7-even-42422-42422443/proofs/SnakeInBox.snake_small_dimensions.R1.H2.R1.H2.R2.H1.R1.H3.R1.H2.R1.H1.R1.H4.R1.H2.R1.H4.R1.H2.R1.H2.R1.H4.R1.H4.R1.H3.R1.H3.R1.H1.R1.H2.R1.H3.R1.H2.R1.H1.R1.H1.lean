import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s37137 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391803) (lf 15235530972) (lf 548869)) (node (lf 8191210140627843104910) (lf 102263507648570) (lf 103365905481776) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 981871588641816606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 112156629123148) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1646737) (lf 3408231) (lf 720660612304289806) (lf 1646737)) (node (lf 15637749925) (lf 9060712544) (lf 6789194543922755797030) (lf 15637749925)) (node (lf 114912724082829) (lf 1026915281362780204) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 116556689277012) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 8926396444) (lf 7010501419716539875348) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 8321925148) (lf 127558248530024) (lf 8781505959783715651726)) (node (lf 64327403610181) (lf 918836583665713204) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852564565) (lf 124805308334094) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 954858787440328750) (lf 122058408378390) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 125351842578460) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691792317210438565960) (lf 117656066375734) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293449) (lf 1022413883576811558) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3211591) (lf 846759202713157644) (lf 1335431)) (node (lf 29140078370853) (lf 112159112527948) (lf 107764757299268) (lf 29140078370853)) (node (lf 963880284776317062) (lf 783720901618548780) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407143297191) (lf 112158642536524) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3482023) (lf 972865489972428814) (lf 11476787339)) (node (lf 12550791339) (lf 126452293746693) (lf 990896382766727206) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 981880382318624814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1026940568519573594) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 963857187447488517) (lf 7674701299961603538964) (lf 12013723795)) (node (lf 797232803100295312) (lf 954865381221548060) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307415701) (lf 8456355892) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023657) (lf 124809469132820) (lf 2023657) (lf 2023657))) (node (node (lf 102815008776339) (lf 102258474123269) (lf 747685509408800794) (lf 102815008776339)) (node (lf 69823216672799) (lf 783713201815928862) (lf 69823216672799) (lf 69823216672799)) (node (lf 1558312547386998810) (lf 126452293746742) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3162391) (lf 1022431476434206768) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3244369) (lf 1044923083876270092) (lf 1613957)) (node (lf 56628540153895) (lf 8926511182) (lf 972885282389688388) (lf 56628540153895)) (node (lf 13490512069) (lf 94566321930284) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960214593576) (lf 119855089664078) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 918813498284261508) (lf 3506557) (lf 122058408312846) (lf 918813498284261508)) (node (lf 97318390243469) (lf 86866653331484) (lf 990896383437815856) (lf 97318390243469)) (node (lf 53331750395921) (lf 95665967972398) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992432) (lf 126452293746784) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 954846693886673028) (lf 94561490010117) (lf 8559982887014198624278) (lf 954846693886673028)) (node (lf 31339772796951) (lf 119852807864348) (lf 31339772796951) (lf 31339772796951)) (node (lf 47834326425623) (lf 125352782102580) (lf 47834326425623) (lf 47834326425623)) (node (lf 1108019664322756792) (lf 1022413882771505178) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 156132597465100) (lf 8926396468) (lf 846777895350632474) (lf 156132597465100)) (node (lf 1548473) (lf 837756396002263070) (lf 1548473) (lf 1548473)) (node (lf 14832845012) (lf 102262903521338) (lf 14832845012) (lf 14832845012)) (node (lf 3178789) (lf 108864268427334) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3391835) (lf 7969849200743446724620) (lf 335889)) (node (lf 2751782949) (lf 117656804884566) (lf 127558248300648) (lf 2751782949)) (node (lf 6107553867) (lf 954857686519414828) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 963886874932985940) (lf 614443) (lf 614443))) (node (node (lf 711647915559436422) (lf 9060122652) (lf 720660612706942996) (lf 711647915559436422)) (node (lf 25841409253391) (lf 95661135872028) (lf 8560226100085774745656) (lf 25841409253391)) (node (lf 5839151171) (lf 1026916381008625710) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 1022401787203895308) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 1035922479140667397) (lf 846767999477399574) (lf 7895918115861830975622)) (node (lf 1515689) (lf 1035945568885194780) (lf 1515689) (lf 1515689)) (node (lf 135804653068487) (lf 112157702848566) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884832075838) (lf 124807858618438) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 122606352326807) (lf 9060483126) (lf 792723705108496420) (lf 122606352326807)) (node (lf 8338874188302428700867) (lf 918821193724297246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 1026922976333529146) (lf 811075) (lf 811075)) (node (lf 3457327) (lf 1022431477776384068) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 7010402336126691033100) (lf 155659)) (node (lf 10805829777) (lf 102262903357445) (lf 972874287273410608) (lf 10805829777)) (node (lf 1630279) (lf 1026907583976079390) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 112158642389068) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7379454317793767374980) (lf 3211625) (lf 990876589946519566) (lf 7379454317793767374980)) (node (lf 8560118009301034123428) (lf 1035953265466703877) (lf 8560081975002093977638) (lf 8560118009301034123428)) (node (lf 130306155323589) (lf 94566322405420) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194637) (lf 1035945568885276758) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 8926494748) (lf 7010555462912068419604) (lf 14027202705)) (node (lf 62125695688749) (lf 5234933788) (lf 8560226103384309628990) (lf 62125695688749)) (node (lf 12544182333624451366932) (lf 1035930175722176564) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007253) (lf 103363623280654) (lf 2007253) (lf 2007253))) (node (node (lf 14564139161) (lf 1026916381478387758) (lf 990896381692985366) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 126452159528988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691792317210438467608) (lf 119855223881782) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244301) (lf 1022421580158320678) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3342663) (lf 738678309214519308) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 116557292929102) (lf 14765490336) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 981879282806980652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076843046387410583718) (lf 112158642667596) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 846766899428884494) (lf 7453250302387237781643)) (node (lf 6862972516324592599178) (lf 8926494832) (lf 846777896827027504) (lf 6862972516324592599178)) (node (lf 12322920481182758551566) (lf 95665833558062) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584210991) (lf 1026940569324912730) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 1026907585519583262) (lf 7674728321559367811092) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1026922976333217820) (lf 3959873587) (lf 3959873587)) (node (lf 134705007206549) (lf 116556554731572) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577798329) (lf 1022408384944848918) (lf 16577798329) (lf 16577798329))) (node (node (lf 120409073901723) (lf 9060335668) (lf 855771900465889306) (lf 120409073901723)) (node (lf 12819325087) (lf 783713205037154334) (lf 12819325087) (lf 12819325087)) (node (lf 122610379350171) (lf 918836583800078394) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293463) (lf 1044959919931719728) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3490133) (lf 846773496364531724) (lf 319495)) (node (lf 88859811084653856798556166) (lf 1026937272199315540) (lf 972886381901316166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 837764095133827116) (lf 14027399365) (lf 14027399365)) (node (lf 15638241481) (lf 7516979278) (lf 15638241481) (lf 15638241481))) (node (node (lf 43432789811215) (lf 3408255) (lf 999903580410855438) (lf 43432789811215)) (node (lf 130304812884109) (lf 86869874556956) (lf 990906279042613296) (lf 130304812884109)) (node (lf 14027423944) (lf 954858786970566702) (lf 14027423944) (lf 14027423944)) (node (lf 958563) (lf 1035953267077333092) (lf 958563) (lf 958563))) (node (node (lf 30238650343447) (lf 918828887084204037) (lf 828750302433181718) (lf 30238650343447)) (node (lf 31339772698647) (lf 7516831772) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 8456634420) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007675) (lf 1130507970409906202) (lf 1007675) (lf 1007675))) (node (node (lf 34636696870927) (lf 8926511156) (lf 972880883940524058) (lf 34636696870927)) (node (lf 12416589985) (lf 86867861487646) (lf 12416589985) (lf 12416589985)) (node (lf 122610245099679) (lf 954865383100809274) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309861) (lf 118759873077336) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3539291) (lf 122060555780108) (lf 598057)) (node (lf 3288670245) (lf 1035947767908483077) (lf 990888686051000356) (lf 3288670245)) (node (lf 13758980235) (lf 8412679162496524402732) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 981901275321548884) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 102263641554972) (lf 792721505279934484) (lf 1187857)) (node (lf 91277957943849737030778894) (lf 95665833492508) (lf 891817192441036862) (lf 91277957943849737030778894)) (node (lf 14698586323) (lf 95665968250926) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 1022413881831981068) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 94565516541959) (lf 999890386807996438) (lf 1253401)) (node (lf 34638576050203) (lf 119853210615836) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571270) (lf 117653516173366) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227907) (lf 15235530912) (lf 3227907) (lf 3227907))) (node (node (lf 105014032031895) (lf 7516635141) (lf 882795697656070180) (lf 105014032031895)) (node (lf 97926090784102505085681668) (lf 86869874950174) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 102263037886522) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 1044959921408114758) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548899) (lf 3424579) (lf 6493920523659648335884) (lf 548899)) (node (lf 11476967587) (lf 102263037575175) (lf 103366442352696) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 1035914784036143134) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 963882478765523020) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2885787659) (lf 3359083) (lf 747685508603494414) (lf 2885787659)) (node (lf 3959808043) (lf 125353252061284) (lf 8560118003799113007142) (lf 3959808043)) (node (lf 130306155323533) (lf 837765192095268910) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 8486529212276024311894) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 9060728860) (lf 999900282278576148) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 6442893340) (lf 990906280384790596) (lf 11215841098488869093392)) (node (lf 121510599237843) (lf 963882476215304244) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523800663) (lf 124809334865934) (lf 8523800663) (lf 8523800663))) (node (node (lf 17044376608779) (lf 95665833492485) (lf 990900779739562006) (lf 17044376608779)) (node (lf 34638576148527) (lf 8456732700) (lf 34638576148527) (lf 34638576148527)) (node (lf 14564384969) (lf 8322285622) (lf 14564384969) (lf 14564384969)) (node (lf 3244303) (lf 1044959919260631078) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 103364831576076) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 126450682937349) (lf 891817190561988670) (lf 125905692598437)) (node (lf 5973286983) (lf 94566321913900) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 116556688949326) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 42333143965709) (lf 3449251) (lf 846773496498749454) (lf 42333143965709)) (node (lf 26941055082509) (lf 8456634375) (lf 882808892869345328) (lf 26941055082509)) (node (lf 53331750412365) (lf 837765195719196718) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 1035947769519194202) (lf 8523735119) (lf 8523735119))) (node (node (lf 46731190542357) (lf 86870479208478) (lf 122060555845652) (lf 46731190542357)) (node (lf 31339638579221) (lf 112155421147164) (lf 31339638579221) (lf 31339638579221)) (node (lf 9002984002601856041108) (lf 117656200593460) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007225) (lf 124807187447830) (lf 2007225) (lf 2007225))) (node (node (lf 981871590588432522) (lf 119852807651333) (lf 972865490777735194) (lf 981871590588432522)) (node (lf 12819341473) (lf 86866653511710) (lf 12819341473) (lf 12819341473)) (node (lf 122610245001371) (lf 918836586887086138) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 124809335210040) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1368199) (lf 3473751) (lf 999900281741705228) (lf 1368199)) (node (lf 127005338443943) (lf 116556554731525) (lf 120960239009872) (lf 127005338443943)) (node (lf 15638077641) (lf 918828888426643500) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 125352647884878) (lf 893027) (lf 893027))) (node (node (lf 81605370651179753903570950) (lf 3539327) (lf 122060555796494) (lf 81605370651179753903570950)) (node (lf 8707709976289488486540) (lf 954857684640038940) (lf 972880885953790008) (lf 8707709976289488486540)) (node (lf 14027391120) (lf 981880382721572910) (lf 14027391120) (lf 14027391120)) (node (lf 974931) (lf 126452159610982) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 954857687928700972) (lf 891800697216483350) (lf 84023517438318590189256710)) (node (lf 93696104730988573316399126) (lf 981901273039798300) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653084887) (lf 102261024309302) (lf 135804653084887) (lf 135804653084887)) (node (lf 1711436586065756268) (lf 124806382223408) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1288063580369010702) (lf 8926117942) (lf 7674701303260138422298) (lf 1288063580369010702)) (node (lf 855787295642878112) (lf 86869874753566) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 14967062686) (lf 8486466146488078221370) (lf 14967062686) (lf 14967062686)) (node (lf 3227943) (lf 15235530940) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384583) (lf 3473761) (lf 6493929531958414721038) (lf 1384583)) (node (lf 7046832169) (lf 119855089664007) (lf 8560118002699601379364) (lf 7046832169)) (node (lf 44535388872717) (lf 8412697176895033917484) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 116555749523540) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 9060335644) (lf 891800697082265620) (lf 3288473613)) (node (lf 131403519221903) (lf 5234917404) (lf 1044939579771912254) (lf 131403519221903)) (node (lf 14430134467) (lf 116553870131252) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 1022421578413490188) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 94566926499884) (lf 846777895082197014) (lf 3825410069)) (node (lf 11585104749883086422042) (lf 119855089664028) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076798002144061472918) (lf 8322138166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3416479) (lf 1022413883442593828) (lf 3416479) (lf 3416479))) (node (node (lf 122608365592731) (lf 8926494774) (lf 792724804620124198) (lf 122608365592731)) (node (lf 117111747289283) (lf 954849990743326750) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280644) (lf 1026922978078392378) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 138003474939984) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 7674512144379207122956) (lf 1335429)) (node (lf 12013887651) (lf 112159112429644) (lf 120958628397112) (lf 12013887651)) (node (lf 118210990497987) (lf 86869875327006) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407277777095) (lf 981896877275037772) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403029131) (lf 3285391) (lf 855771899660582926) (lf 10403029131)) (node (lf 11611234467) (lf 126451354222599) (lf 120958896881702) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 95665967759406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 1035945570495938646) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 86870344515614) (lf 120958896734228) (lf 10403094675)) (node (lf 11879702697) (lf 8321941532) (lf 122060556337232) (lf 11879702697)) (node (lf 121510599237829) (lf 117653516173364) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 103364025933844) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 95666572345390) (lf 8560226081394077073430) (lf 50031738724379)) (node (lf 69823216705583) (lf 774706005782396958) (lf 69823216705583) (lf 69823216705583)) (node (lf 977398781112287384) (lf 125352647884854) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227925) (lf 103365905178672) (lf 3227925) (lf 3227925)))) (node (node (node (lf 565253) (lf 3408207) (lf 936836692819181580) (lf 565253)) (node (lf 1026915284114751620) (lf 9060614222) (lf 122058542678078) (lf 1026915284114751620)) (node (lf 7047028805) (lf 981879282806997036) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 117655261069390) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 999895883829346318) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 8456732679) (lf 120958896963632) (lf 11068532857727317475340)) (node (lf 62128917192783) (lf 918829989951537198) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040902830) (lf 125351842578528) (lf 16040902830) (lf 16040902830))) (node (node (lf 83418980840614172431630340) (lf 86870479306782) (lf 7674539171474529533974) (lf 83418980840614172431630340)) (node (lf 11363716797751741530148) (lf 112158508154908) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48934106587207) (lf 7516979252) (lf 48934106587207) (lf 48934106587207)) (node (lf 1908953) (lf 124809469149206) (lf 1908953) (lf 1908953))) (node (node (lf 15944730714125) (lf 125353386082356) (lf 846766900234190874) (lf 15944730714125)) (node (lf 12819243169) (lf 1035914782559338526) (lf 12819243169) (lf 12819243169)) (node (lf 9224362949183415074970) (lf 102261024473146) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522845) (lf 124807321976894) (lf 3522845) (lf 3522845)))) (node (node (node (lf 204807) (lf 3277145) (lf 120958896668684) (lf 204807)) (node (lf 1035920284480454790) (lf 117656670568534) (lf 122060287508568) (lf 1035920284480454790)) (node (lf 5167996995) (lf 981879282807193644) (lf 5167996995) (lf 5167996995)) (node (lf 909387) (lf 126452293746766) (lf 909387) (lf 909387))) (node (node (lf 96216999387275) (lf 95666437472284) (lf 7010438369321756573716) (lf 96216999387275)) (node (lf 26941189349391) (lf 1035922479140667420) (lf 7674701319752812838968) (lf 26941189349391)) (node (lf 6107603027) (lf 1035923578652721198) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 16845865059) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 94566926254124) (lf 122056529330198) (lf 118207768879251)) (node (lf 11511025036863824265240) (lf 116556554731548) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415255) (lf 102262903357494) (lf 135804250415255) (lf 135804250415255)) (node (lf 208915598835820) (lf 16845865120) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 88521357615247) (lf 119855693643830) (lf 8560145018799807512602) (lf 88521357615247)) (node (lf 13624713411) (lf 837756400431480862) (lf 13624713411) (lf 13624713411)) (node (lf 23623114832) (lf 8486484160886587736122) (lf 23623114832) (lf 23623114832)) (node (lf 3440941) (lf 1022425979815510078) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384581) (lf 3391845) (lf 7969669057857863204878) (lf 1384581)) (node (lf 12416524455) (lf 126452897726560) (lf 122058408493092) (lf 12416524455)) (node (lf 12249124497688531386380) (lf 94565516967980) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859755) (lf 1035944470850093140) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 9060483100) (lf 122056529313812) (lf 10805715087)) (node (lf 131403384938639) (lf 6442876956) (lf 1044949475376562256) (lf 131403384938639)) (node (lf 1744981) (lf 126450682740788) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1022435872064864268) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 95661135872007) (lf 855787293360242710) (lf 10805780631)) (node (lf 103916399648923) (lf 7516979228) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287348809) (lf 116555749425206) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 1022425978070679588) (lf 3178761) (lf 3178761))) (node (node (lf 122608365592719) (lf 918836587491065914) (lf 891803996422455334) (lf 122608365592719)) (node (lf 125907840344261) (lf 963857190132301854) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132901) (lf 102262903799866) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227961) (lf 1044959922079203408) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 720654015100207116) (lf 90119)) (node (lf 8191210140627843072142) (lf 1026922978548154426) (lf 855780696961564720) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 86868935573534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134705543946405) (lf 1026932871938031692) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1384601) (lf 3424615) (lf 6493947546356924235790) (lf 1384601)) (node (lf 12416589993) (lf 8926511200) (lf 846773498109362214) (lf 12416589993)) (node (lf 121509793849541) (lf 1026915281496997932) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 981902372954128470) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 7516422151) (lf 7231862348601457147924) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 8456142876) (lf 990900782423916606) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 102259816349748) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 1022408384407977998) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 963865986695086126) (lf 1044938477710147606) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 125352647884828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103971162662587912732344344) (lf 119853210615862) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326217) (lf 1022418281623388198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3227975) (lf 7010438364923710062604) (lf 1597575)) (node (lf 55528894308389) (lf 112158508154887) (lf 108864268927046) (lf 55528894308389)) (node (lf 1035937878814244998) (lf 94561624293420) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805189808295) (lf 1026932873548824652) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624270987) (lf 3506545) (lf 120957017636878) (lf 13624270987)) (node (lf 11745452171) (lf 126452763705446) (lf 999903582021468198) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 95663954509870) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211047) (lf 119854284406874) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 963857187447488519) (lf 7969849205141493235732) (lf 14161207443)) (node (lf 1466419) (lf 963872580610506780) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 116554675683380) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023641) (lf 1044959918052671508) (lf 2023641) (lf 2023641))) (node (node (lf 120407194820755) (lf 102263507337268) (lf 792721505682587674) (lf 120407194820755)) (node (lf 69823216607263) (lf 783713203023888414) (lf 69823216607263) (lf 69823216607263)) (node (lf 12765696388194831515674) (lf 8322416694) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211543) (lf 1022435874480783408) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3375445) (lf 846766899294666764) (lf 1105927)) (node (lf 30239724199971) (lf 8456355847) (lf 120959433703492) (lf 30239724199971)) (node (lf 14027399367) (lf 94566456148012) (lf 14027399367) (lf 14027399367)) (node (lf 15638257893) (lf 119855223881806) (lf 15638257893) (lf 15638257893))) (node (node (lf 918828891447050372) (lf 3539325) (lf 7674701296663068655630) (lf 918828891447050372)) (node (lf 103915728511117) (lf 86867861291036) (lf 999903582692556848) (lf 103915728511117)) (node (lf 62128917192777) (lf 8412670156396781273134) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 8322416736) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 116558232961156) (lf 94561624227845) (lf 738678309885607958) (lf 116558232961156)) (node (lf 34638441930791) (lf 6443089948) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426780905495) (lf 126451354222644) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 103364428587034) (lf 1024123) (lf 1024123))) (node (node (lf 1302559) (lf 9060614196) (lf 999900282681229338) (lf 1302559)) (node (lf 12685025441) (lf 86866653528094) (lf 12685025441) (lf 12685025441)) (node (lf 14832845004) (lf 102263037739066) (lf 14832845004) (lf 14832845004)) (node (lf 3195173) (lf 124807858847814) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3440987) (lf 990896381021896716) (lf 598033)) (node (lf 3288670247) (lf 117656200593413) (lf 846768000416923684) (lf 3288670247)) (node (lf 99739700883462732043010058) (lf 954857687324721196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133264657432618) (lf 963886876812034132) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 783705509597364358) (lf 8925921308) (lf 7231817312605183361044) (lf 783705509597364358)) (node (lf 34637770711055) (lf 95662746484764) (lf 990910677626060856) (lf 34637770711055)) (node (lf 5839151123) (lf 1035923579323858990) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 124805308317708) (lf 2007219) (lf 2007219))) (node (node (lf 963853893275631750) (lf 1035922479140667399) (lf 7305658333195195957270) (lf 963853893275631750)) (node (lf 1515673) (lf 117655261069340) (lf 1515673) (lf 1515673)) (node (lf 122609976533143) (lf 112158508154934) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529086) (lf 124808529707088) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122606352326799) (lf 125353251864630) (lf 828752502127525924) (lf 122606352326799)) (node (lf 1613893) (lf 86867861684254) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 1035930175722487866) (lf 811043) (lf 811043)) (node (lf 3211569) (lf 1044959921273897028) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286731) (lf 3244351) (lf 720657313635139596) (lf 286731)) (node (lf 88521290481808) (lf 102263507877946) (lf 120958091526192) (lf 88521290481808)) (node (lf 47834058006599) (lf 1026907584781385758) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003056068993060733092) (lf 954875278705459276) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1138699) (lf 3228009) (lf 999883789201260558) (lf 1138699)) (node (lf 1400875) (lf 125353251962980) (lf 846777896155938854) (lf 1400875)) (node (lf 114912724033677) (lf 94566456623148) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194605) (lf 117655261151318) (lf 7584194605) (lf 7584194605))) (node (node (lf 7674638256168252850316) (lf 8321728519) (lf 846777894947979284) (lf 7674638256168252850316)) (node (lf 62125695688721) (lf 116553870131228) (lf 122060556189758) (lf 62125695688721)) (node (lf 12544308436063486623764) (lf 102262098051124) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443547861) (lf 1022421578547707918) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822190145161576596) (lf 1035923578652311557) (lf 999903580947726358) (lf 7969822190145161576596)) (node (lf 12685107373) (lf 126452293746716) (lf 12685107373) (lf 12685107373)) (node (lf 12691792317210304249880) (lf 125351037239350) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260685) (lf 1022424878693253158) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3244363) (lf 747685508469276684) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 117656804573262) (lf 14899708064) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 94564442865708) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 112158642765900) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3506547) (lf 846767998940528654) (lf 1155085)) (node (lf 1417261) (lf 9060712560) (lf 990893084902883376) (lf 1417261)) (node (lf 12322920481182758518798) (lf 95665967775790) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735143) (lf 1026940570130219098) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 1035914782559158277) (lf 990899680093700116) (lf 1220629)) (node (lf 12550824099) (lf 102262098051100) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406084) (lf 117654187327540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577667257) (lf 1022413882503069718) (lf 16577667257) (lf 16577667257))) (node (node (lf 120409073868947) (lf 116553870114821) (lf 882793498230161434) (lf 120409073868947)) (node (lf 12819226783) (lf 86865042898974) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439131) (lf 918836585008037946) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326231) (lf 103366441852984) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3359063) (lf 7010555458514021908492) (lf 581639)) (node (lf 88859811120682653817520134) (lf 1035944469373550597) (lf 120959567921222) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 8412553061706957799468) (lf 14564270277) (lf 14564270277)) (node (lf 15638241449) (lf 8322285646) (lf 15638241449) (lf 15638241449))) (node (node (lf 43433863553039) (lf 3441023) (lf 8560145012202737745934) (lf 43433863553039)) (node (lf 6936768500368374268044) (lf 94561624227868) (lf 999913478297354288) (lf 6936768500368374268044)) (node (lf 114912656949392) (lf 963865984212058158) (lf 114912656949392) (lf 114912656949392)) (node (lf 958547) (lf 125352647983204) (lf 958547) (lf 958547))) (node (node (lf 30238650327059) (lf 918828890909671468) (lf 103364831658006) (lf 30238650327059)) (node (lf 65424767508503) (lf 8322138140) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110882003) (lf 8456732724) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056411) (lf 124809334964250) (lf 2056411) (lf 2056411))) (node (node (lf 34636696838159) (lf 102258474139653) (lf 120958896783386) (lf 34636696838159)) (node (lf 1515697) (lf 1035914782559354910) (lf 1515697) (lf 1515697)) (node (lf 14967062742) (lf 954865383906115642) (lf 14967062742) (lf 14967062742)) (node (lf 3326245) (lf 14765490275) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 720657313769357326) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 119855693824090) (lf 8560081973902582349860) (lf 3825541157)) (node (lf 14698504387) (lf 963864886579478572) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 981901275455766612) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 112155286536197) (lf 828750302298963988) (lf 1140973581)) (node (lf 97318524510351) (lf 95665967710236) (lf 936853188714823742) (lf 97318524510351)) (node (lf 14295916739) (lf 95665968349230) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 1022418279878557708) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 94566321848325) (lf 846773497035620374) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 1026940568519524380) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8191327264458147414166) (lf 6443089974) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3260675) (lf 16846143648) (lf 3260675) (lf 3260675))) (node (node (lf 122606218076311) (lf 8926396470) (lf 120957286219812) (lf 122606218076311)) (node (lf 97926681079912863791333380) (lf 8043735266125826129950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 8486529196882861523002) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 1022435876628267088) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 846758103201513484) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 112159246368844) (lf 855785095008075832) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1035914784170360862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 963882478899740748) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5033271307) (lf 3391851) (lf 792721504877281294) (lf 5033271307)) (node (lf 3959775267) (lf 125353252077668) (lf 855787294433984550) (lf 3959775267)) (node (lf 130306960629957) (lf 1026916379263402030) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 1026938371106963542) (lf 8389501005) (lf 8389501005))) (node (node (lf 5570207763) (lf 86864908500997) (lf 855787293226024980) (lf 5570207763)) (node (lf 11216124826914795094032) (lf 125351036895260) (lf 122060556238916) (lf 11216124826914795094032)) (node (lf 119311307530437) (lf 112157702848564) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 124805308383252) (lf 8523800631) (lf 8523800631))) (node (node (lf 32437673631771) (lf 95666438111278) (lf 999907978994302998) (lf 32437673631771)) (node (lf 34638576148511) (lf 774706000816341022) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564384921) (lf 8456503350) (lf 14564384921) (lf 14564384921)) (node (lf 3260687) (lf 1022418282294476848) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3457357) (lf 855771899526365196) (lf 106501)) (node (lf 774711505958748292) (lf 126452763508814) (lf 936853186835775550) (lf 774711505958748292)) (node (lf 7047028807) (lf 94566456131628) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243913) (lf 117654187327566) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 42334217805837) (lf 3187075) (lf 7010555459613533536270) (lf 42334217805837)) (node (lf 59926403915789) (lf 9060728944) (lf 891816092124102704) (lf 59926403915789)) (node (lf 62127843434573) (lf 837765196524503086) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735087) (lf 119855089844314) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801187861) (lf 86869740339205) (lf 720660612841160726) (lf 46732801187861)) (node (lf 31339638464533) (lf 963882476215304220) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 119853210615860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443580633) (lf 1022425977131155478) (lf 16443580633) (lf 16443580633))) (node (node (lf 981886983952621714) (lf 119855693643828) (lf 120957017735194) (lf 981886983952621714)) (node (lf 1564861) (lf 954849988058710046) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675210) (lf 918836587021303866) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 124809469427768) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1630343) (lf 3178841) (lf 855787292689154060) (lf 1630343)) (node (lf 127005338427555) (lf 116557159039060) (lf 122059750637648) (lf 127005338427555)) (node (lf 15638143177) (lf 918828889500385324) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 125352782102606) (lf 893003) (lf 893003))) (node (node (lf 81605370723237347941498886) (lf 8926396423) (lf 720658413683654676) (lf 81605370723237347941498886)) (node (lf 8707709974640019669132) (lf 963864884028997660) (lf 120958897029176) (lf 8707709974640019669132)) (node (lf 114912656949392) (lf 8412697177994545545262) (lf 114912656949392) (lf 114912656949392)) (node (lf 974899) (lf 126452293828710) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 963864887183458348) (lf 936836693490270230) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 116554675683356) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 1026922976333217846) (lf 122610110881943) (lf 122610110881943)) (node (lf 208915598884980) (lf 124806919094328) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1288063580368977934) (lf 9060335670) (lf 7969849208440028119066) (lf 1288063580368977934)) (node (lf 4765294659) (lf 837756398552432670) (lf 4765294659) (lf 4765294659)) (node (lf 14967029918) (lf 963872583160873018) (lf 14967029918) (lf 14967029918)) (node (lf 3260711) (lf 16846143676) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646727) (lf 3490145) (lf 846759202847375374) (lf 1646727)) (node (lf 7046897705) (lf 119855828140122) (lf 855787294299766820) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 981879284283686956) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958091) (lf 116556554829908) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 116553869918213) (lf 936836693356052500) (lf 5435957261)) (node (lf 105015105904807) (lf 116553870114844) (lf 1044942878306795588) (lf 105015105904807)) (node (lf 14430134419) (lf 119852807667764) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 1022424876948422668) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 94566456066055) (lf 7674674279463350894614) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 119855223881756) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798001593970114710) (lf 8456355894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 1022418281489170468) (lf 3449251) (lf 3449251))) (node (node (lf 105014031999119) (lf 8926511158) (lf 828753601639153702) (lf 105014031999119)) (node (lf 125907840311491) (lf 8043744273325080887326) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 1035930176393625658) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 122059750137936) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 990873291277369356) (lf 1597573)) (node (lf 8338730055520019054755) (lf 112157702848519) (lf 122058140024888) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 783720896786710572) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805324288199) (lf 981896877409255500) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476770955) (lf 3375473) (lf 882793497424855054) (lf 11476770955)) (node (lf 12550774955) (lf 126452897808486) (lf 122058408509478) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 837765192095285294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 117656066588758) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 918821194462494750) (lf 122058408362004) (lf 12013707411)) (node (lf 11879702673) (lf 8456159260) (lf 1044956073788506192) (lf 11879702673)) (node (lf 134705007239381) (lf 6443089972) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023655) (lf 124807187431444) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 3624304645) (lf 122060555862038) (lf 50031738740763)) (node (lf 69823216705567) (lf 783713200071098398) (lf 69823216705567) (lf 69823216705567)) (node (lf 1794139) (lf 125352782102582) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 138001327194160) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3440975) (lf 972865489838211084) (lf 1155205)) (node (lf 1026915284316102788) (lf 8926494798) (lf 1044939577892864062) (lf 1026915284316102788)) (node (lf 5973352521) (lf 94564442882092) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 117656066375758) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835723) (lf 3416479) (lf 846777894545326094) (lf 112711552835723)) (node (lf 97318390292621) (lf 9060728956) (lf 122058408591408) (lf 97318390292621)) (node (lf 53331750412305) (lf 95663954706478) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 125352647884896) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83418980840616371656237060) (lf 86870345105438) (lf 7969687076654419230742) (lf 83418980840616371656237060)) (node (lf 11363716797751741530132) (lf 112158642372636) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 48934106587159) (lf 8322285620) (lf 48934106587159) (lf 48934106587159)) (node (lf 1908921) (lf 138003608682518) (lf 1908921) (lf 1908921))) (node (node (lf 156132597514260) (lf 126450682724357) (lf 999890387076431898) (lf 156132597514260)) (node (lf 1564849) (lf 86868935213086) (lf 1564849) (lf 1564849)) (node (lf 9224371956382669815962) (lf 1026922976333381690) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359007) (lf 138001461510206) (lf 3359007) (lf 3359007)))) (node (node (node (lf 335879) (lf 3293529) (lf 122058408296460) (lf 335879)) (node (lf 1035923583082487942) (lf 117656066375685) (lf 1044953871544025176) (lf 1035923583082487942)) (node (lf 6107537483) (lf 94564443078700) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 8322416718) (lf 909355) (lf 909355))) (node (node (lf 96217938927759) (lf 95666571690012) (lf 7969669061156398088212) (lf 96217938927759)) (node (lf 34637904994343) (lf 94565516541980) (lf 990896383974686776) (lf 34637904994343)) (node (lf 5704933443) (lf 95665028595758) (lf 5704933443) (lf 5704933443)) (node (lf 111830139851395718072385586) (lf 1022395190134030348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118208171548823) (lf 1026915281966759980) (lf 1044923084547358742) (lf 118208171548823)) (node (lf 11511025036863824265240) (lf 116556688949276) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976631495) (lf 102263037575222) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884832141422) (lf 124807321747518) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 122606352326811) (lf 6442893317) (lf 999913476820959258) (lf 122606352326811)) (node (lf 14161584323) (lf 837756400565698590) (lf 14161584323) (lf 14161584323)) (node (lf 193520556769360) (lf 981886980865081402) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457325) (lf 124809335259198) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3424613) (lf 990874390923231246) (lf 1646725)) (node (lf 15637749927) (lf 9060614240) (lf 1044938478649671716) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 94566322274348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056395) (lf 1035944470984310868) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 125351036682245) (lf 1044923084413141012) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 125351036878876) (lf 122060287737944) (lf 7010555477762724118670)) (node (lf 48933972369477) (lf 7516635188) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566565) (lf 124809334849548) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 837765197128482862) (lf 936852086653059094) (lf 12416393367)) (node (lf 103916399583387) (lf 8322285596) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287348761) (lf 117654187327542) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 124809335046180) (lf 3211529) (lf 3211529))) (node (node (lf 7010483411371519295630) (lf 102263641718842) (lf 120957420437542) (lf 7010483411371519295630)) (node (lf 125908377215173) (lf 8412697169198452523038) (lf 125908377215173) (lf 125908377215173)) (node (lf 134705812644037) (lf 102263038017594) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277113) (lf 124809335472216) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286727) (lf 3473723) (lf 6124958620587021942796) (lf 286727)) (node (lf 8191210140077751713934) (lf 102262098051077) (lf 882802294725836848) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 86869740879902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041039229124) (lf 1035940071326990412) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1646745) (lf 3457383) (lf 7674539167076483022862) (lf 1646745)) (node (lf 15637815465) (lf 8456503303) (lf 990888686185218086) (lf 15637815465)) (node (lf 121509793849485) (lf 1035922480617537580) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194661) (lf 981902374833176662) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879587985) (lf 9060614172) (lf 990882087907393556) (lf 11879587985)) (node (lf 8781505959233624260750) (lf 102258474139676) (lf 990906279982137406) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 981886979388424244) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 1022413881966198798) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 95663954444293) (lf 7674701301061115166742) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 125352782102556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691792317210438565912) (lf 1026940568519524406) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178765) (lf 103365233893414) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3260743) (lf 999881590043754508) (lf 1204363)) (node (lf 55528894341157) (lf 112159112544332) (lf 114361827065936) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 918828887084269612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 1035940072803582028) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476885643) (lf 3359091) (lf 122056529264654) (lf 11476885643)) (node (lf 12550758563) (lf 126452897923174) (lf 999913477626265638) (lf 12550758563)) (node (lf 44535523106831) (lf 1026916379263418414) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 119855089713242) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 963857190736281630) (lf 990896381558767636) (lf 12013756563)) (node (lf 3691421747) (lf 981886979388424220) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 1026937269984591924) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023609) (lf 124805308399638) (lf 2023609) (lf 2023609))) (node (node (lf 102815008776331) (lf 112155286732805) (lf 828750302701617178) (lf 102815008776331)) (node (lf 11732696719070832476190) (lf 783713204097630238) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610379350227) (lf 8456634422) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227927) (lf 124809335144496) (lf 3227927) (lf 3227927)))) (node (node (node (lf 122887) (lf 3391829) (lf 7231862344203410636812) (lf 122887)) (node (lf 56628540203047) (lf 9060728910) (lf 1044942876427747396) (lf 56628540203047)) (node (lf 14564270279) (lf 837764093925867564) (lf 14564270279) (lf 14564270279)) (node (lf 15638257865) (lf 125351037239374) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891648401540) (lf 3359103) (lf 7969849201842958352398) (lf 918828891648401540)) (node (lf 130304007577741) (lf 86868935032860) (lf 7969876242132420296752) (lf 130304007577741)) (node (lf 62128917192721) (lf 954858786031042606) (lf 62128917192721) (lf 62128917192721)) (node (lf 974965) (lf 8456634464) (lf 974965) (lf 974965))) (node (node (lf 116558434312324) (lf 94566925910060) (lf 747685509140365334) (lf 116558434312324)) (node (lf 34638441930775) (lf 125351037091868) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788998) (lf 126452293746740) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1040507) (lf 124807187480602) (lf 1040507) (lf 1040507))) (node (node (lf 17044242358287) (lf 8321925125) (lf 855787293628678170) (lf 17044242358287)) (node (lf 1548465) (lf 963857187447685150) (lf 1548465) (lf 1548465)) (node (lf 121510666338508) (lf 954865382027067450) (lf 121510666338508) (lf 121510666338508)) (node (lf 3227941) (lf 114361826566224) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3473755) (lf 990899679556829196) (lf 335897)) (node (lf 3825541159) (lf 117656670683222) (lf 6789194542823244169252) (lf 3825541159)) (node (lf 13758980291) (lf 954857687458938924) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 963886876946251860) (lf 1958125) (lf 1958125))) (node (node (lf 783713206245908614) (lf 9060139036) (lf 738678309751390228) (lf 783713206245908614)) (node (lf 91277957943850287122169894) (lf 954858784151683100) (lf 122060556140600) (lf 91277957943850287122169894)) (node (lf 6107586627) (lf 1035923580263383086) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 1022407284762116108) (lf 2023651) (lf 2023651))) (node (node (lf 963857191877664902) (lf 94565516541957) (lf 7674593214670058078230) (lf 963857191877664902)) (node (lf 1531963) (lf 117656066375708) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 112158642372662) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162371) (lf 124809066578008) (lf 3162371) (lf 3162371))) (node (node (lf 122608365609119) (lf 126450682740741) (lf 103365100175396) (lf 122608365609119)) (node (lf 55530505150531) (lf 86868935426078) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876195) (lf 102262098362426) (lf 1876195) (lf 1876195)) (node (lf 3244337) (lf 124809335324742) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 6051198665889813790732) (lf 548875)) (node (lf 2617548835) (lf 102263037575173) (lf 122057603153968) (lf 2617548835)) (node (lf 56630151012419) (lf 1026907584915603486) (lf 56630151012419) (lf 56630151012419)) (node (lf 9003074083391570215076) (lf 954875279510765644) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1006739467) (lf 3309929) (lf 8559982882616152113166) (lf 1006739467)) (node (lf 3154485291) (lf 125351842578439) (lf 7674674288259443916838) (lf 3154485291)) (node (lf 130306960662733) (lf 94566456721452) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501029) (lf 117656066457686) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 9060712476) (lf 7010591491709087449108) (lf 1204243)) (node (lf 62125695672361) (lf 117653515976732) (lf 7674737355146901635140) (lf 62125695672361)) (node (lf 12544308434414017740820) (lf 102262903357492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 1022425976594284558) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 95666438012974) (lf 8560145016600784257046) (lf 1269787)) (node (lf 12685099180) (lf 8322416668) (lf 12685099180) (lf 12685099180)) (node (lf 119311441764553) (lf 126450683084854) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162383) (lf 124809335062566) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3375437) (lf 792721504743063564) (lf 1597587)) (node (lf 95119098552483) (lf 9060483150) (lf 127555966599272) (lf 95119098552483)) (node (lf 4899528773) (lf 1026915279751774252) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 116555749425230) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932939) (lf 3539315) (lf 990883187016384526) (lf 42333143932939)) (node (lf 26941055131661) (lf 8456634373) (lf 8560118009296671146032) (lf 26941055131661)) (node (lf 12322920480632667160590) (lf 837765194645454894) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927759) (lf 1026940570264436826) (lf 7449927759) (lf 7449927759))) (node (node (lf 29139004465171) (lf 1035914784774340638) (lf 990906277163565076) (lf 29139004465171)) (node (lf 12550824083) (lf 102262903357468) (lf 12550824083) (lf 12550824083)) (node (lf 8117540287063797563540) (lf 117655261069364) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007273) (lf 1022418280549646358) (lf 2007273) (lf 2007273))) (node (node (lf 120409073868939) (lf 116557158711348) (lf 891800697484918810) (lf 120409073868939)) (node (lf 105015911243935) (lf 837756396002246686) (lf 105015911243935) (lf 105015911243935)) (node (lf 121510733373595) (lf 8486421110491804434490) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 124807187726392) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1171591) (lf 3408215) (lf 846777894411108364) (lf 1171591)) (node (lf 96218610196643) (lf 116557158940756) (lf 1044943975939375174) (lf 96218610196643)) (node (lf 15638012101) (lf 837764097012875308) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 8456503374) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43433863667727) (lf 3473791) (lf 990900779202691086) (lf 43433863667727)) (node (lf 8707709976289488486564) (lf 837764092583575580) (lf 855787295641944120) (lf 8707709976289488486564)) (node (lf 114912656949392) (lf 963865986091106350) (lf 114912656949392) (lf 114912656949392)) (node (lf 958515) (lf 125352782200932) (lf 958515) (lf 958515))) (node (node (lf 47832447049751) (lf 918828887084204039) (lf 855771900197453846) (lf 47832447049751)) (node (lf 34638307581975) (lf 8456355868) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 918836583665713206) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056379) (lf 124805576917028) (lf 2056379) (lf 2056379))) (node (node (lf 1288046537603203086) (lf 102263507337270) (lf 122058408411162) (lf 1288046537603203086)) (node (lf 1515681) (lf 86868935229470) (lf 1515681) (lf 1515681)) (node (lf 122610177982622) (lf 954865384040333370) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162407) (lf 15235514556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187975) (lf 3375457) (lf 720658413281001486) (lf 1187975)) (node (lf 7046766629) (lf 119855089664005) (lf 846777896021721124) (lf 7046766629)) (node (lf 14698504331) (lf 963864886713696300) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 1026937269984690260) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 112159246352412) (lf 103364831641620) (lf 3288473615)) (node (lf 97318524477583) (lf 3624304668) (lf 120959031279678) (lf 97318524477583)) (node (lf 14295916691) (lf 102258474139700) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 103363489062924) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 94566926483500) (lf 7010555464011580047382) (lf 3825410071)) (node (lf 11585104751532957909018) (lf 1035947767908483100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076798002144061571222) (lf 125351037091894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293443) (lf 127558583844968) (lf 3293443) (lf 3293443))) (node (node (lf 105014032031887) (lf 7516635143) (lf 122056797847588) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 954849988864278558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1026922977138868282) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 120960238510160) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7010429357724455305228) (lf 1138821)) (node (lf 11476983971) (lf 954875280114745420) (lf 936849888300892216) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 86869741010974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 981896875395989580) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812062219) (lf 3457387) (lf 828750301896310798) (lf 1812062219)) (node (lf 3959775243) (lf 125353386295396) (lf 936852087726800934) (lf 3959775243)) (node (lf 121509793800333) (lf 95665028235310) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 1026938371241181270) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 86870478716958) (lf 936852086518841364) (lf 1812127763)) (node (lf 11216124826914660876304) (lf 126450682740764) (lf 999913479773749318) (lf 11216124826914660876304)) (node (lf 119311307530389) (lf 112158642372660) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 1022408384810631188) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029859676187) (lf 95666438127662) (lf 990906277297782806) (lf 50029859676187)) (node (lf 69823216705591) (lf 8412490003615593103390) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564368585) (lf 1035953265466703926) (lf 14564368585) (lf 14564368585)) (node (lf 3178773) (lf 103365904982064) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3490125) (lf 882793497290637324) (lf 172037)) (node (lf 8412490009117514285188) (lf 8926396494) (lf 972881983854805054) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 837764092583657516) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243881) (lf 1026938369496236110) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 7674638246268285353998) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 8456732677) (lf 936852088397889584) (lf 11068532859376786292772)) (node (lf 53331750412361) (lf 837765196658720814) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 119855224062042) (lf 7449731119) (lf 7449731119))) (node (node (lf 83417800140907063963435012) (lf 86870345089054) (lf 6493947550754970746902) (lf 83417800140907063963435012)) (node (lf 64325255864341) (lf 112156629106716) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 119854284357684) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443580601) (lf 1022431474689376278) (lf 16443580601) (lf 16443580601))) (node (node (lf 981886983952621706) (lf 6442876933) (lf 122056529362970) (lf 981886983952621706)) (node (lf 12819308705) (lf 86867861471262) (lf 12819308705) (lf 12819308705)) (node (lf 9224371956933029675162) (lf 954865381221711930) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473693) (lf 1044959920468590648) (lf 3473693) (lf 3473693)))) (node (node (node (lf 57349) (lf 3211609) (lf 936852085981970444) (lf 57349)) (node (lf 783718705347707014) (lf 116556554731527) (lf 1044949473497514064) (lf 783718705347707014)) (node (lf 1663051) (lf 918828890305691692) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 126451354222670) (lf 892971) (lf 892971))) (node (node (lf 81605370723245044590043142) (lf 86870478536732) (lf 6051207677487115059220) (lf 81605370723245044590043142)) (node (lf 8707709976289488437388) (lf 981879282806915100) (lf 122058408656952) (lf 8707709976289488437388)) (node (lf 1728595) (lf 981880384600621102) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 126452293927014) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279848181766) (lf 981879285692973100) (lf 972865490509299734) (lf 84023517546408279848181766)) (node (lf 31339772813353) (lf 1035944469373550620) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 1035930175722176566) (lf 135804250415303) (lf 135804250415303)) (node (lf 208915598884972) (lf 12617777251) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10551816850382935736334) (lf 116557158711350) (lf 990896381961420826) (lf 10551816850382935736334)) (node (lf 97322144410151951708749891) (lf 8486340030305348829214) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 193520556769360) (lf 963872583295090746) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309863) (lf 127555966140515) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3514795) (lf 7305586271203111387150) (lf 1187973)) (node (lf 11342766245) (lf 119855693938778) (lf 936852087592583204) (lf 11342766245)) (node (lf 12248998395249496195084) (lf 981879285088993324) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958059) (lf 116556689047636) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 117656804573212) (lf 972865490375082004) (lf 5436219409)) (node (lf 96218744414351) (lf 117653515960348) (lf 122059079778374) (lf 96218744414351)) (node (lf 14698569923) (lf 6442893364) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 1022425976460066828) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 95666437521454) (lf 990893083158052886) (lf 5973155865)) (node (lf 105016045559963) (lf 125351037239324) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777753) (lf 981901273039798326) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 103365099675684) (lf 3514795) (lf 3514795))) (node (node (lf 122606218043535) (lf 9060728886) (lf 103365234393126) (lf 122606218043535)) (node (lf 125908377182403) (lf 963857189192777758) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 1035930177198932026) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 124809469624400) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 8559955859918876213260) (lf 1138823)) (node (lf 1351717) (lf 112159246647372) (lf 1044936279357980728) (lf 1351717)) (node (lf 127008023060679) (lf 6862972516317008347180) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288167) (lf 112157703012428) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624254603) (lf 3408241) (lf 891800696679612430) (lf 13624254603)) (node (lf 11611234443) (lf 126452159528965) (lf 1044938478783889446) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 918829986595913774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 117656200806486) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 86870478929950) (lf 1044938477575929876) (lf 14161191059)) (node (lf 11879686313) (lf 918836583665713180) (lf 122060556402776) (lf 11879686313)) (node (lf 121510599237781) (lf 7516831796) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023639) (lf 124809334915092) (lf 2023639) (lf 2023639))) (node (node (lf 85232590831888008332066826) (lf 8925921332) (lf 1044957169407819798) (lf 85232590831888008332066826)) (node (lf 34638307647519) (lf 783713200205316126) (lf 34638307647519) (lf 34638307647519)) (node (lf 1558312547387064394) (lf 126451354222646) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293461) (lf 1022424879364341808) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1220741) (lf 3457359) (lf 120957017620492) (lf 1220741)) (node (lf 1368103) (lf 9060712526) (lf 891820489096872004) (lf 1368103)) (node (lf 7047094345) (lf 1026915279751790636) (lf 7047094345) (lf 7047094345)) (node (lf 13282128667113555558440) (lf 117656200593486) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112711552868493) (lf 3441021) (lf 855787292823371790) (lf 112711552868493)) (node (lf 103915460059277) (lf 86864908501020) (lf 1044938479454978096) (lf 103915460059277)) (node (lf 62127843434513) (lf 95665028448302) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 125352782102624) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108257235091) (lf 86870479323166) (lf 990876590483390486) (lf 117108257235091)) (node (lf 93091568007182266614972436) (lf 116553870327836) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 8456503348) (lf 48934106488855) (lf 48934106488855)) (node (lf 1777849) (lf 1044959918186889238) (lf 1777849) (lf 1777849))) (node (node (lf 156132597514252) (lf 126452897726516) (lf 846773497304055834) (lf 156132597514252)) (node (lf 1564833) (lf 86869740519454) (lf 1564833) (lf 1564833)) (node (lf 121510733455565) (lf 1035930175722340410) (lf 121510733455565) (lf 121510733455565)) (node (lf 3490079) (lf 107764756799556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598023) (lf 3342681) (lf 1044938477039058956) (lf 598023)) (node (lf 1035923583015338118) (lf 117656670666838) (lf 14899970208) (lf 1035923583015338118)) (node (lf 5167996939) (lf 94566322126892) (lf 5167996939) (lf 5167996939)) (node (lf 811083) (lf 8456634446) (lf 811083) (lf 811083))) (node (node (lf 96217938911371) (lf 3489890309) (lf 990874391325884436) (lf 96217938911371)) (node (lf 26941189316623) (lf 94566321848348) (lf 990906279579484216) (lf 26941189316623)) (node (lf 5704933395) (lf 95665833902126) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 1022398488668962828) (lf 2023669) (lf 2023669))) (node (node (lf 118208171532435) (lf 1026915279751708679) (lf 846766899965755414) (lf 118208171532435)) (node (lf 1405154423445192728) (lf 981902372551442460) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122609976631447) (lf 963882476215304246) (lf 122609976631447) (lf 122609976631447)) (node (lf 14093884496544902529086) (lf 138001461280830) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521357582479) (lf 8926265398) (lf 122060555894810) (lf 88521357582479)) (node (lf 13624729795) (lf 7896125284738862252062) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 981886981670387770) (lf 827491) (lf 827491)) (node (lf 3506477) (lf 138003474792510) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1253521) (lf 3457381) (lf 999881590177972238) (lf 1253521)) (node (lf 11879653541) (lf 8322285573) (lf 999913477492047908) (lf 11879653541)) (node (lf 12249124497688531337228) (lf 94566456492076) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056363) (lf 116556554960980) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 126452897726492) (lf 6789140490831622602772) (lf 14026940559)) (node (lf 8781505959783715651750) (lf 126450682724380) (lf 14899970236) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 8321941556) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566549) (lf 124809469067276) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 918829986595848197) (lf 972880883672088598) (lf 14563877015)) (node (lf 105015911276699) (lf 8456503324) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332425) (lf 1035945568885194806) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 124809469263908) (lf 3227913) (lf 3227913))) (node (node (lf 8191075032088930599054) (lf 954865384510095418) (lf 1044926383753330726) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 981871587702292510) (lf 125908377247941) (lf 125908377247941)) (node (lf 134705812644005) (lf 102263038115898) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309881) (lf 124809469689944) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 548871) (lf 3506491) (lf 846754804666581004) (lf 548871)) (node (lf 10805829785) (lf 102262098051079) (lf 936845490254381104) (lf 10805829785)) (node (lf 8412670172896167501956) (lf 86869875097630) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003074085041039229092) (lf 112158508171340) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1646761) (lf 3178857) (lf 7969687072256372719630) (lf 1646761)) (node (lf 15637881001) (lf 9060728928) (lf 999895885439959078) (lf 15637881001)) (node (lf 121510062301381) (lf 1035922480751755308) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389533805) (lf 981902374967394390) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027071633) (lf 8321728517) (lf 846773496901402644) (lf 14027071633)) (node (lf 1450033) (lf 112155286749212) (lf 999913479236878398) (lf 1450033)) (node (lf 12544308436063486623812) (lf 102261024309300) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007269) (lf 1022418280012775438) (lf 2007269) (lf 2007269))) (node (node (lf 14563942553) (lf 95666437881902) (lf 7969849206241004863510) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 126451354222620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691760790363645214744) (lf 119854284357686) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 124807187578918) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3293511) (lf 846761401736445964) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 116557158711374) (lf 118759873577048) (lf 88253503491431971867082756)) (node (lf 1035945575462789254) (lf 954857684640104492) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870068535266394278) (lf 112158508449868) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624369291) (lf 3391859) (lf 1044923084010487822) (lf 13624369291)) (node (lf 12550758539) (lf 8322416645) (lf 122060555993126) (lf 12550758539)) (node (lf 12322920481182758551622) (lf 95665028251694) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584211023) (lf 119855223930970) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 86870479077406) (lf 999903580813508628) (lf 14161240211)) (node (lf 3959857203) (lf 102261024309276) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 116555749425204) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798361) (lf 1022407285433204758) (lf 16577798361) (lf 16577798361))) (node (node (lf 120407194820747) (lf 8926117940) (lf 103364831690778) (lf 120407194820747)) (node (lf 12819325103) (lf 783713204902936606) (lf 12819325103) (lf 12819325103)) (node (lf 122610379350219) (lf 8456732726) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 124809469362224) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3424597) (lf 7010510422517748121612) (lf 188423)) (node (lf 88858040197222780681601030) (lf 116557293027412) (lf 936857584882286662) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 8043618180232095678508) (lf 15638012103) (lf 15638012103)) (node (lf 15638257833) (lf 126450683084878) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 3383707) (lf 990896381156114446) (lf 1171471)) (node (lf 103915460010125) (lf 86869740339228) (lf 999907980739133488) (lf 103915460010125)) (node (lf 101553901283135817486237712) (lf 954858786836348974) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007733) (lf 8456732768) (lf 1007733) (lf 1007733))) (node (node (lf 1237015) (lf 837764092583575557) (lf 792721505414152214) (lf 1237015)) (node (lf 65425170178103) (lf 126450682937372) (lf 65425170178103) (lf 65425170178103)) (node (lf 12618104419557713788950) (lf 8322416692) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1007707) (lf 138001327013914) (lf 1007707) (lf 1007707))) (node (node (lf 34636696870935) (lf 8926494772) (lf 936852086921494554) (lf 34636696870935)) (node (lf 1548449) (lf 981871586225602590) (lf 1548449) (lf 1548449)) (node (lf 14832795852) (lf 8486457139288823463994) (lf 14832795852) (lf 14832795852)) (node (lf 3260709) (lf 124808529936464) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3490139) (lf 999913475881435148) (lf 598041)) (node (lf 7046766631) (lf 117656200593415) (lf 846773497975144484) (lf 7046766631)) (node (lf 14698520779) (lf 963864884700430380) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 981901274516242516) (lf 1941731) (lf 1941731))) (node (node (lf 783713206178758790) (lf 102263507337244) (lf 747685509006147604) (lf 783713206178758790)) (node (lf 91277957943850287122169870) (lf 95665028186140) (lf 882809993186279486) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 95665834033198) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 1022408384273760268) (lf 2023635) (lf 2023635))) (node (node (lf 963857191810515078) (lf 94566926385196) (lf 990883187553255446) (lf 963857191810515078)) (node (lf 34638576115739) (lf 117656200593436) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804116066455) (lf 116553870327862) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 15235514528) (lf 3195139) (lf 3195139))) (node (node (lf 87421577519247) (lf 126452763508790) (lf 855774099891798052) (lf 87421577519247)) (node (lf 55531042086981) (lf 86869740732446) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 102262903668794) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 124809469542470) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 6124985642184786214924) (lf 286739)) (node (lf 11208532131) (lf 102263507894330) (lf 1044931881311469616) (lf 11208532131)) (node (lf 56630687948871) (lf 1035914783230836766) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 963882476886474828) (lf 1892455) (lf 1892455))) (node (node (lf 1812045835) (lf 3342697) (lf 738678309348737038) (lf 1812045835)) (node (lf 3959791659) (lf 125352647884805) (lf 990893084231794726) (lf 3959791659)) (node (lf 121510062301325) (lf 95661135921198) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 117656200675414) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 8926511132) (lf 990893083023835156) (lf 1543675923)) (node (lf 62125695672337) (lf 119852807667740) (lf 8560181070686570725444) (lf 62125695672337)) (node (lf 12544308436063486509076) (lf 102263037575220) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800679) (lf 1022431474152505358) (lf 8523800679) (lf 8523800679))) (node (node (lf 17044376608787) (lf 95666572230702) (lf 999906879482658838) (lf 17044376608787)) (node (lf 1564735) (lf 8456634396) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 7516979254) (lf 14564384981) (lf 14564384981)) (node (lf 3211535) (lf 124809469280294) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3391821) (lf 828750301762093068) (lf 1597603)) (node (lf 125905692565667) (lf 125353386082382) (lf 882809991307231294) (lf 125905692565667)) (node (lf 5436416071) (lf 94565516607532) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 116556554731598) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 24740957921293) (lf 3252619) (lf 999890386271125518) (lf 24740957921293)) (node (lf 24741897609229) (lf 8926511216) (lf 855787295105073200) (lf 24741897609229)) (node (lf 1712209) (lf 8412553062806469427246) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 1035947769384976474) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004497941) (lf 86868935032839) (lf 999913476418306068) (lf 29139004497941)) (node (lf 102266595197074) (lf 102263037575196) (lf 102266595197074) (lf 102266595197074)) (node (lf 9003002018649834406036) (lf 117656066375732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007257) (lf 103364160151574) (lf 2007257) (lf 2007257))) (node (node (lf 837756402512576650) (lf 117653515960325) (lf 936836693758705690) (lf 837756402512576650)) (node (lf 105015844126878) (lf 918821190502875166) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610245066907) (lf 918836586081779770) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 1022424879901212728) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1237127) (lf 3424599) (lf 7010591487311040937996) (lf 1237127)) (node (lf 127004935774371) (lf 116557293158484) (lf 972891879459455056) (lf 127004935774371)) (node (lf 14564335817) (lf 837764097147093036) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 125351842578510) (lf 909421) (lf 909421))) (node (node (lf 81604190059559036492267526) (lf 3506559) (lf 990906276760911886) (lf 81604190059559036492267526)) (node (lf 8707655931444491223180) (lf 94563234840604) (lf 936852088934760504) (lf 8707655931444491223180)) (node (lf 14027423888) (lf 963865986225324078) (lf 14027423888) (lf 14027423888)) (node (lf 974947) (lf 125352782299236) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 94566926106668) (lf 882793497961725974) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 963886874261880860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 981886979388424246) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436586065756268) (lf 124805711134758) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1288063580369010710) (lf 112159112134710) (lf 1044938477978583066) (lf 1288063580369010710)) (node (lf 1450145) (lf 86869740535838) (lf 1450145) (lf 1450145)) (node (lf 122610177982622) (lf 963872581281824826) (lf 122610177982622) (lf 122610177982622)) (node (lf 3211559) (lf 14899708003) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253511) (lf 3408225) (lf 6124994650483552600078) (lf 1253511)) (node (lf 3825606697) (lf 119855693922394) (lf 990893084097576996) (lf 3825606697)) (node (lf 1679437) (lf 981879283209945132) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 1035944469373648980) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 5234720773) (lf 855771900063236116) (lf 5435957263)) (node (lf 105015240155279) (lf 112155286732828) (lf 122058542907454) (lf 105015240155279)) (node (lf 14698602707) (lf 5234933812) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 124807187365900) (lf 2056371) (lf 2056371))) (node (node (lf 5972893719) (lf 94566456066053) (lf 999895884366217238) (lf 5972893719)) (node (lf 11585104751532957843482) (lf 119854284357660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076770979996205891734) (lf 7516831798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 1022408385884373028) (lf 3326211) (lf 3326211))) (node (node (lf 122606218076303) (lf 8321941509) (lf 1044925284241702948) (lf 122606218076303)) (node (lf 97926681115943860034904068) (lf 954849989938020382) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139018789) (lf 1026922977944174650) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 124809335406672) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7231790286609372577804) (lf 1204357)) (node (lf 12013854883) (lf 1035940071326973957) (lf 972878685319921720) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 86869875228702) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 981896876469731404) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9597722763) (lf 3506539) (lf 103364831592462) (lf 9597722763)) (node (lf 11745468587) (lf 126451354222597) (lf 972880884745830438) (lf 11745468587)) (node (lf 130306960629901) (lf 95665833541678) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 1035945570361720918) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 86865042718725) (lf 972880883537870868) (lf 10134659219)) (node (lf 11879702701) (lf 7516635164) (lf 122060556255302) (lf 11879702701)) (node (lf 121510330785941) (lf 116553870327860) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798647) (lf 1022413882368851988) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437539397651) (lf 95665967710215) (lf 999913476552523798) (lf 32437539397651)) (node (lf 34638576082975) (lf 774706005648179230) (lf 34638576082975) (lf 34638576082975)) (node (lf 14564368537) (lf 125351842578486) (lf 14564368537) (lf 14564368537)) (node (lf 3195157) (lf 124807187660848) (lf 3195157) (lf 3195157)))) (node (node (node (lf 303109) (lf 3359055) (lf 891800696545394700) (lf 303109)) (node (lf 1026913085091496068) (lf 7516831751) (lf 120959031050302) (lf 1026913085091496068)) (node (lf 5973286981) (lf 94563234922540) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227529) (lf 1035945568885194830) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 990888684574605326) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 8926511228) (lf 972880885416919088) (lf 11068532859376786292748)) (node (lf 62127843434569) (lf 918829989817319470) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 119855224160346) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 86869740339207) (lf 846761402407534614) (lf 83418980732527781374738436)) (node (lf 11363446580124630417428) (lf 112157702848540) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761367) (lf 125351037239348) (lf 1761367) (lf 1761367)) (node (lf 16443449529) (lf 124809334931478) (lf 16443449529) (lf 16443449529))) (node (node (lf 981886983751221386) (lf 125353251864628) (lf 1044923084815794202) (lf 981886983751221386)) (node (lf 1564857) (lf 1026907583170379806) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029609626) (lf 963872580610670650) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490077) (lf 104466221916222) (lf 3490077) (lf 3490077)))) (node (node (node (lf 139271) (lf 3227993) (lf 972880883000999948) (lf 139271)) (node (lf 8486285992611741450374) (lf 116557159055444) (lf 120960775880792) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 918828890439909420) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 126452159529038) (lf 909411) (lf 909411))) (node (node (lf 87420906365067) (lf 94560953008133) (lf 846759203250028564) (lf 87420906365067)) (node (lf 1433647) (lf 94564442800156) (lf 1044938479991849016) (lf 1433647)) (node (lf 5839167571) (lf 1026916379263762478) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 8456732784) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 94564442800133) (lf 120957017702422) (lf 84023517546408279781031942)) (node (lf 31339772813337) (lf 116555749425180) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 102262098051126) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756268) (lf 15235252384) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88521357615255) (lf 117656670355510) (lf 999903581216161818) (lf 88521357615255)) (node (lf 13356277955) (lf 837756399626174494) (lf 13356277955) (lf 13356277955)) (node (lf 23623114840) (lf 981886979791339578) (lf 23623114840) (lf 23623114840)) (node (lf 3375405) (lf 127558584074344) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3375461) (lf 7674521152677973508110) (lf 1253509)) (node (lf 11879653543) (lf 126450683084805) (lf 120958896865316) (lf 11879653543)) (node (lf 100344827885064449117683724) (lf 1035922479141093420) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859787) (lf 1026937271595335764) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 6442680325) (lf 120957017686036) (lf 9731956877)) (node (lf 105015105872015) (lf 119852807651356) (lf 122059750867024) (lf 105015105872015)) (node (lf 14698569875) (lf 125351036895284) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 1022431474018287628) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 95666437537838) (lf 999900282412793878) (lf 10268893333)) (node (lf 103916399648939) (lf 126450683084828) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287348821) (lf 116554675683382) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 124807187562532) (lf 3383707) (lf 3383707))) (node (node (lf 122608365592727) (lf 918836583665713157) (lf 855775199403425830) (lf 122608365592727)) (node (lf 117111747322053) (lf 963857189998084126) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307766132933) (lf 1035930177333149754) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178809) (lf 122059750334544) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 720658413146783756) (lf 1204359)) (node (lf 29140078338083) (lf 112158508154885) (lf 104466222415934) (lf 29140078338083)) (node (lf 127008023044291) (lf 783720901484331052) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 112158508318796) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3457393) (lf 936836692953399310) (lf 10403045515)) (node (lf 11745452195) (lf 126452897906790) (lf 7674701309857208188966) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 954858784151748654) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307430383788) (lf 117656200904790) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10403111059) (lf 954849991481524254) (lf 7231979442191768993812) (lf 10403111059)) (node (lf 11879686289) (lf 102259816349724) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771141) (lf 8322138164) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 138003474448404) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957988797898440714) (lf 9060139060) (lf 738678310154043418) (lf 85232590957988797898440714)) (node (lf 69823216672815) (lf 6862972508620426952734) (lf 69823216672815) (lf 69823216672815)) (node (lf 1558312547387064346) (lf 126452159529014) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3326229) (lf 1022425978875985968) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3490127) (lf 122056529248268) (lf 1351813)) (node (lf 30239724216359) (lf 8456355845) (lf 936856485370658884) (lf 30239724216359)) (node (lf 7047159881) (lf 94565516623916) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960348811304) (lf 119854284357710) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 774698310208405636) (lf 3473789) (lf 936852086116188174) (lf 774698310208405636)) (node (lf 103915728511141) (lf 86865042718748) (lf 7305766433879904206896) (lf 103915728511141)) (node (lf 62128917192781) (lf 95665833754670) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 126452159529056) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83572884127876) (lf 783720902088310828) (lf 999883789738131478) (lf 83572884127876)) (node (lf 11363716796102272647188) (lf 117653516173340) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 65426915254295) (lf 125351842578484) (lf 65426915254295) (lf 65426915254295)) (node (lf 15638143161) (lf 124805308432410) (lf 15638143161) (lf 15638143161))) (node (node (lf 1279038238836817932) (lf 7516618757) (lf 7010555466210603302938) (lf 1279038238836817932)) (node (lf 12685090977) (lf 86869874737182) (lf 12685090977) (lf 12685090977)) (node (lf 121510666338508) (lf 102262098214970) (lf 121510666338508) (lf 121510666338508)) (node (lf 3522847) (lf 124807724630084) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204817) (lf 3359067) (lf 7674701295563557027852) (lf 204817)) (node (lf 1384489) (lf 117656066375687) (lf 127558114082920) (lf 1384489)) (node (lf 5302214723) (lf 94566456344620) (lf 5302214723) (lf 5302214723)) (node (lf 811051) (lf 8456732750) (lf 811051) (lf 811051))) (node (node (lf 6420178585566483398790) (lf 8925904924) (lf 999881590580625428) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 94566456066076) (lf 999913478834225208) (lf 34637904994319)) (node (lf 6107619411) (lf 95665968119854) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 1022399588180606988) (lf 2007267) (lf 2007267))) (node (node (lf 711652314142883974) (lf 1026915282100977708) (lf 999889287296352278) (lf 711652314142883974)) (node (lf 1405154423310975000) (lf 117654187327516) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 118211661586583) (lf 112156629106742) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832141374) (lf 124807724400708) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 105014166282391) (lf 6442893319) (lf 747687708834709540) (lf 105014166282391)) (node (lf 14161600707) (lf 918821192918990878) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 981886981804605498) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 1022425980218163268) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384593) (lf 3506533) (lf 8559964868217642598414) (lf 1384593)) (node (lf 12416524453) (lf 8926494816) (lf 122060555976740) (lf 12416524453)) (node (lf 121510062301387) (lf 1026915280557473836) (lf 121510062301387) (lf 121510062301387)) (node (lf 1663147) (lf 116556689178708) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 7516422149) (lf 846766899831537684) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 7516618780) (lf 127558114312296) (lf 8781442908838841073806)) (node (lf 46734814781461) (lf 8456159284) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 1044959917515800588) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 918829990421299246) (lf 120958896750614) (lf 10805780629)) (node (lf 102816351084699) (lf 1035953265466703900) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287332377) (lf 117655261069366) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260681) (lf 1044959919126413348) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627843104918) (lf 102261024309253) (lf 828759099197292592) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 981871588507598878) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474179749) (lf 963882476215320652) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 14899970147) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p37137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xca41c9836a8fff23143ff875d8e8a1d74369836aa8fb4dcc45b547b8d820c1c17e547989be1672a3bc74903361682a3ac8bb10dd20de45b88c7106d4fde2ef93f6a8e71c3c355875aa8e303ec070546f8cee1bc42dc546d829a0d42a35c40f0c25506e439941aa8d31b8c195852b07e200c2a33c4bf0bb1519634b80b326d5518e2268088a84b119c27485bd0b714c9e3a69323070e4c9c195832d28491eb645987aca8c31dfc03553238e9a19fc15282a726451fe645787f89127224c45d8838a8bf216c3fec86b0ff9517635294508eef1ddc3ad545b8d4a1d6a44ac8950cc5508e3a686f506560cb4a1185baa8b31d342da86f507111dc63b888b8a7eb12cc36147778e8e231446487770ee222dc43093f50ca61d52a03c74708b61a4ca0354578e9a0a841d38384a8ab0a84340545387fa1262a28c74710e6506c42f875b0eee1b149c7544f918e217aa0dc7470b42167c32c941aa6cf1d340d6846d26ce513a3b0c7450ec1513e3a682a7035a0e1aa26c081010a082aa25c82f0ee221bc2ec5449877a4c2aa23d36d106d51160a6918aa7171c4c3af48738e86231446487770ee222dc430938a8eeb1dd443953db80d64f6c1af5443823e059aa20c6a50e261d6a2a3c5770a8d50e634a94390eb550fe27584ed006115c63a681a9282d15ae2b886e70ad550f635987450e260e7c3ae474f8e8a1d3c9fd943b8e8a1c3c355875c8c2f177c30b47598dfa1d62a1cd3fb0ea950de13d82750c0d50d62f385eb04ad22463bb88910cc51d5e3ab94338cc622dc4638890a86320d443a87dc90cf1dd4433542f8d2650b63a294290e9e50ae45b877710be23149ab542988c21ac43a286c50d961d6c267859ca84f22ec430542588da508e2358030a84311a42328030899f133c430541f805a06c2a0ec62f0c294fe69fc88caa8371b443ad54198bd217ac018541789de17242dd54158e221d6aa09c8bf1067228441954118d1612cc22b80b308f1503e360940d917222ec44e540ba656226aa04c69d2771501e464877110c223143bb88b70e9e1b2c2ce54058d4a500e3a2875ca8030a8418053ff8bca1a6c9dc53fd86121b0a9fdd3e711894fe6458888285cb0a3418482e4a66b4cd433153f7881e185a769c74705220e640cc8ed30ec54fd63a3859d0d961d4a9f9c32906d54fc632a86610d860b6425453ef8d0e4fb63a1874e8eb71d143ad53eb8b3a11e442f88c710594fa642f93e7918e22da3f0c8a10fc14f963f088a111994f8e07380e5004a01f40b053e184aa1adc12c53df80a2095435b9392a7bb0d7403593db8ff61dfe44c877ea7b30f5c21153d7807e09d41078236817f00ec16180bea7ab13bc2da53d3823a046c37b53cd807a1c240a2524f888613322a8c54b0aa21bda924d3cd249210bc92753d1a7a247fc139920ea7a309bc138921ca79f10fc21d9254a79b10c421d9246a79700f40c08088a793179c3108680a78f083c11a53c5a46210cc91d53c384ee09d416653c18d3219329dfcf61085e3d8a9ded3bd249a10b492253bd886610e491e53bb8852109c220844309314ee63a6829b0d01477e131826923bd4ede133826d23bd4ed6138826d23c14ece028827901114ec61378358a75f16c434053ad8232060409f53ab8e964e5c06093a9852e1a7423386808ac315842ad86f6a74f110c26853a580a6111c04453a38c8608da9d0c03b27354e7e27481b0a73b0b1c9cb539b823204fa9ccd39701821a741665397807602fa3e1c8b50f854e460289390a72709d49c95395876a0f241df92aea72701441078258a723096400c8088903f22cc40f538f916e1d5a9c6c7430ffe201c3bb8775116e219c9c5c59f0b421b2c9c4c6530ead4e1e1b0836301114e163a2871307421d8a9c1c451011119463288757116e1ddc3ff88a506d6197c36d46518ca2195436d836b115222c4401538183524dfe1d4934aa6fb045c0a1477387ce1c0405985dd0bea21ec3b987d910624cfc330847aa6f701f42cc4897906a198c3ba8896a6f3135c2bb8544a6ef068c0d38030a6eb13bc3a585bb08d6108a9b9c8c70ffd4dc63a283290e260dcc9a1875ca6df4d442ea536d918e21b2267c771119113262648081099d4dae258936988ae11e29b3c6f50b754c8699085baa6cb4b9c829847125d54d8e25885d8a6971d3414d838b07094cfe34b933e9da74d0c1b74d9d9da636743bb88b726963b4299dc5dd0e061a4499d53618266142a6cec8c51b394d7e06381faa6bb15dc2ea46058bca18129adc7a5115e1e429acc74b08ce16e29abc7450d6211843ad86d10b394d563a2839b03260a3c1b75353844a04cc87f5351a65621b29a7c14d039d4d2e3a2934aa69b17941fe860ca697350c37f8752a6931bfc34a8750a68f1d149a353418e8a4d029a3c75f0ec21b143278750a68b1d140c99341a6821ddc45b87530d8a1b343af836d26872324400c8bb10014d063a287ff118a0db4369875ea67f02cc15c533d864e0daa99dc2250be94ce625885d4a66f1d1442f88610eee1dc445b88c90e9e193c3ad4d9d8e8a367299ac8bb11254cce1948370a6630cac12c532f8e8e13642ce532d87ae1104383870908054cae46388c49b3b3674389875b0d623952994c775119d4c9e2dc86f5070d4c9605981bca64716e4990c4f509ee00c2214c3dd08514c7e22b840f094d) (ReplayFast.packedGroup 6 0x17c62ee85f0826b00d409a46138bbe184a114c037045108ae01b822a844f00dc11343eb80720faa1f4c03907d10fb601c83ec817300cc05c40b5806602d205bc033016d054e023815282a3011c0a84157808e055a0aac04702a9053e023814e827300d409c40cf808a033a069c04501a5034602280d081ab011406a424980920922125c0490495091e0248246827700d409d43ef80720fba09bc035026d21e63a493328827012c209441580961052208c04b0821105e02584168ebf1d143af47b191761ec2417c8bb105d211645d884490eb22ec43c4781918e1e02425c8c710951eee46387ba8ed722643b54819913220623e9c8990fa51f1e44c87c68f1722643c5479391321e4a412c89910491da64578768904722bc4454817915e205a3e8c8af0fa11e9645787a48f3322bc3cc480f915e208a3f7c80f0fdd1f7e40787de8f7f203c3df47b9901e1ee2424c875109120d643a88348f7b21d43de47b790ea1eda43dc8a1112921ae450889e87ab22c41ea47e991621fa2423c8b1108d2076458887a901b203440e485d901a223a415c80d10b920a64068828902b21ac44647e790d61f9a3eac86b0fa91f2643587c88ecf22d43b34811916a20523b2c8b30ec91f3645987cc8db722b436d478391561b6a3c0c8a50db5118e415846287ab20441ea406b8f0601aa3bdc78100d51de63bd806a8edf1de403540138ede004a3b5c76b00251db63b680128ed31da400947678ece004a404c809101e2344a01541d8d46177ca0e48618736066c1b686d90e8a0dbc33086d30cb6500c46488bb10c2168a1b5c74906d50dce3a4837286db1d241b643718e920dc23aac7430ea916863a385a08b3b1d1c2ce459f8e8e167a2d1c7470b4517ce2ee85f28beb17742fa54dd80a65372a6dc04d29b553362f494cca93b013ca4e5471809a51c29efc27527bd4f8602893e0817f040405f54378bca50da9ecc05327b1510e0279442a9df1ac4a0a54178e96505a9eac74b27a94f1e13a93c6a75b00f49d6539b807a4e6a9d0c181274153b604c939c84ab014412a425780a2095a12cc05104b10976028825c884b014c212442380a6108a210c0530841109e02984268853014c214425b80a2096a11ac03f04694cc602893308b6f1d2c2db45b58e9616d21c4c74d071116ee3a585ba8b671d2c2d945b98e9616e2061c03b0185030601d80c0843717ac10d43e18bd20f820a1c03d028504fe01e813e81c7013407140e7809a039a315c5e70c554df601e937c82c3013c0b04163809e058a0b3c04f02cd0596027816481cb013407240df809a037a070c04d01c1031601d80c4828300f40a0415f809e057a0a2c03d0289181e2f286068c17179430546298bce18a2313c5e70c4d18962f38624846700fc119423b807e08ea11bc03f046d08e601f82388803010420043ff80820ffa202c0410809100e0208402880f010420343818e9a0e021c1c74d07050e163a68384870f1d341c353498e864d22304c5e50c1118362f2860ca84b1d2ca1254c5807e5312a37c74b28dd50d60289434a65b010499647658eca004aa75c0f527b953a606f80a129cf028c34054e58b5206caa71d01f21a606e489954e18dee04a499454df8cf20a9c15286f709e313c42798030a65319e433b80a9283120fe94192a9069245aa3b1c7450d6212a43b19329107d53761ee8422a9b7028c07053e58d6603349c293e505d15366348822505695346a6880530ad5535e2f58679046e0b3aa6ac457096212a2a69c70f0e223a5aa68c71d0ad615b41ef8422a99f13cca6554cd888a112c1f054cb8b2615baa64c70909d21bdaa63d1ed21f20ccc90d54c580e2008411b514fa136453c0e291aaa98746cc8ab81c5214551d600e801f036121f6404880f10f918562ef86af0e2e185245cd4751171185612286148ea31d0c3a854c182e24f729c7c6fb0d1a1d0c9c754bf8df61a349f654bda4da45741a492628fb722843ed54bb88c24cbaa5cc1b91e7d4cf68d190e9037240b23a9c7430ea5439e148933ca057468481581b921cd4f9e26f859e8ea31d443ffd3e70ffd52dea5b92f0907b228441e54b78bde4b9aa5ad0310372469a2a6c54d0ded52ce19786f6a9631d24148839106d521f6468943a8fd721f445087ea8fb321ec45887d8a95f08947bb54a1a94201aaa56c2eb05de0e22441c03d008214c42ba85d49077220c458883aa957163c2b454a9914221f2a53c6ab0c251df6457877d00d52106420806aa91701aca458226a94b21ec45888bca947153c2ab82028f4322cc3d048a79176229c36d4a2b894a14f45154797916a1e5aa50c7870ef5527e0878150a93b05f40af549b864e0ca467e47f391621fcaa4cc703115322c445486da90af22bc42b478d91661e32a4bc3911b4d1e1e45a8786a92b0d249ee5493830e04140445491872a0e64654548f820e0222a46c8430a15522e3e1877aa913162c3bfc06b0efe2162420c77d115e2102a43c04d06091f1645787c4a90b2a4c54a8088a71303f404441b5831202220d9c1b5004a06ca769c6b30e223b4a29ad32f0dfa4e22296c52d0dc214d2a41c3df07ae14aaa36c32d065650829b6c809101e21a242fc5d926da217a449c71928d9213e458884e8cc71a9c25986631126129aa40c875107d51fe4078808910b228444253f38e920e549f948c58e92)) (q (ReplayFast.packedGroup 6 0x1a5487382e7047e0c52b13c5770266589626b850aac4703fc062562182f20592b0fc7970f4558763599402ac37071484c56198fd20ceab0bc133067558561c4832d02cd584e0a6914cac23389cac68ce6909715dc4258546ac1f3b14ad28e48ac1b070c2be88cf118257acb05d5931a91582673f8c8b2c0f1bf4a885603a8c2580ab02cd391d72089463c560390b2161ab00d4df070157fe3498754abfb047c0b0484b8bae212c43655fb8da219642ce55f99b7e12c46d755f7843a0f8c30655f58e2615f2af9d5eb0af957c60e185d0abdf04cc5c755ed844a1c0c2f955eb8742222aaf4c66106e5579e1d1875eabcb0e8c3598760abc7314c3aa55e1871655e2aefc6fd0ea5577632a8370abb719543aa55d9852e0c02aebc2970d0157560cd8370aba7089419c4c538d26314aae8c68d0d2a31faae7c1952b9b13642cf55cb9a26563468e55c9906e5632ae3c3790ded57161228892ab871f943fc835eab834fb49fd875eab7f211446455bd8d622f92addd4df070d56e63839436ab6f19742ce55b5908a2132ad9c6931c3956c604b8030ab5f1c6c31555ad8d5656744659384ab571bfc37e8d2699c71acc67155a98dfe4fb2430d38d10c1569e9c295a50d6632f2ad2c6b1270956061949580ab4705dc0af4c538d2a314aad0d3f90c29567e3898534ab3b177c38b88a8ab370e4c6fd5599832a21cc3af53f18d6a4fc2acbc2a7070956561e391c4ab271bfc3a942e7819a1ad4173559182ce510c0908382ab1f1e0445b558d819a1ad4a6a5589829a1c642a3c4d70a8d56061928d0aaaef19fc168557388c2033435a84a8aa030ca41b653eb82fa05926b0c0ff0939355e03f808304152f36040840090830fc4295457d8afa21046c793eb179a13a4ac04bcda7d615f46d18841179a361c6d295012aee4c2c1cd83a31aae329c67d86ff2b1255cca0d8d612b17219c46094feab130634a2b83c724b955de1de925ca7d7363c2be8da327d616f46b0957729fe23043ba93631add561e03e84d2ab0b064c1b653eb979a361ca808bcd1b0e15f46d193eb0b85560e1e282fcab0316cc2338d6f099235842589318aaff05e40af457d9b1e368c2be8d78aa9f1e5c3bc53e38d3618324f4c6fd29fe4fa49f1484193d22f346d287091b4635e4420954e93d327a46d1557da6a2175a4f4c9e92aef1bfc67d534587364d124f4c5d113d235e4abb8d8eaaf70f043a053bb89d250942de81ad277555de6b787532aee2302abcc29b070127a66c7857d9ade2c5c6d286b113d227b467d86fd02661d4c45e88b711821fa499587b70eea1d6c0e085d70bb21b4c079857d0afe0cec19f826b27b955de27487b70eea17642eb84b10aea3584a1285bd031a14bc09581bb162d55d645c85d690831ac46b744c79082131a9f5d3eb2ae73694a0d887310ce51cc4608d9d2aca52fc6cb557186f206caab7c0a101cd55b604d93968a6b136429a556b881215a2a1bc71b286d55a646087b70379559e37e87110aee557c2eb55658c8653eaa80c7090e0e35e46d195011b2d558e1d3951ca66f4cdc2ce86530cb25542ab0c705115114d637e8535266e16744649558aabf21bc4368771265655769f6864f0eb5556e995859d2ab319643ad55018e02136434693ed116e513ca805557804e0cbaaaac62d08121892a1bc643286d554e433859eaaa3552c3ad554f8df21b8c3838cfb1b2e1a349f688b711824cac3db8761071e0e6c1d18d57194e0a841c4818d162e54fe09981baa86f189431486650d6e50dca9f8254aa9b13a4295554ba7f64fb2aa4c6b70c49551e1098232aa8b04cc28693ed2a87212446055418d3e1a02a9fc20f0c0d54f61eb8420a9d353fc25894e9118154ee9f6947d06d954e6273852a81b30a8c06c8300aa6f20441f5553584f60952a99c21704a954c6a13859caa5f1bf4a7f552d87d2203403543f98d320fe4302552b813e037a3abc4570ead54a608f952782f6057aa92c02d0845548e143864caa431f9c3bd551f830204faa8ec2a10701546e193836caa330cbc01381aeaa2f027c07354fb8d3253eaa8ad3d3027d544e3bd87e70625141e28393e2aa231a549f6550f89d216f41fe852a8a6b509c3b88534aa1b1d9c3c7550b82a654263d0876ea8a71a64a295471813e51c2a83c09f01c1541618d83190111540e2de84e90b6554069f5859ea9ff1a4c9f654fd8d321c2ca7dc3fd0c0922c625888b0a9ef0a44a7b54f9a7d24fb2a7bd3ed29eb51f41b754f381fa0392a78c107041553a63ba85d4a9af137ca67c45b0b391d5e3a182910ead532e13793dca9930a1432654ad88c21672a53c31f063a0222283c507293f211c4315479823e057a18ac77b0fce0c52a35c4ef0b6551a61488372a87303ec07253f1851a21ea9f5c195162d4f9e1eb8424a7cb1d943b753e388b64cba9ddc32d28d1198e22b8662a7571ad49f853a38e8e4faa9ccc27f274519463a18650a7170134a7453758bca535a9b8c743287114d63a18534a6431d2c990533380764eaa98fc03b2731439e1ce93e4918f1c54a3548bb80a64eea45ac05326e91dce34b877291670e549b848b18d5a4c7a457c159299d22b63a594c891571d34a5648a58e92439a450c047293d227e2ef94a691331d149f348958e3a532a447c74728f10b9635482e4911b013c9f1488b8e8a4e2a1b7c74906dd) (q (ReplayFast.packedGroup 6 0x137c99b558bab16535ab7cc6952aa15bde26f96ee918f177c46356f58396425ab79c17902c15bc637a85a50b5e4c8c1c456efa7da4fa4a5656ed864a1c643c056eb89721a1c9f696b3ad662302b74c02b04a92ba65748aeaadcf05ec0b256e5917e21ac35f56e380fa057aa11c5bb08da508ab70c4ef0ad15b7e34d82d0adbb115c25356db8c5a1afab57c571035219fc1c44ae9ad5e1a943ad88c90ee25ad457456d983520e0ab6bc4b908c2129ab6ac467282d4d36385934cada7500c32d836aada31c7c312487f8be211cc41a887ead9f190c3a056cd881e53bc46696cb907a129ab64c3e308e55b1ea56886711821d52b62c8330fb611ccafb82b4ad871a9434484bf0d7d5b06147836aad7f18b418386c0ad7b18b4a7e56bb859a0b4c18f80c0ad730fc41f0534f87424d3a0e7c7bd039d5ade2ff853090eb21d444e56b58d0e1d52b59c7750bb15ac634c849909421814081864b0c920222b57c71315c15ab63738740ad5706a4a1256a9a8161d6ab53c6872b515a961fe8532ad47502c35f55338c8e54cc31556a18242048cb4fc7330e4e1bda0acc02b004a0564873569da7a65a0ab4dc1632d33048c09086f6ad2f0a7cb4ac2532d271adc17e56918a3a5a0ab47d6790edd5a36281968b821e04e2ad7c6650ce61272251d5af0c99126e251866b09355a2624b84850d015a1e19582a5070d5a163fe879cacbf10b41e981372cbe0fa2b41c17f02815a0617c95d6acff1844124567d8d36181ab3dc34d0c22092ab3cc7a10f9a053c12381c305ae037ab3bc03301e61dbab3ac619084559ce30d8555084959c6336867f093d59be0c280f928c559b611183ecac8b111cb22566b90521eaab34c50307a60fa2b04c07d0181464e025804723251f06b0487c0accf04242695665891e134ab31c10309a1003e0a7800f048d59862238426aa07119ca8155d78d3a575ab2fc80d0f3d5976043807f09a1596e08f949cacb31474b1c540f8d0e503a248c4330ef9120624084910d01595e1358037008e05b4a30565582e6043c29e8152ac771664384871b0ded147e289851f0ded58263e68248abeb040c24584caa78b10acafa963b24764f1421e84392c1248cab29c5ff0805594609286f6ac2300b421055f5ac2248d4b1d95f4ac9f043c09b564d842608dab25c5fd046d592613a8254ac8f121c26956458c3e108ab21c6992c831c1c303563f8c3e1932b1ec119028158eeb0887392469584621b922f087648cc2159237090e584484c962d81fa1332b08c437245e10ec9199237090e10fc91d8437245e10c491883d7085610042ff91e70bda10ec919806908461334307861f020604248fb90332406083416e9610ac5704440dc8136ac230ac41249611045158a604c80c0ac231f343e0560f869208341255609a45e0f5cb0483fe8f1f1e1c3c755f5a47610e4afa922eac1b01f42685609890e48da069c08d01a557d628c9236abe317ec28f8402abc7025c07b80e08ebb4cac9b9875cab971b3c36b95c9a80657069a1836aab5709f411b540fa81e4fb2a31c04128c5569e88390ff0562404aaa2c4df09ae39a2a25c6d306d54f9e0769206a7730254068535181de424a962c43b086a4b12992c035007200dc88150e789e215b2556c6ff2a89130622093e68977083411344b5858208d222fc40309310b9e37d874e84871d84110d3510bb105260e1814905ce0e2c1108ec32c223b12110c2e7071605242e387092be2169411082432c5a389c72d8c890962512ca3242219dae2ab45588b8f1c52352464595e318a602cc45f88c110661f6c3db8775264a07042ec85d70322063c0958173087613042ba853107c611ec3308459267e088410f93e485cf05240e1857d05ce3b0c7628e1d07421c4c34995c10dfe34e2173c1c32be216a42be945702920b9caf588cd119220f43b895a72b26572a173ced71c5239746a48ce92b92564a0a4c1c30ba6052476181c30afa34e4b07814ba7f6564a0a4d5f10b7a16a40e1814907660f1c1c5814b048658a473e8d47191204cc17382a1071215f419683a1028643ba173cd471cfa1c14b154243838657d20a5c38b078a0ecc76b8b8f1cfe3524b048c8b2c1a56ac09988bf117a1edc3de81c10fc21fa40a582a107120c8c196833f028608fe15890e882970e2c6458d491cba070c67486b5019a0a342be8325073a0cec0e9834905d1052638e95f10b7a16942d385a90386515c2be81492bd6233c11f87750bae15d40a596291cfa396c6738d4719121c14099828d21cd052ea2b829b26961a741c383b707761b8c379832b0e820b349dc82810d721864a1b82368293070c2be94570e3a3b5c5568ab1171e39fc72e8ce92c1a1bf41ce86b5019a1ef4a40877503a607442ec85d7028e05240a58191097612d42ba856f081212b4330865308be4fb445f87e105ce0ba4131824327c958e60c18144ac6f0a6c1c25635830e1664b19c081041558c69fd8754ac5f0cb41c355f5971a2d2456d86b12bea4dc2b16c1c32c235844af1562b9cb6070c673828d0afa439e06683a32b4a0c9487388cb119e1fa43de833b0692074ab14c1c32b561d4cb08c8b7265657caae5d6111cb5569eae58c94847f569c46787750f7a233441e87e10e260e845c688ff12062d24573958d019a175c2ec8b3703a610ec25d85bd02922d5c37e95c10caa) (ReplayFast.packedGroup 6 0x4adc29e80650e6a14c2032c73f256e04ac00f801700560094120943f09f201a4032810d1f2e3e6c38487290b0e14bc37b8855024a1e5c8de8137304a480230ed2830c3a0962c16c79f1056161a1dac3b52bb254960ec95e2a86f578caec5399892a4ae2410c025272d09069cc825f0056549412092bd04da099c9339283046e50dc12c4241aa4a4e6495985fd22d601a412f802b005a3e5c7cd873f256e14f441085ed286e0964941826124ce594c95883d32cda441c28183ed1026207c3d0841504825952b36c72927a520862fe916b04be00ac0168f971f3608dc933826125060964307861d27a6441cc1683d300d214f420a88210f2e2044b365525a73200ac36e873504be4af4133928304b24f84312539984be00ac9cc92bd04da499ca928707046d549612f802b27324af4133928304aa09b49338363046608dcc13869b052e1104c0482d1017a5fa29ccc25f002e00ac22398372506098493393992a4960de30f8258b06b14dc210583384aa4a0ac18c5a90b8159b603480652d1a140cb36582f8372600ac16d2b1305711342015829888e1092c13c2332e6e08dac12c1b92092608e07f981f892a0302b8ad81f209117f609081230bfa4aa41e69714b043007c00b8449291d5c567cb8f9b076e5c52c0fc46f303b03fc060581b83c24aea2fec26b24ce09cc95e8f971f36097c01582652506096430e85fd2d31606607c80e0b02f03fc9cb581581c242c2c09c3cd240160462378471301f0304824580d84b24a0ac05c4f90a060ffc958580987ae11041ff580788961662c02c0f308e202dac01c08f016d60061e692a8afff10bc20857fd850e0222bfdc4e90b715fe60b68273029e5fde1ae979b8ffa1ea2b0fc16b2c3e5e6aafec1d72bf95fd62228420afe7578c85857f1823e058abf7c09701ee0302bf6c281274924ee49e893b01115fae04c931e8923012c24857e9802e007c04457e784260cbabf2c015003a0222bedd7db02815f569e98140ad0b07acbea413bad0a04eabf1c44f0997041c26543d987b21002440c8a71102185abf0c44f2fbf153c21057dd827e5f6e9e693d2afb31c7438d8424aa5b012c1e9952cafaf1144269409b8136027434057d58aa65f0abe9c44f02fa154c2cc57d18bfe1002b29c44d2ca55f3e17180ceae5f09d4b9757cd894a0342bccc0352f315f2e01a817308765e62be4c1dd2bc5104e1e9861108255f1e0f6952aaf8b023423880b8af8705f4afe57c181ee4e5abdfc03b01fe0222bdec3e92f77204441042eb85d60bc4340566988560204409966908de0302bdcc53d02a15ede088833302695ed615880b8af67111c30f94dc8bfb17f49eb57b18ffa0d62bd7c26b068a0d629bdc08126f55eb6130820d04555eae273858f0e1214c2b0fd61f026d0006412946100021042bd4c0a105d6038aa9ec4412a794e0e0849382af4f00e421b9460af4b025406757a38a525d7abd0c09f28313dde7bb8facaf3f1af47b1579d82d65e6e087814e9fc721ac4324fe19fc23f8c21a8ff8af3351843cd8136af2f03dc04b80deaf2b17942f595aa9e1f03d40768f0e99e30d246784f779e360ccc7bb579381060512bc8c48f01813f8621e84391fc1522e106948aaf1f149c24a8404af1b123c264578b803a01b40605789812e038abc3d7871f52098c7c8578784e2099c7c0574380ea5d0abc2c17f02895e0e1b681bb2f031edc403577f8232050aba4d39b00de5d22b9ac1772e695df62f285eb2e995dee01280c0aef317bc7af577790321e9abbac04b008e3ccabb9c025027d5dc637286f10bce17a4211856eaedf179c2f58258aedb0dc433085a2aed717942f58281046d5da614082cea93f527c28557679ebe140c7b2576583325d8e26f859e91c317942f485190805237e40a877a91b7237c470808891b3236446d8088aec3121c2248400ae9300f4ba44f239efe3c8c1998fb4aebf06040a2575d8bca179c57f8afd0c5e2beabadd74b15e557d622495f4aeb32324400836caeaf0ccc78e57558bca179c03980710c9921f61cc887d11495d4eba387409f5f3dcc2f78faeaccb040cb325521aa420c42ba8d3d705f95d3e0d381a328315d3613f8236ae973d4c7a683331e253ff67f38ffd0a7a3ce2ba4c11901325062ba3c5e50bce5d1604280830c995d0e03f810501fe4dd2ba0c86928fe0db2b9fc4610b411dfe228810909a1160e3bf8582a8bf0d74a2f8586ae7b19943368300ae77085c1975739a7ae5cbcb9bc69b0c095cd608b813e8acf0f5c201455f8abe159c37b573384f20962b98c11702ee058ab97c20f04655cb60809396ae570b8c9414c938dfe1bec6495729846e4f5c1408626ae4f0cac1528380ae4b05fc09f57238c5654d431257218c1a0a0430251b982be15c40b1401b80365092821d1b9208606e487f401b8b7a006ab8fc69907e61832b8ec69d05a5498e9399263069a45729ddc1ad2b2d006e00d86f50dc64eec1f885332e37060c9cd5719a0b649e415892baae2f0404084849cae2b0f4439287310ded35860838d60ae2742948ac81cb24715c4607c952aae1f013c026820495d32ba4573570d8352508cb83570ba9de23243b894feae135c141c3570783525c141c454238dea508ab82c67f054a0a9c990487f87ce21fab81c71328055c0623385b2adff00ac11b56fd8a62125429756fb8e22)))) (q (q (ReplayFast.packedGroup 6 0x4ee21eac44f2fad0ace883817130264aa2098c4a5257642c40fa80e0801b441c00f800d026205cc90084bb256d067e0bc8185107d04c600681312c12499c883802d033e13e415992b70a064ac495c844d092a0ffa159c065021a17f20cfc1312c12499c8838065021a04dc3ce87fd033e4adc39f92a9055f0ccc1af419f855e4ac400697e10262441c032810d033e5f2cafa92b4833f5824098872d0aea067c00642afa20e5824098810d026e1cb42ba879b001a5f8403297a7033f1cec074910724ce009400f801700564aa41998af3018250fcb7e400d8e5a00320c4c421256500368838f971f3600340b581732cda45aa006d0490c3a04c4883810d003e005c0168137001a03a407980eb24024ad485884512fae022495b8179033e4acc30d8188833f45ac3ca87a1021a0094bdc81c301c10626012801f002e00b421080e103c60562006d0490c3a04c40869107026e1e6c3c587950f5a1e84bf0960924ce00d40328025003e005c015802d1f2a3e5c7cd97990856003423781892f9610dc21892b125660ffc200943f0bee186cb4c86f722d604948de9837011e4a0c05a820d05660abc3b5845908e65b14418880507aa1384272815102a623140cf4189a20e5824933813120921874006846f2fc204340329799085600b495b818925620ffc28c92b8831310b4b7f92b2801b5f8408680652f3210ac09b879d0ffa1e6c3c58025003e005c0168f971f3602dc006808f011a46f4858811f024e04948b586f727324adcb3992b3085e4ad407e808903124aa419997af255e07b40705399821a0194bcc842b026e00d401697772566186e30d84228c3b5f84098960924ce441c01a8065021a007c01684f90c3a4adc0b9850325624ae422683ff08de121c95a80f3087651843bc879b0f0e04d405b8333011a4aa4858966f24011876098960924ce441c7cb8f9b0c3a5a848b5461d80ca04340b585fd8e7e4aa419981350bf71e743fe835e85ab121c1ff4131ac12499c8838f971f360b54098813324024e6482481b9237a4ae408f8127024a45acbef85fd008e13e401a8065005600b47cb8f9b0a06602c958848708064ad42f685fb01e610ec37b87790f865eb430e5399804a007c07f80c109764adc2819399256112ee229824085ab4804883964b2d6e45acb0492671f2e3e6cb4691bd024e049416a97e909765f7eb4f92b68977041c95a80e902d6011c01a8065021a10eca30879b02720cccc0042d5a20e5824b2596b722d65f7c82492b902d6011c933803500ca0434015807d030e061495b92a9066604e43cd87c705aa089c25d801125065ddcc1b92b2aeef10c4bbb42d580ca02bca3097a708764ac4b2392b485970b2c33682d4afbf05ac9338065021a009400f802b2f7e03fc9cb8185263e0aac9548297066604e43cd87c7097660cab46d6b722d605ac0328025003e06e482492b92f7e03fc9cb80c1091e60940c38185055611bc95a92b1256e4aa496283332d1a1e6c3e38819044e00441f456b7803e047c8de81b9240241240bc97beac970204215844708a2114c22692b3256a4adc95881730bfa45acb2592008bfb114c95b8173089a4ac422392b307a6114495a842b01020434012853d0bfa207c3d097ff2cd35ee425296b6ac9700d40328025023e46f40dc90492f920304858846f30755826883803500ca009400f960922d6047c8de964b240205e4c1c97df2cd206e482492b92f7e03fcbe480c1091e609422390b108de4ad495892b3307703bca9657df805a3e5c7cd84f92ca65f7c9585669a20e58248b598392fc248040bc964b00ca0434012801f002e59a4bcc92b101d202249d2845125664ad4b2f80f308de603ac1ccf971f3605ccb3657e180565f82bf9d7f320915f860258049256660dc94157df8a0659b6b5092b6ac9758248b5802d085659b49599669256210dc95b855708415826b0492b32cd24ac4b258437256e00b421a92b52fc24aeabebc187020e5fa2b25d6092566592cb7fc447005a5f7c95d564bac124accb3492b1088e441c95b96ff0bda592c2f68503088e05ac01697d707de204442a84210a6e161abebc02508de030482484712fae4ad2b25c50302d6011c01a8065003e03a4035880d07de480403e97bf020e412423892b48e531ca437b5609a20e00acb369609256e592c064c53d02d6011c01a8065021a009401583d30a0608dc2f683ed1026204440f87a101921de2bbbc53d008e019408680250f2a1e6c40f87a128c2032620897b901d20324b5bc1c330295826b369609005608dc0a3802b0c86096439f883eacdb10b4b3492b0ac13441c0b58047006a0194b0492b708a61cfc95493dd003e005c0748089030e4802b35d66b082959a601585feac1300acb04964ba56217fe2ff8236ac1358242f682368bfb05ac0238065004a114422692b5256259dcb34904880cb019495482652506097c01585fd04b1582628183d32caa5ddc1f645fd80ca4aa4135926704e64af4015825f0c8608da120c1872f7d019603292bd04da499c015825f046608dc34d82672506095414b82d1048253f401293e10e16609c1fd96092fd203dc1db95d880cb007c00b802b004a0904a1f825f1f2e3e6c2fe910700ca4accc1b928304c2499c39f82372c965ada2fec181279a59b2032c01f002e00ac0128241287e17f48b5812b0e7e) (ReplayFast.packedGroup 6 0x14f40b7842b0102043401283d30246207c3d096690821048e01c811722d605bc02380650ede03263d592ba801b000c0bf811722d6043400f801700560f540839821256e0224958816f0856114422192bd256614f41e9820b03865ee43d388250695000e032810d004a007c00b9107006a003495e82b302464adc21f80c9023e46f40cf920102f2000c95a81073042022495884430a064acc025952d2f3211bc0dc980e80070324900817902464adc88380030a064ac409a804b008a4acc858844101f25fa209ac025220e032408f91bd2402048c95b80030a064ac495c9825033e003495e843f056600d4032802d0ef21e1c09a808101fe602c824846f300504d6883810d004a032408f91bd2402048c95b80030a064ac495c98250566003495e843f00ca067c01a94610f3604d43bc87870ede1f343c684f902f2007c00b802b005a0224c0f844120924acc04780b7016a11bc15584050466499c199821f25524e5409890b103ba037c16b967f250656e412c413183925f32001d201033e032408f91bd001a4af409192b7087e0acc883803500ca009401580032d6e06e4040904925726074be4981f08de42c495880450261000e064920102f2067c00692bd02464adc21f82b3220e01940868025003e005cbcc81370096011400180070f364acc858878b103203e4044844125626014b8a83e8833f03a4064801f002e067c04481792401067e042819e869716fc20a419f819203a495d920101a7078410540c9801a4af409192b7087e0acc8838065021a00b48b580470192034c95885032f32067c29b853d25764acc1a0c421088620c495a419f887e0ed2069d16b02464adc0cf80d324010bcea3088590b11067e01685370a7a4acc220842081a70094069904901fe0bca069c19f25661104064916b008e003495e8123256e10fc1599107006a0194086802d06824aa40c297e901d203e43bc979921621e1c0694341a566110421f803500ca04340168f991f2a0ed427c850509fa602c20185ed06824ad424392b88683011c07996770ef61e8440a81530c7a19041a0834906961a8c44043b5b05a04da0cfc0c922d6011c00692bd02464adc21f82b3220e01940868025005a067c1da96550f461e843cb81372572607c8249677256a1124243980a876b441c00692bd0566048c95b916b008e03240cf843f006a019401585bf07de41241da90b109224ad425280ef082e1dae414806a892300943b543b5a2d62314883800d257a0acc09192b722d6011c064819f0812009401593e104b2095417b8625255e1ba4373834502524aa41da939687df00ac00692bd019245ac09192b70566441c9cc825507de03cc07592b52162608417b8185255e0d1495443ef808e067c21f803500ca043401284910ede5e643c487a109f2228495c81c307de60529ccd16b118b4a0c41f834d272916fe307861130190fbe04681c5016e4aec8de846f0b5216fa0cfc43f006a0194086802d010203a407f80f909225e6482490b10f12034ec05808d08de02da064d16b008e003495e8123256e10fc1599107006a019401583ef256614f490080c92562067c07480ff01f2041c248876f209242c495a8791103e1294069841705ae1844c1940c982464adc29e800d257a10fc15991070a060f4c06492670bde0fb440888550b0d067e0cf92b50892591c95c476b891603020cfc00d257a048c95b82b3220e00943b5819f0f5b4124179d81f2571067e00692bd02464adc0c292a9010a011c21f82b3220e00d4032810d005600b47cb8f9b01e659dca3092b90f4221640a98587033e0d14c0593e104aa4abc241849305e61a023b5c047087e019401292b9303e41243d6967687df45ac012876b0102110c22092b52562604495d83ef10631eac90043ef82464adc8838503008e003495e843f056600d4032802b02631de4408813107dd1eb63d088a10386082a3d5c0f301de412485881e32bc51dae90092bb2c2214dc8b58047001a4af409192b7087e0acc883803500ca043400f80170ed605443d487a70f561ff4a30882b01d202240c292a90b0e04cc1af476ba2d6441c0e192b90ed646f40dc81c52fe51dae0e1916b024a5394ab183bd255e072cb8890b08c3b1dbc3d0983502a1186e07e84d08247048c90045fd82065e42283c0fd01c1139639787232d3104c62f685ef046e499a091c2b3001a4af4883803500ca007c00b818707aa4ad421e812322d6011c09892b3257612ec27297bf0112412407480f92cee42c43c684a5011a03440e583bd255d13960c396328977070c0ed81e3237a42c40778095094a12443c880d08263048c8b58047001a4af41ea92b5087a061c2ba82b3220e00d4032810d003e005c0168f971f361114bdf8089209203a407c967728c21de485887a10f5a1e6c3c38131237a049c092819da57611140c3854f097504c604681b9038a58ac09a80b7300a05440ce870509ae141a091c187005a3e5c7cd8123024204c495984450aae12eeb1d84248263047c8de800d257a0f5495a843d030e0acc883803500ca043400f8017005a012c09892b108965adcbdf8089209203a404784912f321e2427c80b708de0ffa098c04b023e46f421e803500ca04c482484598372023c07994a1300904c608f91bd030e00d4032802501fe04c410597c9038642c407784910f22)) (q (ReplayFast.packedGroup 6 0x5f86a8382faafbf13642d15459809e013410145b7a8b219fc2db55efabde3522bebd49d0ae55f46195971507115f3eb82942307115f36306972104655f2e4428616af930a841d68388aa63505426f953111915f1604c80c2af831f843fa56bf8d6e0bf4b5f8626af7318b4360570983525c22bdbc0a1070d5ed608b8160af631a3437d85f2af5f16d42db84f708da00c2bd6c4f508d616cabd4c46728115e9e0ca941aaf230a6c1665789ae2a5a1abbbc28d29b15d0e223842088231acc0668411280556ae34e971d2b560b42b8ac027005606c2b83c28d06124d24a6c87df8fbe230aaa5d54b28055bfead4947d11495b363178614ad8b0c9cac256c1864e5b02440c5df1101517e0ba945ead631c1cb58563b8bce58eaaddc74d2b7558063a69600abe31a1caf856b784d65ec2a96c42d2a5900060258000aa671ba4a9955ad8e8a56b2a6fc74d29bd198e3448662a747116c9d1561f8e26587a1f4c43f07d104c6077813082b301dc0ac55a3822e568ab46c6b12d99572e32b95caa6eb199c9ba560986525822b3fc6a52e051eb602787acacf705c4bdb400d81de0032b3cc0f12f6959d607797cc882710e4209567382de5ee2b37c0ef2f8917fe14085fe869711a41a5566d889a5f42b34c27b306d59563339742aca3111cb3a48c78d5a231a25ac27d09694f9e07793e6a6a303d49a84c538d0e314aab2c7072ac9574634395d0aa1f1c2ca8748af8e3a22ba450c16b1141227e387889eac9f025cbe0564b82fe58f2b24c0fb2f51159e2208566ac6703dcbc448e1889623829efc20f27bd4f6622093d8a78f00fc9e3561f872a20249f95609851e0e541b555f1aa965c0aa73d47f11861d4aa50c1990b41523e9b683708b0b193c32a95c88b03368c6fc839119cd06d614181b4826b0ffc09a840280cf16040338584a8d710ec07a876ea733040c06253958e16182a9c7c1e72a0d4e0e38f8628a69b011c0b7877ca56f0a8c17c94e6a56750942e852b181fa4a0e0f7950687d309cc0ba877c800f00e440b877d000e0fa27cdc10107a93e6607d952a9b2b040c247962899f30264b149397281206da46fc6650cea0b32462c71d0ae5224614293829063029c05286809033083cb2447f7835600c23d6c179291d1eae22b84728f1750343614737ab520c94ac743038886108a17dc3030cea0bea399c5df0d462242320c8d10ec1187646488012a0117ee2db85b909de174a2dfd34f0f7e23449c242b3856612622a1c22f04351506a0c932d07ae1bdc19580308a0b22fca5485f489fb17a42f28402882310440e844bb82f251e2248d36f28b510ae07c9506882f57ac9a784118f7a233a1f7c0ff07ab02649cb43b5878e5c9a1adc6f52de25c1a1a5c0bb06830a740544331852222ca159c69d272e126a0cec3cd0e81055e2dc81db0b6504de2e4946a8247043cb0f406582d6593a001c06522d6000cc0d9200800748046ab800280cb3e5c7cd806502d605b40b791072552048c95b406582ae4adc391819d2552000c0ab92b7028e01fc032810d004a3e5c7cd813704f60a043999283107e499c9e98189041a441c8de833306b61fdc3d09679029e0714858419f91be18f209bc003005a021c09b85370842067495481370a6e000c043808302ae4adc032810d1f2e3e6c0cf827524ce0cc415993d3220e0ccc2cc84f90bf604e2159c0030106051c15943319f2e3e6c3978188833f04dc95985430a824af40ce92a9028e3e647ca8f971f364a0c41f86290c22067c08c8189220e1be43838cf91b2a367c19883358f024e3a0cfd2bd250618440ce8003028e20fc041819f05671b843718709028a04a20cfc1370a8615040ce92a90a6e000c043808302ae4adc0a38025003e005c0158f991f2a3e5c7cd93d3220e1664a1f81290646363467c83350bae1dd43c1419d82ae1cf495b4189824e59420abc1370a6e000c043802d0a7a062205bc08d016d054e34c934c826f04dc954816d2402000c041807f00ca043410581c302a21ea43fe92bb03ca4abc1a2835c816f03ac05b4137a4024e540018279250609fc933820d050e4af40438065005a0d3409b87a90faa092cb3d860f08464aca09bc10d02a6055c0b581c7220e04648de41358d32181a08ec039086a5182001c003240103262228088801b0254be640038006047408d801f005a3e5c7cd817f001a4ad406497e92f7e412409a843d086a10ec21792bd25624adc95995f12ce61bda09ac119237a045c8b580f921620714047803301d2011c08e811b00ca3e5c7cd813525665f343c892b90efa05b40b792a9256e5e8c28e86f70e3a4dea09ac119237a045c8b581c50066011c032810d005a04d495b816f0c3904d608e811b005a3e5c7cd819c8193000c08b916b019205b4c0041238e561cdc9e940c981924adc22292b308964ac401c8453257a020400692b5000605fc105806509764aea064c42b0102003495a800302fe045c8b58047023246f40328025005600b40b78123256611049588039026a032429b92bb06821dbc3c6820b03c6079485892af2f4a0b5c12a80952f9e4a0a064c039022e45ac0b7804700ca04340a887a701925182091c003022e45ac0b78081001a4ad408c91bd021a009409187a12f7204d60e181c53029048e09192b1022e45ac0b7842b0102011c03280252cee1eb2091c11722d6) (q (ReplayFast.packedGroup 6 0x163c2b4997d08126552cc1c70b0c0d66061928705114d65fe2e19318b2fb1dc4ac98d08b2f7139c2c7856cb2f31b2c9f659779be61a946fb5975804e00ac0db5973907a12b2a45c2612915003e3d287d1001d65c604680ceb2df0b0c7cd596d8dee06242d581b6b2d70afcb97596982ca057c38e9698836b112c020804d01f606d2cb3c17f273562a61968388aa9f05cc088954e90930a84c5447ed90921fb2cb2c02532c701f409f596189be52b2bd8d7b132bf5294a5f595d83325cfacadc3e332b304ac299595788b621ea3e0c2610f814ea63a593a8b09b1a64c2657d1854a5f42098c0950261006e011801a82b301bc0ac59118e22644230bc70f0c2d60ce3439832abdb1a44af6574d84265d32b47c0492d1d1cde37f87368a83014c2a059559072129aca9c31732352ea61c98ba8b2a30e4c1c88ba88cbf218c43488a928fe197c1b8594f8c5a650aca6d7c5018611b4a0b594b89621eaaca4c86b3285651ea3e94b0b28b0ca41c99584b2871a9c25c86beb2831a8c35f593f872232621a8c23d06a152c619494b0b27b4dcc1b8593b85220daa9fac68927e964e61eb8400abd32004a1395e8b26f1c2cb9b53fd89724ff2c9ac4b90d8564ce25f86890d8564c635286beb25f1a2462a592d8e96179c35b93a8b25712e471356dd89625b72c94c6b11681649e1ca98de897b12f425355e9abd2168ac35c69330d5649611e82faabef0634a12533fabee4cfac91c749051e1a2c43d592183262ff2c8fc44b0a651db63b68228b23b0f8c299591b852e0b329b4d47f11a2201c43384df280619642d1469781661a5c9b4591987560bf2aa7d54f02711f0610687c1045531ce639819915b564563529914b22f12e42ea59158d623472c89c28f322564463589402b2131accc88590786520e542c293ed320e6422c89c6a52c3d64463588cbeab7b1a94ade43318d660cc2c5fc4f1284262fc018590f8cfa0c02b6fc29b2dbd643614683093059642e2e385b2b2131614aa55907916e196c9b993f2b20b064ca9d56d18d6e5b42c81c4b31685640646498ff8ee252fac7ec12102cd63ee66f96ff1a7963e662493491a0d5736b0381952b9963deaf182cab1eb01f419058f39aae0f4219ac5dd066963c619681ab070563be35286b11c9163b60c2820ab1d7013c02681faac33586445e58e9b1461d6abffc76b2ffd639e147961eb1cb232ca0158e3805606bac70c4b31b71555622b86bf2aaa129aad2d5a51b7156de45e88b71152513cadb57cbad32059a428d7cb10a15afe9fd94eea7ab13bc2dd98e127a90a7e14f96beb1c3119c2e358df8d4a57c2c12c749051e115cc1258dd84f6096ab57c1a90b92508cb5758db8d621d6a424c8490a15636644c9415899e5052c6bc6a5282962b63a3875b119662b446447d98d0a0c24af687d929b1635604c981cb1a70c9c19f58d1844a57b43f5c7eb067d633e1589106b19b4dccc2558cb844a43fabc0d781037d57261cc86b305225722c64c831035d631e0c9839b2eb2500ac62c67f060161a62309868b18719d416858c1917a211c28558bf883e62f61f983e08c2f1aac30b54f5a9ea1d4ac5dc32731730a441b8558f864e563cad455cda7d25732c5bc68510f562d613b8320b167387c72584b31d855ed62e493d482ef05dcbda58b18d66552ac57c1a92f9162b645494272b6d1b6e3a286da854751bc15185b8b1471accc5158ab96f652fc5ba4803900662aa36dd5cb0db622a4a3f98ab91965b4aae5c65f2b9562a606e80a8b14f1a94aa558a5840607fc04f80e2b1471ac465d54e7a9ce2292c50c08d01d602e2c4fc1ad03565062c4ec8a519b90dee1bd8680854713d427b82a30d015c8e20f9722b13721ac4385899808200fc306538b81f24e2ac4bc06d00616256233849eb127177c356846110f562463a9988f8fde230ac46c05309e2157c094588b856249dac44c6770ded194619486fd0ca1621e37e8743310b135cc1f465189ae1942c41c19b03262dcab5fc2532d7d620638397ccad5b1b84b56587fb0f648dac3ec1b9207961ee1ba9228b0f304cc892587787ce1eaac3ac1a9070961ce15083ad0709321e641862f190d61c638d8624b0df1b8c3748740b0db18b4b21586b88ae21ea3abc6930d6a1d5ac34c6b510f5194638c8650b0cf0144029862a8fa719fc1674247848e1f4c3d35865810e095a172c24505c9618e34d8608b0c31a64302450d806a00e4286583f8bbe60fac2fc07d2ef561769e98142a96700b401794b285470a8c14f8030b0b712cc3d55859910a231ac2bc50324ad615606d810ab0a721243c158518bbe1ab443d584f89de1bdac26c02f07e65f32c25c18d06e1610e3539842b09302640db576da89e4dccbb658478f7206eac22c4712259610e25986be90eb21d435f584183323002c1fc71511511db63e4876cb07b06cc8d3583b89b26082169c66b0cfe0b4ac1cc03f00760b2ac1bc19303362dc2c1ac029005a06bac19c6890d0a388ac16c0b30d2e0adac12c69710f5608623085a2a7eb1a9c9fa581b85420e12b82d70528460e1ac0ac4d908b6168ac09c09b018160463c6946ab01f0404062580d8cca19cc24c580b8d521b02c02c64330071c6c313541f8052507a1ffc7070c8656e4303860b08820f5c34c83fe833f10f40cf580190ba18f220fc053083e00c2bf9c62f1da9) (ReplayFast.packedGroup 6 0x3ee41d983c71eb5692667082251841691e2f385eb348709ec12c4fb99f720ef47ab4f339e523cf43088f32b23319bc33c9918b47f08947b94f899fbe0edcd239a3f34860e44d248f88b47f68fc37983c10cf20edc1c085e50bce37c45ea9a4b8c5e37ead24da470de60f0433c83b7070219bc1e58fdf05fa179cd219a451f71691ed1f85e50bce366c6d0862f1b4969161c89a40b48768fc33783cb0cf23f7c1db82fd19c969065ea8245196968fe1e6873b1ed968ded1b8ed699cb17942f38ce519d218bc6705a3dae6a3cf2d1dcebd0c5e3b12d1cda391ec15d862f285e92ec168e67a786111ed9141634686fb0a0a52fa7efc5e70bd65cca7bcc5e70bd2108a779cfdf0bde3de2552cef31df2140c76e49f5b4665f224ccc9f5154a09144cc5a378bca179cbf95767aece3c4ad1ad7791ed968ce0d081a528313e767ce8fa2b4333b34d0c8d48b27f64fc68757e5afca4e5a11ac5e50bd608d2d18d6fd080168be7718f5105623d32c4bc5eb0bd201d4c4b5a2d85ba3d3ad15c2dd03a552e6a5c8f129ee309ac1378f70b4530f8c298448b89161002212c5e70bd2155c2124f8b9ede17bc7c55a278a426872bbcd7791e995fcebf98eceb44b17942f38d410c5e3512d11c6a30d4e396219cc32706713e7678b85031f39688613d9434b43f17942f3808100fe1932cd4c5e70bd266a2643c5e50bce321ad0ec44b09f9686e2f285eb057e08d613e8234af3f3db4bcf8f50b43308946455a178cee1bc42f286670bd21b7c224844b093e14bc20254eb84de53aabd0c11f2f4149de1999276b42b113c26855efabde39fa3ecc28d0fb14d4e9a98970b427352c5c881331d014e262279388b3d367a44645a118d0e50b230bd47327f2185ad07d1eb24160ac481e535380ee01d401e803f00f6243c4e4948526a6295ad06c69b0c865902d05c2a701c607eab0cd61927d96826458883b118d61561049854b40f4c6486884a5262d5c062779700918b13bc4625a0588ae5a32d01c68d28e618bcca488ccb2ef1a14cbb5a0188c254c2cffd24b094a4942bd7d7ad26ee5ebacfed59333f7623c19f57ed807e5fb2cfcc04f00a615ca51cca39146a00c2a9bd5370ef167de1f38aacb3eb50f46c740d1aa1a0342cf9c317059d5f062c785c688230e8c208424b8692092a064c05301910ba644997c105d167c6464880111961fa446687db29521a4414783270e060894af693f3056a0ce4cce833f0bea10e413894c0b3df1acc3a855ddabba56a2cf6d44f0daa52b2cf5c3950ca167a6a13973ea4c7089493155e981be54acacb536989be4da4af483731192196ca0159e789be6082bc0d78106e167962218424b3c71c44a0159e1860e0beace1c715338551f6a3e95deb1131d2cc4485ba8db7135c38886dab3bf5b049a19910aac31364ab059dd86124fd2c5bc5dd316d50ce2ee868d286652fa23ec8b70ea911d623e865308e9676eccf88b6b3b352a4af655c1a8fe230c3aa47518ea2676436695c0b3b3500c3628750b3af0e54b3f59d5919e201c19496d38e265b4ace9c695051e201c460819927da1b341b859d18d9a4fb2ba1c62b0c4e0f74ba159cf8fb622fc3aa59cd8d0e5bface5c2810469672619582a50711671eab49348b38b0fd429959c38d5a4fdace0c46b07c166fe3889550b37b0fd4be659bb8e0a04cc19f562f82865dfcb1759b98caa56a2cdbc6932b5166d604c803085cf1a34173584f8e96613acd9c617107612b2cd7d9af27d966c60ff809f040566bea3e83709097053442553c3a786096a113c26906221f943e2877d000a089acd6c049291557560cd95d50db2167ac7fd8ff113966ae10e97b0b353111c21159a780fe037acd2c68d3309657e346995f0be1668e33f8498b34366842ec442b83b210aacd0c8b9297d359665c839d1ac932761d08c9cb33f4caca1e599d857203c415a58db88ce4ddca0b555ba89e556a267d4bb099e636accdc45b2a6166661d1839f157d665e35b8ce6a8370664a0d5995a7f61d823acc68d0eb158962bb9624b3270e643b0544b8ec21d7c32d944ab323140c889598f852261a2422c84510dd663646695e4a96f52dc93957d78dc21b74beb856890a321442a4598b8326552c369953aa8271a141f394132a5d66263888534b30f1a943b0598589b25bbacbec62f118d4d7625c875911724d72a09d41330b56166c2c8864b2ef18bcca159558e26641ac0ac39f31bd37ce0c68df2adb31a1c3ac53e988ce16ea6fbc49d0b8d37cec0a93e92a5d1ffe359829107321ffcaef4de387525b626ded3fb2bbd355607c80de9a132e9c1848b9697ab378c6f98df71a122f546aa88cf0eea176425c8dbc9aab57ac6aa57fd888a1092b51c09f035d55ae38e8740a99f1a94b51945aa93f0f8c29553618d261b4436294f9299d37d622897fc9ba312c49ae4dad8e0a4d82684cdf51bee36b46e887111be61a1ca2d88c90ee24fb437f8d089bd712e434385d511724fb26ecc4610d6254c26d6cde31b5a37d26e3d4bb02661364a4f4dad9b7a65dcab58dad1bee371c45b932b0eb61c4c6aa4dc7b2fa371c2c794bf32aa37aca14950f1bb16556caa93ecb2fb1d64caac6871be555ae6fb8dbd285e37642e484ef0962115c34999770e3a65546e387590dfa22fca74883d0aea55ac25359558e3a36f4a178dd90b9213bc258845732ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2e642f3976127b23dfc7c0cff5094a3f9a7bfcb9911c2179c9ec86f10dca15a47968ffd0bca38d471b8f7f0c5e38e27bfcb9911c21bc437285e727b215a42f28e351c763de637d995e9e5b05e4afe4e5589763da2643c04f023e321a3c7d7611ecd12ee3c78b990de21b7c25d84492ec213f42978f6703b6041c263c187041512ee3c78b99098e12ec2208f788977076ca2684fd0976393e0ed86e50de217942f486df1efe1004727856f0a5e16a42e64e4f8cee199c4708187093e28ae07f820a905717942f394c8898f2e6426388e11ecd131e7b18f650f1e28ac5cc86e50de2179c36f93d91ec212942638c87023e15bc792853d1c6e18c4d1c8fdf0e8118c637885e50bd21b7c2269a313055131e2f38b9927b23d847b2878f0bca17a47ab8f670b523cb427e840109f211bc7718f6308763c4c0b980ef006a131c78980350bca179ca64864d2a4609ec1408f4f1e9a5d2cd1799ac898f02347b184a5087603bc0228f6d098e5e7cd0d8f4d04da59dc035878d105659d42c381c30a6e1732263c5e50bce393c72a8631098d3cb62e183f70b811e3e5cc81190f1e149ccb38f6694573d8c7b2804f00a63cb47928a2b1ec13dfe0ed944c9edf568c2b74f5f82fe076ca784f3d88923cc608384d08f1f13f40428140816b1e3c05a4f2d8dca1bc402780530add3ca602695b09e4f123c2e34f238a3a5d7a78ac1f50add3b26d0f8da188a213426a2c48f273135060269a4c9a63179c2f499e499cb319c0598e0e99c314742e04c878bd617a401d99b4982709dc176943497333d7c1e38fbe954705e410542af82e209ac15742ef85de5f1a54ac1e102c902fe04b80be93330c14a4383008a0b1c0c37f8c80846b179c2f58a951332304c11a8aa304b2691c03c89f5173108d660989990a0a2a5411a8fb9071e3e2433786790de608f41a68343060a3dfc79681e70711304e4cc82351f720e3c7c4866f0cf2304c11e834305fa0f147d64c13952a14141b28f891f7208d455194870cde266433c838f06020e341c783d11f5a07741a28f30954726647dc838f0cde19e467082fc933317ac2f28505047208d47dc85e704ba26647b78c1306ca0e44d24993e933317ac2f28505047208d47dc8f8906863dcc79385e713322a5411a8fb9071e19e43799a45048a0e245519a329827179c2f5825d0bca141411c8a95046a3ee41c78f890cf21bcc7c18f6f068a3ca40278c1307125cd4d198f1506662722609d93f182608946274505846a3ee41c78f890de6179c2f595e10a0a09746438cb534823e0c1a28f291f0233861e28f86990f3ee411a85050722321c1c786f32bc233ac2f28c130d1a52fc66f88bf10d633a4ca18cc0990f14146724c139be20e4467045059f720e3c37995e1152a08d433786790bca199c2f385eb0bd23e3c7d483172bb20bf416682cf01ba08f412c9a4700765fbc018808708462e6460985051d923b3c7298b850e2e1ab4ac988bf116e2214a2793f732ba3a54c6d8eac98272a5411a8fb91f12179c6a28d212eae3ed47f48345081e3cf40ae8d308a0b19bc7dc838f0cf20bf4d238f8f046a3e2437286df1e460f1cd1b87410a0a3ebc4708fb08a0b1414d1a4b999f720e3c7c782351f1217942f38d0f17aa37c4d258f22952b17947dc8235152a321c1c78f890bce35045df8c1317b665447c79437173208946d0862f182d50de7dc838f046a2a546a08bdb32a23e3c33786790cce50da6a0cfb9046a2a541c7866f0cf2199c1c9839d196a3e3c6a09437862e50dc1674d419f720e3c54a8235073a0e4c65a8f8f0bce2f5468785e5190e3e24627822534963682643cdf10726303254ac2351f720e3c7c4866f0cf21bcc2f285eb07020e2c1c48239295e0e746438a9519c235041e283c706026934ba54f27b4923262643c6f31f720e3c33c8381046a3e246438345078e3d4a643cfb9046a52bc1ce86790de60e3c1c483811f12321c64c95831e4e5d5ed128d48ab0719bc33c9582990f3ee411a94af073a17ac2f286f3071e19e41c0838b04720e247c4866f190e3684d248f272b07691cac14f278dca1b7c3a0965b1e79321e2f585e50de63ee41c7867907020e2c11c83891f121b9436f862d0e82596c64382251e4d52be2f585e50de63ee41c7867907020e2c11c8389046a3e2437286df177e30345cc82251ee636841a2862d1e4e596c3a04fa98cde19e4026805106093e3e33786790bce4e4cbca82fc9f033e0411a8fb907220e7416f8bdb1e0607d47c74c87990e322a791cfb51e460d14d1e4f7f989e17946f88f890bd608e4d1f8d0e9b433dcc7bf8343348e3dba11acda51f52179c6d0823519561abc2f28d9b1b4e1a34183862f31fe1b0211acfa9062e310c11a83c50bca52bc6cd4fa99b4a5d5c2f38da10bca366c3178fa9272669441e38f6c9f535d5c7d48fb9071e19bc33c82fd1f220b6c65557579b4e18b4cd585e51b361a343378fb9071e19e4d2382fd19560f1ca5f88bf10d6179c6d086af348e18b47dc8da50d820b6c7a7450587c6689c47097570a0966aecd59a518bca366c33c866734a166ae2f299ab1b35694e26193dcb4a30b3462194afa95e33faa43c5e70bd609dc12c49f593ea01443378679075a521c4fac6f313e9693e79281c51e01693601e85eb0bd2027c08c8030b1071a1c3468eccb083620cc208ac89f73) (ReplayFast.packedGroup 6 0x1b943a041b5822e02dc0da8b98850719e42f286670bd608dc11c8d5709160b42006c0b7022e00345cc8f11036b238471a40b79732003408b80b7089a20ac782873b1e0e1794316866f0cf20ef4785830134423c0c16d834319523de465240b79732113441585e50bd2100408b80410cde19dc33c8667009a03e41778405016e23840c3849f28c6122c04b827b0506037a05bcb99022e0bbc202844d1056179431686e50de217ac3188425339612ec6ab81dd03c615b405b81b4897717945cc844d0bce19320dacffd1dfa06d47d382b11ef9109622684050c6220ac33c8667078e0b42202c0f9009a113441585e50bd21004c1586770cf2199c0bf852728c6127cb278281078e0b32177c11701f22e6422684d085070ef417e41b598d23de46354117801a2e647808117089a20ac39d878f1732003478081b50bca045c22685e70c9a3d4c7a8826f1ec603d47898171006a17a42f2982b09f21134200804d008219dc33385eb04f60a047a78f4d2e9601241418f6511c2127c04b8031021a04e43cd879d28c25adc9df8349084a3c92141c0491ea203d478980350aea10ec31884bb291506d62f485e5022e0bbcc1541178f1e3db42c38f4d04da00dc7b1843d036a689c7b281171ea203d4141934d2e6a3c92141cd411e7e1e247b385e50bd2149cbc784051dc611bc0479678822f06d47b185e50bd2045c0798ee32f1e3d9a08bc5871e9a304c7a7820d01f606d4d138f651eda3d8c21e826d006e013402085eb0bd20a0c77180970062043408b8f2502de5a3c1a683491eb60edc7a942839e9e01247b68f63087a3d3413680370bca17a4141877b0faa0f2c7a9879901563d3c7b6826d0cee1794333849f0a4e159c9be9a392c1e3c92141da271eca05d40b78f531e4a0a0c9e588e907ee4df2474c5e50bd21e6620282ef8a4e3d9a0dacf6d1ec610f478987991dc603cc47482ef02e205cc7a981b51ec90bbe2c38f4d18263d3c10680491eda09b401b80410bca17a43bc87870f2e0bbc79f982f11ea58aa177cc131e9e03ec02685eb0bd2027cbd080311e4a0434b47834d05de3d6a474cf630f323b8c0798f131eda10f42c38f4d04da00dc02680410cf2199c7a8979f345e0b3c4b488e92f423c940b5831491eb13e4237840491d33b8ca5c8ada90af1bc4379812932de3d5a3ccce012fdd161e7b3977d0dca1b7c470874089830a1c9e544bb8bca17ac15599cb345d122e2f585e9009a025c018819d8de21bcc0ee81d9025102de07c86e50de2179c260856d03ba2a8a006cb99001a12ec05b8b99033a17a42f2982b343a38d20cec5e717324f6437286770de2179433385e909163e040ce9a2702fe149c2c38401093e03fc10580d302ae15bc2e54587833a689c2268e34833b179c9ec8f810de21b7c2c3852f0bca17a40ce944d080216f42e8419d8bce4f647c080c700821b9437886f30dd61b7c0f081db10ae06743cc806f29c1215e37286f10de61bac36f806d01fe53823ccc6790de6179c9ec8f8103b607941c485870de21b940f0856f018e010437586df033a5384039807111fa23a47d488f511b2239420783911fb1067636f85870dca18c40ce45878bce4f647c086770de2179433385e908962384200849f0b0e16e42c785ca8b0f179c9ec8c871c9d122e79e8b98816f179c9ec80410bca17a47b084a51ec63da42249761091613f42008ee309f211bc05b87890f32215c7019a271eca10c471b8f250a7a05bc2c34e37818e013c08b932903d6568a701c4f90de21b7c789852f00ca3c94b428f3f2c5605c439e8f529c0312547b343b983920ee47784b459bfe082a25dc00d097517c6293964a897717945a28b4b0df61a342f38b4727da22fca5485f10c5e2d22006cb99097600347008f6709163d8c07780450bca17a4470978f092a3d943188f1308024f3c0b98f6d006a02047ab80c505560b1c1618f51276a5e7c18a4e018dca17942f486df1dc652e4d138f670a4e5d7cc158740801b12ec5cc85e50bd2003470088e11c06149cc158e358dca1b7c0ce4e039c0638161e38f1b03723bba701c3c71e89380606380410bce4f647018073089a112cd0b9329021a045c04383cf2ede5e1c7008f4a9c0719dc2f286670bd21004798849e9c0301147f28efb1ff63cdc01980eb086207140b795092ce537fe2f285e9010a020c03e818709fa3ebc200400d9732179c9ec8f7f09763e3c5cc8f8301fe02ac37286f10bca179c2f4800d11c21254200808501a615bc11a8dff0e22380c7008e4b1c8a391c34986fb0d565542701c7111c06381c2f38e5728e623344198475097e396a701c5e50bce38d47028e030d561a347c34e358d261d5445f88b710664cacaac847a9bff17942f38e351c6e37fc71d868f0d561c3c7c3c6fb2aa1003633b8f8301fe1bc42f285e90b720034d13844b030e1004069820b1f0e070c07785cb0a6e3d2c78e8f3727724d6c4504fad82fe082a006cfad1f0e3d2c7fd800d01fe355c7d7944d09f93ebe37886df07ee14bc0bf97e9027d00360e181e1001a3cdc3c881150f4a59ca7d6c6f101fe17942f486df080a1004060852f010a5dca7c7cb990de61b7c37286f1311240047c4c4950b853e0e2458f83078e3f1a7c3c48b092a3fba7c1c5e727b212947bfc3c71f8539561a297f8891717942f48449091512ee25d8e552002)) (q (ReplayFast.packedGroup 6 0xeac55b8a572bbe22dca27838d016a29d4a5d8a40816b2a0c52b89c902661c1403b803d002e01ecc5781a92daa0c8c4f98a650b32058cb0c857722460d1486d40a38c5a182c52440a1811a03ac05a997080bb108c2b9405b862e60e202bc051009a19fc339830480ab0124022919322d241f4050805500b6409402e80570d324f1c02c915f233a089c8b782b112d2257405185ef232e12248c7422781f662d202bc04520fa464c02b919701fa493a02bc057233a028c113405780ae017402d902500aa0284022907d009245a413d85f70bf2463c8af8471129a0ac48b780fb0641089e02e805b204a25a450d80b31205015e02e805b204a01248b49193278e01648af919d01462a3450d85ef00ae64e48c7405d80b64094050804922d2464c34e869b00b2467402e844300ae465c0518a1a80bb028434d869d008a41f48c99939231e0174b16919680bb464c024916901421a6c02c919d0d3a016c81280a308e2286a02dc055008a58cc83e405984f6111cb1f4057888611048cb8471231d0156022907d009245a417680a10cda016c9c982f700aa0b2c07b8097263d01568ac82f701421a74155804922d2016c9c9915f008a41f4176916f05ae19ac02a805700b201741df822722ee0ccc86f817f2736051409f84ed0b76170c8cd42f7809245a402d939322be011483e82ed22de0bdc158964f20490bde02d896312e60124025861684a71104c9c405ba32601248b4861f233a011483e860f05da45bc050805b0d7a465c07e8443099a12348cd405b85ae015c02e805b06261f94411863e8143011483e804922d2464c79d8f39014203f48cb825305ea0bdc17c80db23161a04bd9919d014615f455883a1125d094e022907d014203f48cb80f7204a03ec8b7807f009245a48c9825504b6206410a861f22be0b3c8ce82b1014625a2050c04520fa01248b491931e76094c05040a388261af48b740a181c600a401380a101464f24c32842284a7011483e804922d2464c79d8f3905ea0bb417b82f9256e45bc8c5868101c25ecc8ce84bb23260f7422a804311a628dc31187590852094c4f6803115620e54503879d83420cb4be44759808a0124025841d15322ac435699b28c47234c1ee804329ba1084311825104a60224873841f13da2ac40c3839503fe068450344bba3261af49d39196896b02843404413879e4562202c6bd087a544a1e4c1c92f490ee603f80832ee64e5a141c5150a461bda065c0cb163d083615d956c81972cbc35887090e0e2cb45908b290eb222dc995875b017f1c4c582406386664472030c68f10fd017e2e393e90b81004e0098f2500be3cd407a83cf1e55017e02f978d1e6e004e02f806100264e64247964f00c602fa009c0610772032c03086e50dbe004c25d87408027004c106800d07c61b7c378852b0792017c07480bf0cce19e4166803b050605fcbc9820b2ede6464b1943c9878e004a106c0610026017c24797e300be018424785c701d2030401286df0de2004c00683e32e4a14c2065c3cd002502fe7d280ed1e2101860308063879e004a030c0610026017c01d80bf0916578a030c01300be0184bc286670cee00341f180e92e4a00940608499272e14741e383cf0dca19e433386df059a5dac3a040618026017c0308063079202fe7878f0501de3e82030d77d0026017c0748679004a0efc1e4931e8027017c05f879d1e7e045402f84051e7e017c2f285eb00c63c0407680951ea212d425d8f4d290e0c0c0068f6107a63db402b806100723d3cd1c820d00261d9c41487cf0826032c124479d80be215c3ce8f6290af017c07780f51e023d440318d4110ad1e766ca8f66880b00942fe8f66817f3d8c07780f51e023d4405f8f5680c700ec2f585e91e51017e02f80f10f3a10140318d3111d23e7c79580f11f4614f40758f051ea203a447a817f0416078c7d348f581e203ac7828f5101d200341f186f10dbe14c478b8f9d169e06e47a081d92a0d23a6202879d00c634c400683e30bca179c25d88e9290e0f247928f651eda68e47b0853d1d225df4bbc48e9880a12ec3ce82ee80c71b9437880630add20967c883491f691016202805e8f3b017c1dc840581e63d8c07883cf1f410ee622780e909a1018e221977080bf017c77a8ee30606101202fc0631dc63bf41dc8edb03c6017c77b80f51dd2304c773879d1dba3b7c00683e30de21b7c0c281872f2a3bac55285311dca0ccc678479d9dc603a4105405f9dfa3b8c1dc8edb03c6018c02f80e925623b843ce846f098e3b7c76e810f001a0f8c5528e052cbd1e760f1944d2c590ee677180ed0771018e76f80631dc603a43ce84059dee03d41dcc3cf1dd1018e0318ef701ea3ba41e78ee280c73b8c00683d31dbe017c03188e91db603b477484bb1dfe3bf47af8ee1022a0ee40a887a7104a1054308840491d33b8c0748efd02fe078c105479d86063bd429e9a151df11e66b3588a08f1f018c03088150c7918c600683e31de618447c545878e260ca49b443038bce17a418144bb88a220aa123c247029d10962f285eb04be09a411b8f7a880b521c773428782225e620dac28728c506765a78b55081e2cf208bc70331a102de35e8fd6801b2e6408b80b7001a06d407c804d0082179c2f585e91bfe0f1c71a9a2708960f3c0448b45079a0674018828301ba097414442ef8dbe) (q (ReplayFast.packedGroup 6 0x1d6437e96f88fc700541df80b5136650b44d347cb877e1d6405a87cb2b3e1f8a480c32510511f8e3e583bf0eb227a44e747cb802a27641df8759002a1bf405a8713125e29aa399d3fb27dd17e6336849c847f1a941d095f0802f22dc9959440802b0efc3ac86fd016a005c9f788b726560054a20809191c604cc4ce405b93ba12fc4e74017802a25743ac4015847e016c1df8759007600fc048829733e61a0c34e8015002e296450089011432270426b99f6802f0efc11387590dfa02d43a293ef117a22dc99599d7133a278c4eb832709ae60fc4b489e6802b00fc01d829733e61a74335875909f213bcc85803f00b60d9401d829733e61a74335875909f2005c00a85c90b8e06bc2fd409180b61d641df86fd016a259c9f788b72656675c4a2405b847e016c4b3823f00b601d401d804100f624244a584670122134424e4091847e17e402d89091296024401e80410f9617bc895848d12b21ccc89447cb877e1d6437e80b5047e4fbc45f886b00b61a1cc9889590e6712e44a7405b807600fc14b805b071667cc34e890913f102461df8a010d0e02d42fc874b0eb21bf427c82d7007a00ec02093ef117e22dc43580911dba406c2e384670e661f2c80e99310e5a12bc4db95af2bae256a3e5c03b007a280403a807b0d7a134480c4733877e280434380b50d4a00f401d803f0082404436083170c5a256c383860a81234cac35287450fc61b04361843d04da03cc04880b90f12208ca39863c812309b40058091012608a439998010f951f8e13480f106221f943f187c50f0e08a400580b8940328043838a8a926b2a2c50c8707136d08fe2fc823f007a00ec1e383cf319e404a484c75909f201d403d846f0b8e134c47e423f807a43b42fc803d0076402c1e2803d047d1dce9b9932b0736512a2fcc03d007e43fc1e390e4877f281c5018a91126a17e44b687591212271c11287731442119c01e83a7007e04cc88098cb00ee005c4f891b921aa43941a283bf21f9281e49a85f912da271c5018a91044a1d6427c803d007e242409985c12209280e38389b7144224d42fc896d138e1d6427c803d0076242409980b30b8e406a49aca0b126a27c24f6c8cd10d664c249acaa9016a0e5449a896d016a675c05a88c91002582249ac759007a00ec00b8015007e010414b8317044e2a4448482cf138e04cc34e8a2107ce447c1d58935035e064c87149b7807e010434c860c92d31d643808969139e64b44ec99a513a125a63ac941313a125764e081331201254e35286c0929b1c143a28713064a1e0427f833e844f00fc020822691074d24a52933a8eb325344b488830e12010401e97ab016a00fc4f189f113ae4e540a9862d139e27ac3ac86a531ae233443586bf097e2772441c077008225a4384894d016a01d401f807900f6220c54893950c1a18b43218aa90cca19b4341869b27221a944b6991314160e9c17e8307144d220e05a871312d21c244a689ed1402220c4ad85f9140626dc37f9906910702d43528709008200f4bd5803f272a054c30686430d36254c4a5999b12aa13a44ae8959119e12fc3ba8882940300fc0208a8b0c1a1a6c4b349ed92d2253450089ed1192010401f895d1516190c9ca49ed8ee227b2500c969129a281c5004a278d82226c995895c940302d435286950e1201dc03a803f008201e403d98e7136e4e540a986430c1a18b49c886650cda289c35f86c1060e0bf41d389f9097e2802513c89d14371dc43aa4a07816a1a9434a871313e71bfcaa84969929a02d403b8075007e010403c807b13aa292438383ff14a62934305860d27221a1c352862d0cca19b434d8951135a4d2437f88bf31be21ac1c7947a929b25344b489f3297e27c24f9c9f3297e29fa4f9c9f31192233c3ba94bf0e1200f40208a0714de13a429985310b7a15d451093391475281e020803d2f562974a139961147527ce05a87130eb6516c3588a3493db2aa49a489c092e71beca7f4969929a52fc529494d816a22dc995894d12c72754389875b0d62289a4a6c0b5129a1c4c020803d2f5622dc995945b016a22dc9958a5929de28d24aec0b50e261d6ca3986b114652536020803d2f5622dc99580b513ae53bc4e8492f8d4a243e343955092070a5c34e99f291fb00f401d80412036611489548f586024f8417d48e98d4a666a469c53109d2170a43fc0472a15215e11297b0816b02d442b8041007a1c2427485330b7a289455b86930a6215d4541807700ea00fc03c807b155e12fc5208deb0d4e220c37d8871290a21acb6d939490af29d44f98857144a02d401f815315261774020803d2f56299438c84df0e8e2adc34687371391215e05a8a75008200f4bd58a6529ae219c46089c9336e2ada414c5dd29311d66341868d0d0e6264545463f89be5b1a311d0f5207606e48d845f98716016a25dd4770cc25752244c1c522b110a68d4961b2299104eba0859e86271a1c9ae42f9a1ee61f48d942f7a486615c87b40b5816a243a113c70727c502d64e48a57026600ec01f80b512e20a5ccf98a83155e01d401e804100f61a6c34e8a93144a134c25f83e7225102d61558ab7155e1a1c52b89c92bbe23043db813300ee01d401e803f044e02d410581c121da43941e2823e844f2a0c5578075007a00ec03d8a2509a612fc0599018816b00640208079016a4d4c34c9880816b) (ReplayFast.packedGroup 6 0x53fc509846728a6577c5144995abd6274a46ac8d5132a249c2488989009a1fdc2e9899d12b6433a4cec4b9138612e450e84ef0d3262549ac80ab031a2674ab49592933b12e448248d5932a249c4c4806f003e246c23394530282247c46a84b91261235648a912d026623524cac9270922262402684b10fee433c2e9895b122a1bfca7485751319256e02999ff00a601340278995094a256c8c8499580a60134027919512b7072c1de895a8923249c51e8989155612e44ca849100a60144388870f14c22a7c3219382932b014c0278575131a174c53091970a7a4c524c6c053009e13bc4c64927931228b43fb85d309de249c523899380a6013c2c7898d8e3a15ba493ca8114f61bf4493823f13c12316029804f118926262e887f7009a013c48e90d12336072ca24925c8fef014c0269a06854b005415287f6930f047cb71952a9307154c9f549818e621c94b4c497f82f6057c0b285652d3125ee2e585d303de50924bbc015270d25d600a8df492e30ac4b3c800b04510a0e141963892db0f4c21683ec92d311c4b3c4967806603cc3bd4963809615fc2bb97fe92bb02642d481b09077139c38e94aa8c27184c41d84a692b74c0c86384a526092566384852e92ab10d421e930e92a300d4019900a929b0054c4f984e92971a9c435883d096655524a2c4570d4e129a49fc265069205561ae979b02a924d616f82dd2541246685b90ad05b6431a47ec4ed273d239e18b95d905f64f7c46f42b58d160a3418482b4850f0a3c19382250e061a4445f88bd116e52a43ed87e926e64cec15a999d05720ce419f8371087209bc0dc8171050d1f8e00a86ef28da5152287c029005a06da284c69d053a02ec16742d3980e2f241ca8bd2844f12fcc7040d58a1e1b2c284407b85960b44108823680f30edcaf040778d6e6014b9783fe80eb03bc25280d4808306e4b3d403f868a5e7201ec6fd29f25f7a01dc28b059d006685382dd23f900561698019002a01dc03a807900f6265455b8aaf14821aa43a186ff0d0e2a0c26884b90076289422b94ff117e21ac36183090fc625c45078227052262dca42403b80322adc3438015132a1aa401d803f00824fbc45f886b0d860c1c18489710d3a00f2471c67f0939236618497768fc7006400a8995060e0c244b8803b007e252a3efc3912dfd134e19991e0864318b4c3142d38032272205ac7032ba5018e03192d680b70914ce14019802a01d401d803f00f2134c1838321078a0b4c00c8aa900b61acc01d8041044e29fc54880b50d0a226c36184af097e288434e849c89a70064554805b09a60c244b698390716271c5058399114a1826a3f88d1330d134e00c8aa900b61acc05a889b09a62a44383803f0082626430586832f7102d600c80b500b5134e3428a7f0d8612e451d40b5b33e27c2048c3272b91016e00c8015132500f63e9849c8033006401e805b012202d400a84d312f6649c4bb44d3803223f2048c6f90dfa1bec4db8a488033016c048860900321a642694759873e1d62304c03d016a1a1c3528015127e25144a88713073e1bf4aa544d3807a005403b807500f201ec269898112ee324c4ba88d913120c94099822533f9134e01e80b509a6581c45b932b287a2674b8389e289a726b4b838a48803300f400a8019130225444d686ff0c11006605a801500ee01d400c804100f201ec37e93ef116e4cac269860912ee25d446c8325026667f411298811311182605a93ef116e4cac45f87db0d4a00fc020943d051a0c244ce940f29b218b430489e289a700543f1893e812300ec01f829b07165c7202dc03d11ce016c269838f073e0e8c4ea89cf123202444a29381269637cc4ec4091aa5e22fc3ed80908e9f1f7cc8644d3926a134c37f803d016a1a1c01f93ef0e9e637c45b89e713aa4cac1ff940513c61b441f38aad11c524d601e80b5142a028c4e7405b802a016c4c348e7807a02d400a88fd12fe26044bd952f116e4cac47348fd807a02d44aa89fd139a1bf4c0a44d3807a02d44ce89ad01471bf4c6f405b807a02d43528015014624d405a86a5007a028c02d84d3002a02d44bd88e7b3ae25da269c0b50d4a00f4051805b129a01d403d84d312aa268c2e388e7026623f24aac0b5129f1a1c3e5c3990f95253601e896281471a1c01f8041119a232443587712db2285425f94ff12e61afc37c80a280b702d400a805b288225da02dc0b5007a1a94a1e8687007600fc4e789d500b654bc45f886b0d860c1c184894512970e2c165493592fe50f44e74903a7de1b14a2d403d816a2424c6b8015007a0104bd5890292131a1cb184903930650f44eb40b593821bfc05a94ff116e4cac00a898d287a27aa3f1d43d128902d605a803d007e01045268a191382054c545868d12061f8c38897ab14b1240e00a898d073e27aa3f1c6ff002a62c44c647cb852267ba3acc6ff2a95024600a8977051a01e400c8255007a00ec4718091016660b416d900e816b02d44f543bf8732229205ac015131a50f446487712a5e52fc49a4015802a0efc3ac80b50fc61f2c481853512a9240e3e587e3016a1c4c4a247cb8f9600ec01f89028fc700541df80b50d2a1f8c484871313b202d438983bf0eb24d2445b944f29762742484c3bf0d2a1f8c3e5846f0eb202d448489350bba220c1129349117a22dc3f4894d13d524261df80b50d4a)))) (q (q (ReplayFast.packedGroup 6 0x1faa38bcaa70e2e2ad44e2832512d600cc01b80350f0626441d3945b119a232c46488330fd21ec4525833f037e287c382818d0d322944ce487b387fa62023c1c2b5333e1f5a286c68b154d0ae601b803513760ae434a89410dfe250c23dc32533f90ae615c88ff0f061ee446195a9137d0ae601980350eaa23043db847b057214340e088fa85731d5446087b7117e1f6c0198037006a25244d288eb05720ad437f99fd037e0a2c3ee897c8a1b20b43aa88c10f6e22f43d9862d29fa1e0c46e88f30dfe1432416c033006e00d44da895711ee1bfc9a488bf117a23043ed87e90f6e0ae415a833f037e0a2c4c287dd864606343dac3a707111ece3aa88bf118221ac3db994311de1e0e019803503810da619e8037006a20b41b4869d0f061ecc4d086ff0f6a56a445e87e913960cfa3dac68714091ece19e882d06d21a743c187b311ba1bfcc4889fe8f670cf441683690d3a1e0c01b80350f6606340cc81930f6a1f7443cc6ff33f91f763a185df006a26d44d8891308ce505ca1289af13561c5437e84d730a658923dac3270652266a3d9c033006a06fc3d987af0f721fa49b988c313fe576c43c899a8f0700cc01b803514fa241c50489c5064e1e0c0df87dd0f6a1ecc32a94a90fd228c419f8a8f0df21c144c58a5114da16f44b04783831a064c49987830332296cb6a8a6c8f070c9c3a485df0e2a1e0c536942514a2235e22f870514e91f7601980352f011e0e3a48033006a06644c584df037e1edc3c14369806600dc01a8369120e28244b5828f154e1a2c15c87dd0f6e07021b4c92b11ae251c4b783690d56587c4a149658d0e58c4c6b4369806600d432a8755116e230499587b712de50ec1b481be925724ac32d828f141a1c3c9b8492b8d2a00cc01b8a5888f700cc01b80390d261d5445f88330fb611ec33082b912ae292c4b2482d867a00dc01a892b13ee20b43498755117e22f441987e914962992416cab5154e292c416932b28e5299650289bf13ff1bfc53249f794fa26d44ff86ff336e623c532492b943e269449589f694eb135cc2949cb864a272a525c0330072292a52ec68d14b929be3178a6894d702640d744cd88921332286c037006a143223bc0330072115c34484b308ed29a646393f929dd27561cf89d494cb00dc01a98d2867b0cf454e4a4b897e11d2518c0370072285e38185f493cb1b641b8498b8d9a1b2c0198035033206fcbb687ae92c300cc01c803507fa054c832912b058e5f34013802b32c64e7219ec33d12c21a544c593ed116e4cac4f28a9728822a82286c8470fd2143436c833e93771a34a5f94a514c90cf619e8bd5006e00d44dd892b8dfe0c9ccfe433d92560c5c01b803507160e9ca8e94571376239c191842b0dfe0f441a9833d0fd222f4b538a96925728c4019892b142e1a4c53b936b106622fca7f898b8dfe26ea495caa1152e1a1c34e892b1462262c35a8039001a50b435c8a690e96119c9c0868117aa0a2c1cc875092572a5c343898b146224ac53b8aa12bca233446494a9107a21ac3b88a652b1a650cb6c8a89142e18b4a7e8a4a94cb00dc01c8a5d8df617d252cd9cf0571295e0e3816d068a273cbcd93b084b7096c12e8087005e108a00ac015271127d600a89f494a70054d19448b802a122a064c0150191293600a97ce94930054bd74a47802a636a520c015317d28ee00a9722946f0054b864a35802a5c12519c01526ed28be00a96ae854700541514a2d802a623220fc015083d28a600a97088f5b00543d64541802a15021adc01506b5224600a8890944f0054ba74a25802a5bc2510c0152d61287600a942294330054add4a15802a439a509c0152c0113c600a84f0941f0054a824a0b802a537a503c01526e9280e00a94a694030054a4949fd802a51b24fcc015264527c600a932693d70054a1049e9802a50fa4f3c0152831278e00a932093c300549d949dd802a4e92018c0150061022600a808893b31d343a581b293ab09144ea49d78de2647400649d5b3864fe4c8848a78bba1c0c19288a693a71bc437386ed0dc25f2a4e8d99527dd273e0b6814e939b1d1cab049c9873a57124b8c26912e1271e3a194328d1f1a3cc3b49c38e8e663a4e0c6fd33090cd637d8334822f1a4408b42a5814a0a924a2c4b312890ce637f833881a705e406949b7872a67524d9c6732e850c6e18d985490930694424495b8e0a256a4d6c0eb32e1264e273899280ab011c02a49a983b25c4239bc7430e6d0cd63a18334934f1d1cadb49a381fe33e225ec6a7097926263a1986a92b70c9cb0b493d8e0a585a496c6ff29cd24a63a39868924f00e4a96491f8d12616a48dc01508a60a14a4948d58ee2200419395a90caa0daa3fbd9db29fd128e34d870b07fa054c10e822f067e6564248c01507fa13b4a1f94210176128222fc7052c4d100600a989f28dd0f9e273858f12b1008e0118a4512b624f2011c491124e2624011807311aa268c494845f1236100425883e7123e13a43fb89930ba50f9e1f3931088bf12444d1892911aa249c4c489390d1a24c4d01892d08be174c492950326ba247a22fc46700a60144011807100e613bc9c184a30cca264c22f49a391aa256e4ce804d12b52676037806d0415256e4ad90a2932b1b74370856e91ab124448e8a2f147a64044ca44919312124446a891d13521bfc4ca88c90ee2) (ReplayFast.packedGroup 6 0x160e13485829e3705cc0b591548043008404444cd81fa133278bc4e502c13c463a085970b1e058a787c56302cd295e08a8a569e170f5c0184f078d363c1638386049dff3bfc7b54f03830e601a77fc3c71fa53bf6b8c89b48c0711bc27c980888b310d422c45258cce19dc24e44078c0614942034efb809201148484ef9809601248fc4ef79dee4aac134926e9def09ac13792689deb3bd477b827104c64a4277bcef52502099c9564ef584ca09cc137928893a715744e94ef38192114caa44ef1862e603a1acc1eb0ad100fe0b58345007e5e6c1ac4eefab2e00c2775c3a30742327a64ec3a319393ba635c86809dcf363c1cf8cda9dcb5c9c1d497889dc3425c8d381c522952d1ea5a90ec95c710a40e481c720d9002616e8008891346d424490a4927f05b449f4a8b951642c2091c1c5024518565a3861515c53b7e1f1994a9dbb0fc401842e9848a103c1744edb8d2a0a343a184610d6a3a46748887b10ca22fca5686cb2a213a4636a86c92ddd393e59586fd125d391e25c86a708c2129c41b93ee9c8b0fd43054e3782c607ea71ad42d161138161c98b1a9c0706dcce0803086d70a3c34a99d106d538064f5940892eb061408389749bff0a5c542c5e50d361a023f1c6f30fc51d46147875093bf4dcc9958329072a5b4a1a3d3490dfe0d1c542995513bd0d1e45e87e9064e02d437f8225067e05c414788b726e60dac45f87db295257b4139933b08721a54cce85dd050e27341a393dc938f118435389c68feb5684a1e458d89ce163429842e9819a1ad444982e90fea1984cb94df58892599a108c211046537ce0b9817521d5375e28b85c09b8f40d415891e89b535a64b794d7d830e16626adc7432b1d350622f95432b2534c6b4686bd14d133e635b980499e3020cc7a47ed864e04cc3f699ba85530aa43404ce3b1ae56fcb124cad8aee4dbcc6b4c91ad8a4d0ccf14c8f8b5207ea641c96b1d292ea60cc837126da2262172c39f05c926ee0138ba8936b26d44dd4259842e0962640cb0716760e5458e4c7f87222c6a395d3ad0e5614ba638c19917ad31a6c208bda98970c9c1948cfe9227021409f8912987b1c4c38787111af926ee4dd8c4e986b06e4877458b8876162a616c0fb01113076cd881b68337066c59381951bad066e0c9819b16d1306e83491dd037244c22adc58f09ce1c74cbd855b0add304e2c784e70e3a5cd4bee8bd1b35215ba154c21905522ea6012832e97330a44b0f4b95906650425a2c3250e2662b259ac4092b712ade028827b01112abeae78195308e21a2556c9b1119251ca554d36f330d2a9e1098238954b062437b9557036d2a8ebd5825310752a860668762953f12fc2588b48953b2de4c818b349533362c1cf8cd694fb0e7c57442d385a60e6c53e4a9796e62c941ca8b0e952730cc1d08b9295231c74cbd4a8f844e57e46f24227844e36ac25c8da8951b49d41589054951742a41589006951329fc541840f1af60e547474a839ad60e547264a7f9b1a0e547604a7d9b260e4c6f44a77897e37ea53aca75191e0e8c5d54a75873e0e845cd49bb983a0e7c61a49b5936a26ea532c039006e00cc8224a5994b237a46c9839119bd296652c8cad073e354252cc399072a328a518c9ff1ab60e8c5e04a09996a2e7c1d08c9a940b0e545d449ff87320e441cb8bd084775cbc11d831905f927de90991e7066643ba2adc55b084666a4a5949ef805a00bc19749e5885a0c524e5c087010616624e2cd05064a353a4dfcd5b064a343a4ddcc43072230824dac399072a306a4d8c801284e0664a50859f0cc227924d7c6530d961672282cc810a0a23243b8959318591416282838f1906222c61e49ab897e08824d2d3fb330d268637f995493371c146e34991a4e64b341999112931716b40d8495f88d611b401845059902320c61e87130a0a31c463f876d8d4a1dda282cc7f185a30f4641895f0a0a1ccc11f995518d22e545178c4a89bb0c943898745119623243f488a910020cec19f84db09ba4fcc1aa8293052a1db24c2c0e701ca009c03f825486df0a441cc836e92fb176445c875492df5b2c432461d8c3a675a4b5c62f2bd9258619681a10705217e2588e5c88b7116c25f819510be16824abc9571c4212e47044957897e12cc7264949a2360ccc93c4947810a561a4a1c689097e6502399c73331ad2506aad88b692570c9c4144913b23e14ba47fc6ab0d4a338a2a1c2990a8523eec9f8395073e324247bc0f92505198e2ef840f0cc51fae35384b90fd500463358673090a026cc0e4005800a0044035880d07d910162f287070ded091e1a7875f0ec2219cafd400f8d365902005c27108090026131800f0f22033c004800b048d05de2a981e102ed23ce1cc961c91df0a841d3830091d71c4c1a788670e8a13642ce86590cba500ccc088c8869f233c475875e860b1c6c1a9836306c20d3c11e862b0c4e0c1417e80fb13b923ae46787610d621c4c46799871add23762a785ca86e70ca40cc8372807b118401e983b0caa523a416c0b310661f6c99f84748fd71754c4d86be8fbb082410380888f070c24c0547178e8e655a084c1090efe0fe4268450d88ca0f821b4c6990e9a1a04a0482a7309a00c219ec033006e00e401a9105201a125488142b9867a00dc01a836907160ae453e8907138a25ac28689ef064a1c5c5478a310e06)) (q (ReplayFast.packedGroup 6 0x134b2e80148f270f1c3c9858f22513ec67d88fb88f271e4c92ac73921c5481e3a695c68f27163c3c951438e9a0de452986f68f2714dc92e97d30f25407e80f82b1228526b681982b123cd1e4e264844f2cc6070c905846f21ee40f4851915711421e8c3d387870f26628418489aca2cf0d141a19166a08f0b7482351efa40e4e5a8f0c6ef0de6434243acc7d0612337a151d8c5054517ce43a85f28a67014c01889e907ae14ca834c70b2d4911c698c906908e24c4a7e3cfc723c209ac8ff516da4aa3ea491d91ef251645b24a9d4052816254a801d261200648327d3cfa724294a260859288a5ef4aec98086bd25ed2e7ebf3832f04320b325cecb9f140a2e724afc95f2ff549362e594250991454e38880909ffb014410b8edc9faf3cac79e93d11f523f5c90a915324660d149234fd7806a4f447958f3d1fae3e9c08793091ffa1af41a2924d085e5302984d2031caa483a836c38d339241b2118c231001d491e92392151f52495421992e1806a530279cc00f04620b1c79c52d9ad521b0a955c6850d161412010d7e7065e0a240104cd992c204fa63bccd9061231da10ac027042a4c7a954d34b2ada0e1294fc119036d4a76bbd9682a523041cd0a528f94065cb2946c4e90b754a2e90e833321f508b676e822d2309185630a8b089e53395c2308eae81d73ca407550f3a6f6685281cd1af207243ca944d76901114a16227849aa50714143178c8498ef14143178c7699b333643178cd6a5030e2ca8c5275834a49be195803085d30e74174526b81320de40d752699ad6033465149e78176279c9035267842a0952927c4670b99481e34e82bd0d013cfed278f3ea3f368b478051e9821625da85bc69d216e146424e51e38d3a0b428c2c69d22730a6416744998932040c250508586864f7283bc265253924d649a9139210a072c8e84935a30a24d483b5185839207148c2516ba16246f40e2916aa3bb45ec85f81c5238d46de13f95468a47148c868519d8586603a22cc26b08b1466633985b8a32f0a04aa3515ba346424c0e29146a187454c84f81c5235d275e4dd80e6926b071c86149198c8e022228fc9351232456c960451b8a3e146c28885190a4a1bda28fc9d70a3d464e8ab81cb214545de8bb918fa466454c0e391aea2ef3f5c8b986bd1ffa071c8db5173a406071c8d1516d9fae00fc7d3400982da0022471c66d11c545a6180973d11c511a623480a8a2cb473c88e81b920b9458e33386770931457e333867709414406880922c9dbb27ac76e90449ddf5c9c4b08eeea2bb0a9c01845f9870627f42fc8384933319e44cc515b85c64a124f3c6f30de2279a89ad01d040544ae039806f0b3100261a48008a253060cb1e4f2b808e3caa81dc04b008e454280cc5ab0b810f6e22583db02693efe81d931a9f733ee47df926504da4ab25f1c4b709862f8a7a9c6870c7d3c4e9de8f5320323c4a771d4b91dc530b61428c2ca23f455c91b81c7236524d649a89188efb1df43f2831105b60b7c84851058dfe37aa881c34527b90b16013823685770aec1628680a203480487fc6bd244943f63359576a1cf1994c6150e3a416437e92f86bd24a1436e91d8fe922b52cc654e8a9f09722cc2820d0fb208206e48db50d5888a109a28fc51f093540e60dc9038a1a3060ca8a50cf852e55ba85bc69d093d42d6bf88202a15b1a94d1150a98e1667124e3c28f138d41d683a9308a0ff499c9548333220d41d69708345233141be25c8cf4a0db0cb401850659b2212e46b849dba2e24b341a6928a868f362c6a889db187636441a38d828fa719ac3e95045806227a41f0503b887210cc98642d9b04e1c2c11b40a1855a0b640504f9d9f3a43b2812d2cf222a0ccc93a501d82fa5fc280dca0307a140660b8979889a743a426991fea02f1a1c345992ea0231a1cb7296a6a01f5e5413e82bf2a8e1bda806c035007200cc80b4fb5b04e59347da4f2b80963caa7c0cf8121a605b4875500bae763fea1ecc3e3001a0f64aa04fb99f7e3ee2803c049008e45127bdcf7b01ea03c481c50038d7a494a7fed23b0d7a48ca4aac42f12a9275e36f89d69ff73fec96c918506924a7a7fdcffb22e60d0c8b24ffb868a0d349464ff5868a0d349474fe9868a0d348f94fe78cda668a4f3c12913cd3f7e2f494b29fb3071c8d34fd7a28e1af48ad4fa3ae5e64dc9eb4fa1808e3e82571c0471f4510a62148ae32102072c8994fa99f5243ca7afc34322893cf679e8f5e9fa741dc35e907e9f8f09a413791e29e7b03d479e4fc3813e141a7dfc27104d209bc7d892709f733ec47d74fb58bd61bda7d8c25f2e723bd27d7c26b04e649aa7d4d0e90d7a43ea7d3d1ff0d7a487209dc26b066604ea7d1c04b0092458a7d0c049008a41ba7c5c0471f153e7e028827701113e467c891709f3b484419991e49f230ccc8ae4f8f9f1e46fc0e591349f1f07240e2916c86b30d642b74f8b808a41b27c1cf45141d3e060b8816b22913dfe21a83ec985b01346164cab940a32aa7bdd02d01e6481a075d09301d640b27b6c04d01ee02227afd3e726a242d27a7c44d07ae094c32184229e9b107c1f04f4b8cd219ec24f4f458d6e619a1afc5f70d3d04ee0b8813b06bd3d06ae183109e7b03b484f4f3b80a611040444f398216022279ac2b10a093cae02290749e5303b4078900287bf54f421083df0a65) (q (ReplayFast.packedGroup 6 0x211c3f493730f6e00ec1c595ef1a92035428583e30db26184d0c887880772e3c6fd87b91bf62e3c73f838d2bde352434e81bf064e66ec0558371043a00ea3aec3b3078e163c00a85751cfa2e343ae96391a8e04cc4cd916c8ebb005439c858f1cfa2e3476b83b30e5e0f04b1c8d470eba04cc2e38fd722491d7600a8df90b1e39f45c68ed70e3a15d41c68d47064e1c14099909d309e1d74c9693a91b3a1a8438798c7182a1896b6a81a30c491d766fc8ce71f4e1acc14895c90eba1b44a464e0b9c16349c73899b711821dd499c8e2ca35b163c2e380151c52163c76296390992397425895ef225945deaf98ac4a24f0c9449e4535920a2c5c51787130a6a2dba555d1250292449a4cdce7d171a2aac517899aa2db305487b814921f145466e48de5224355d4aef50db9a4e372437f99551af1427673e8b8d13373acc4cd8e5a8f73066484e8eb48f5f0c9c0dd87af0f724dcc46195dca13b06340c996d5182d41c61d18cb0850f22fc14399d89faf37e41ca8da29f4f37e41cc8ce69edb37ec60b839719d10baea6d82ea80bb189c02e42f185e250e2554c6730cca127cad785190b812386343945c8f171a1c3c596b4802b0f1400a4257a43a47f41a1923a802b095c37280151eda2aa447085e70de217a42c8858f30620172470c8e1190e1494be04aa984ae3db41e3801507663e9c2a985e711c21bcc33c83890aea163c2e382b9046a1494af18f3f15521a1c3aa88b726565104a398bca9edb005412b8fd71eda1b94378858f30620c0c2b9439187220e7c5044f6d8bd617a4027858f1eda17027ebc01504ae1bc43798fd71f1e59640944fd7802a154c7d3c58f13ad3e3e227867909a24784c4b4f6d9466596a15cc2b90b8d1e6621787989e73474482f81b92241324e7c7907097c719a433d849c97470f4c216841495c70a041639546958342748a881c52359275e9ea85c084af1ce412b4985ac9e0f5410242b9adaa1702136c26d04e63bd49eb926484af0f1c00a858f0b821c7439784ef0572095c903838c84af00542c785c127aa153c2a989d705720eccb2c871d0e5e613c12b873d0aea0e3457195e317465cbc4c28575002a163c2e093d50aa6153c5d196d12662097c8bb8ac120724cf435e916c974745dc5608c9320724cf435e90da93af0ae400a858f0b82171cb6a81a907190ae600a83b30b1e170438e872f309e171c12b873d07162e8c15c89d717c5324e7bd89511f4d2f8e00a873d0e5e095c2c785c70b820ecc1c58ba30d3a119c277874b0b261c742c88be330624c4cc1a88c5093a3ce42014be3802a1cf412b858f0b820eccb2c93d50aa6324a571c4291fad0ae600a873d0e5e095c2c785c70b820ecc1c58ba30d3a0aac3a5965908ce1c7416b992d05723db4af19681093a4f6457181892d452b8e77a858f0aea4f542a98f8115c645dc7bd8ac120724cf45f195209edb00542c785c70b821cf4397825707660e2c5d1869d0b221d2cb2c871d309e164c17d80511e724f5c859926b26224f54649c4290a9e3f5a554cbcf17ce301460c8bd909720e545544ba38d3a119c38e984f0e96164c2c785912daa17240c494590c4a2e8ca518f6d093a159c1f99641045e28ca5d1c74b2fce0cbc10c8217230a5a2431486b88c4b119c3a585930b221894b4080db00411896b9d82fa84af0f1c12b42a98dde0aa212bc0150b1e095c2e0874b0e5e1c7427792070c4a06240d79557309d2e86ad28d508c4b00542c785c104ae069c38e84ef306267e4397874b0312481c2e3848d090e18142c896652cba1e4c7da83b32946380c8c2838c84af164400a858f0b821d2c39785c7091a121c302871d309e13bc2339665095e15d4a0b93d52cba1e4c1d985530a9e3ed421482572cba1c74c2786252706085c9f0425797424cc410b825721660e325d0c2fb0d721a041bb8ba1192617544378ba30ee22fc4b538bb2992730145da8bd305a667325d1c87110de22143b895df18163044b668bce97432e845d38c931bd62e8a8afc00d07c6598c8af84c8a51303fc26340a5814a4a2293ac4ef26b147863c9966308d2132200ac015078e49524e8c6a513a1312e37191e08a27068493a43db8a260f6a502c747312526fe62589be87230e4450247838d161e0a984c68732850986130960ea53b05acb45528b81fe4a72935c12524d526663378998a15313ac8544faf84de3eba923c17f145539163858e44802319ec008498788ca62f2325c1e7130d08c63258230945b00ac51650b3852e67ca841c39b331540ee01a954e8c271ab4309400b81ea002a7d4c6ff2c3128ee38f8a3a8a831d342a04fa79f4e3ea49e8903b29822f8c92340158b22163c00a84c92cc64a2a838d0b320e2071c84141118222395200ac4c9262a0054984510597aa18bc6f740158e961c742779359002a1cbc2a88189240e13bca8c935895832b045638ac3220a2af2304c39b0c114c6e1d1839b14114c5694880150ba24972989c6f7031249aa8f7d2070365026e04d91eea623164ccb446098c120db2987c20328b2047c0185309ae021322866c04b008a43327b6c09701ee3db4b19964f273a5a0414453018eaa1bf4c60528bb43a457a7dcc1151ca900561e380150f26495200ac01507663ee2576c71315d93ee60fd85530401187e30f825a8f2703f4d0a40158f261ce40ec90e30b26) (ReplayFast.packedGroup 6 0x144b9e874b23320a8a952c389071947563a5866b0ce6119cc0951ada35a48e28e9cf1b21e946c636f86f134520032835d06b21dd09b6138826c8a4b00341f1852481530a9c05445b9944a16e28c3d21921ee0ccc8f54a07940e4aba89dd1c725d6071c8bd50e1806a00cc8094a07a0a64b349b29113140e49ca844c27f046541ee86981c721c1048e8bd92cf217e471c88a8345024525de4bb90c7231207148ea497792ee42240e3907aa0d741ac0e490e0a18b606caf45087a36248d40e39154a0f3421c83c9187038a431283cc1c7039241e283ed3212316071c83e4dff9bfe0a5cba84f35a96e49cc79a9052a12b4a9484a50a1a46a46c40e490a0a10f421c8e981cb22754c860e4918aa3af07248d95047ae5e411a8c5d0c923ae07148c55315889a2ada518c39d14614c4e95d90c105ba4a6a988c2db04c6548239ac6872b651ca639a8728a5a3401c81993c5229a484c91991f725a200cc0799494a5a347dc13292129a5334a42bb8d2ea54b46940e49212a53f0d144e7484193d22104018529781324a7a944c1331a5527160cc91ca8c4b18944e25285b1de1d6a935c5871d8d464e8c99236989331f461d839518914996ccd8e1e8b0f3a947468de71b2206642c3521d931e379a8fecc7b1c96387ccee8cdc964f2df456b8b2716f2644c5884bd38dfa1c44b7c42d385a637a48fe8bd2916722cc63d51fd87423542459c28f1bce3b1c7618d910d4a22ca66bcde119ae0cc46c54bcd979a58a28f2c6ff064e66ba240c10309024e628f0c17b0e621c94b4d4481aada12028d6d1b5038e45628bec39928d145de1cd89eca2db0214b06515f862e1ae254fcb31153d457637f8732a2a30e841cd8b04a27b1c943989139973e1bda7f0cae933323f82897cacd072a2b2a81ec7110e262c327b6cf6d207944a6343868b15b9449623384c8821304242645121b1ae2c3286dc72d0e421bda84ec4512cc541c6274895893db27b4cc35067987a1d6a831c95710bd26ce38d89b2a07b15f4acd8c169edb15f41ca903c974b2e947b6504784220bfa81ec3a117ad40269689297069245f2655c309199128266558a08a00b29d447d8cfe9fcb3a042bb8e9e9a4b1bf437d86ff1a493f86564839d16353f6e2e995029ab3174c92e4c6787360e846ac4c518e221c4c6bd48e998f231bc63388e918a1168e35294150b453efe0d489f092571d244954fb18d4a63627d3c2b123c9211642285d49f4b50940f895029f1f255c7624f8d8e12553279bc299006116d62e985b49e3b50a4b7d46db8e020ca436d4e0ba14a072c8ac4d79875a28ba6bacceb292e37f2653d12523aa06e48314a9f953e2cda643ce21016631f2615d0f9207e06e48da4c25a5964a9416d930690bf217c7144ba5974a0e6c8384b55a0ce44bc0dc91da94a7294c16d82df2009294e8239008940f0ccc1588c2493eb1a64be64129825267248ae838893cb232c3f488cd2952089499d995b067d263ec4e8d3a92ef07240e5913c8ebf0cbcbf39138845b0d2c116436b8ebe2324400877112ee263c46a836b1855263e69d96c118f525dec7c8de692ab3b1c7bc8ebc929b31ec76399091bce639c6c84617851e66ba2a7d20b01e240f227ec9551f7d10062259284872f0e5c49643159bf2351c0488ce6807719dc51394168027004c01d86770bd617a42c784fd062a153c200806d342a008a2a7c4fd002600ec33c86f30dbe1c741d98389129a16a446244fd80760054009858f078a17047d28ca70cf21bcc2f385eb13ea0ea412e83891fb63e3452982db131d10961948d8e862b17245aa85c9118a291a009c03b078a109400680390b22163c27e86770de2179c2f486df002a153ca3785b322be44a421185532eea004c1c682ab07821ce41e38fb11fc23e0418a8f508a9f10942c8858f007613f433786770de21bcc37580150b8e0e34b1c854f0aa617242d481291f1e14944f392892bc63cfc498454f871a163c2e3803b0bce00546ce8235078a109437885930e3a164446293d50a9e1ce44bb8c87017a0b1c2b9808908120a2411e861692ef16442c784fd0b8e19dc3338a07093a01fcd0a454f86c225dc05e8a06884b0e34155803b0b1e00541e285c12c723e9478e84252002003401c85530a9e004c79b97751fca05ac4f24ca78ba24002320d47f0c8100ee1e2803a974b2f5c1cc8ba4917322e42eb4c618d2612c44be49ad935a480a5aac4ef32152b96af58d74935f1d544d78752949f1bfc69148b99172564a4cdc0db2bb121f66f38cdd066236423dcd4bf0d1a270c45f475da85250ac3a9462586520c9c679453595e62c845aa887d15c906fe01398e28077163c00a85750e5e1ce41d9875d007606fc1c585351af2349c6308a4f269222dca27932b2bd62fbc5178e6726ae38b229ac38b2bbe22f445b88470fd24cac29a91211a72363c099832501aa66ec1f1821d0c16581229ac53522ed06fe01d875d078e163c00a85752c7206fc2e38e0b0c4a266c3dc8d389337577c46087750f72344c99c8d1c8f7304cc87b46258dfa2caccaa8b16837f00ec3ae858f002a436c01d875d002a577c45b85750b1e0f043978739037e45444ef87ff289e506c1c683b30afa1c746c38ca70c4a613a0dfc75d002a577c45b803b1656277c58b403b8eba1ce4397858f002a15d473f91ad0dfa577c45e88b71182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38cc70786870e6a12cc22b87cb117e148c41e88f326be12a23abc36f000663ac126924d31de509438887570a461c8c47981fb2fde266481c875b3166312646487710e6926662cb851d28de021a479c1f513311d5e388839911e61b5e464880132761b3436b83291ad6357c3ab8d908e6b1cd43aa49998b2e0a8c39189990cf219bc18049998e962662291c52319b522665be8b7b31ae1a1c46487712b522be21b7c24d0b960dbc12680030b5206a4879922924a23c0c39c83c524be1af4905452399ba3124665436f86de06342918e8b1d8a3a8c44c8867119e23047618ec51d161c443ad8a7b8c9e1d52291c36f031a148c7478ec71d4e1a1c26f859f10ce2304ad48d3c8a470dbc0c6852307bf06341ef4a2187fa2882291c6a51d063a34343945087bf1c4435298d90eb62424752436f835206341b78dcf1d1a3a3c9a083951af50dbe0d381a3035209342d485950b2e07bc0f8818d07be29ec7628de51d86289c3888523141e336c1b788f28a47379453d874b0e4622b41918cbb19b60bec10b80310e464a1446485230ee242a4a5f8eb887bf09341ef85a900060f1491443df83520f7c6f48a819bce635c459c8c90ee25a9c68343df849a07c439185a90e9607bc0c688b31d8e2a043888a27115a0c8c65d8cdd05f608f472587230e12165439c94ef119a148c44283df3386552475f4cbb91e630d69a1917c916709340f885a903de30d412681f103de0bec3918051144e22b419181a9031a32ec35b95d9116532ee001824d0e46014451388ad042e069c0d185a921aa3b742649254986b1c8c61a8c4999be32ecb5f96b4986b063428f829100a2289c456832306e251fc46196b49293252496a4a9da35230d48194a898de21b946fb4a83a1d640bc0dc91a486df4d0c1b74a7f8a3a123c6154a6f89ae1cda04ec10101391946b5a88b7265629bc7478de91b26194473a4a6fa80a59fc369c7111af5127e343849f0eaa1b3436988b72656501466f94f71bd121f6300887d0d0e1b3436998a7137d21f63008f030d0e127a300c87d1d8d127e3aa88b726564dcc1b68de91bca59fc6a8424d849a000c1d9922a87b73eecb4d42a38b2e1654507424d849a000c1e2922a849b1ce439e824d26f601f400187230e5e0f6c100849f0f260a8a1edc24d00fa000c1ed80fd21690f6e0c6824d26f601f400187230e5e5164151874b146e540c2748a270dee5a6c191820301b629649198a8f31660db439a95c0849b6854126420596f23a2c1028ec4849b093400182a3a0063a2c76282899d863a8cc7787110eed0936001872f0e460f6c2cb849f03461d2ca2c84e91bee1bdc51b859501123c44bf398a50512094412690d50545127ea2c84e91bee1d2cb4d81fe87b70f6c2e0800324b90f6e001872f0e462a741ed901d31490f6e001872f0e462a7489a800328b228dc50383d10e5e1c8c54e8a27034e068c0638a7f010a0f6c0018a8287b71d2c53783db0dee5f9c7ef813487b7119c2d584f507b6100ca768601093d29be2338a07031a1d2cc3082b332da0c8c53790d5325a4aac4598dcf1bd237846e28de70d4a1c443809550916722ccb5a88b726e60db41b8828f189129be1918a07031a55245374a7f818e000ca2c8a37140e289c0d389cb0112112c7798a7f1507171c8714a7f940e06343a5846707f20acccb6832314df29fc6e78de91bc236e45378bd494ff2a0c75f8e6f1b1a3a2453f865095072a0c7468ec71d7629bc7254a83a15a349434393ef335e54ec45f866115062a24cb94a9d800651643a581ff02fa2a721b3c6d306ce0c9caa58d3c80070f34001409daa0658a4060809d251937de3798a273111000e1de80029bc7430496a91812576002494d4ce59d86379466d8d392ba25bfa001d291000500260768008990f0b7c171928693331c24b4d40038e72000a102cde51d463b4c66d4003840a0f1c0018f2d079e4bbc96a92f723020d146c74205878e08240018187133261cc4b0838502c60a9c0718204964f4a247304a9dad36058c2f58677004a278a503cec51d163b0c7248e711b7a53ba4ccc3cf00060f1c97792f71d8a37941ca8d8e88b3093417d42a3834e068c52485191c05000e948800282473cd49574111a38a444c0dc9052810f1d2cbee40038006172a031da3b1d81000e0c38739079e08241e381db03c607840e1800330e64e046f19727070a4aa466c86f50cda19fc0ab8df709f2509428c9881154e281c031808702222a740914111a08658146728c870e224a1446688c910d61dc4b5a91fc810f404c826902702224082001c739079e08241e381db03c607840e18003088a0a8c043874b0e5e1c8c0c38739079e0bec779976f1f72169412c86f680c7018c8e740038e961cbc3918739079e08241e381db03c607846be84e900063f7cbfa400380060a8e52c82a280c74b5c95e918324f6018c52b42a3a55e4bc497590bd25d21af42528e48800735f4a1284e9030e5cf417d82a300a2146428e80891e0a094412682751332239c86a9325115a588c5938f2b065e281c82180031892581422c86bd15193ee697f92ed23964b4c7dc917ea0bb413488581b92381116696b92f92306473c979905d223a05b422c4faf8df63a82136cfaf04da49c413492ac9e073b147458ec31ce2363ccf58de49bef3c0c6fb51999d4e06646f442a385f6) (ReplayFast.packedGroup 6 0xa8e031838f05463b0c7468711280a232440083ab19ba52c46c842a380c60eac19a4087818e0bea031c08700060dac7478de91d8e3b141518ec11b260ca421280630b963b1ca878e4d1c42103cb5a88371289018e7608e8f00c63af4a5f88bf110a231c72642a38e360dac6f48ec71d8a1a1c74780031a7a5a9c45f88bd10d61fa41b78d930fbe337c14f82a31d7a190cadc824d06a60ce44ad821d07b639d2151cd3d1d8e1a1c6f48d930fbe337c35b87192d4e22f445f83270e361d2454385dd10520a8c26a84df0e123a9c3a58fdf1c9a28cc4a594251c410dbe3538e4c86d7127c1b786d700060dac7618d9d0d5651cc3bb88c91d461dc4a5f8a071d72543c39a436b86de142c75f8e8d0dae1a943ad88cd110a161c75d87070c0218b46c883952c3e0dac33097371c9654f42078d3125d20f1495f460194d2392a2c3d97d1c95142e36b850a86df0dbc24fcde51502373a1b7c49f06de3b0a285c6a512121d6a24fcc510d4a1d6c46487711002233438d849f1b22526c1ca858706d616144c7992d0d6e392c4a58e1e893f5a9caef94bf0e6a348cab28d36884b3b1c73a9887117a5b62151c7191d8e29bc73a4087810e0a8c7468ec71d86379c6c88ebf0e321a941ca83292c3e639cae4866118f6337418b8e4b1a624b0a151c087054637a469e8ec51d821a8c2ef86871b263a3c38c86ff2d4e356c45f84df09ae20cc7538e752a0638847c78e4d304a1eac8088c7d07c618b4783806285470a8c24f433598a20cd46f2842519b50cd6c518c5114b22424a0143058dfa293a043c087066a0c147628ec3093f37941b7cd8f134234e2182c6b706de3b1c6f38d9118a21a94a4d83952c3e200c14587f306090dbe1b1835300060a8c7478de91b2626fc69e87190dfe5a9c45e87e906720cec893821d025639d41b78ebd0c8656e41edd53d27290dbe38487e90d6e02d44958c7d09aa0c5c14b95d90a620bf406d953d262a61c21b3d53d1e0d0a8e15186ff1a0e33d44ef88b72d690cd6001824d066a3b147618de51b1e3ae437d9954866b000c1268367066a3a347638de71b2239cc75d83950db50cd6001824d06de0a8c7478de91cea364c75e84d70e320ca419a436f8dfa1bec736436780060934043871b0e121d0431683db06ce0dbc74743db9d8e379c6c88ebb0d4a0e544ef98e70d0a161c44d8c7b325a62ccc98436f80061c6c38487410c5a09342f3874306ce37a44aa8d931d7a0ca41f187190bba1beca5f88bd1152135426f85310a563a9cb9885bd0e9622b49e9871b0bce5f744a3895720150d9e34382a30df637846c589df08f90a8e352820598a2243a043c36f14b20a8c043887d0ca23b1c6f3836719b9021e04382a306c6296438d85e70e1208141e683c107b607fa102ca59031a127c3004087810e3c0c3288ec71bce33746c898a31731021e001824d010e063452c871b0e121d04285926b040a4662285c71b0bce4a34456867313665ecca99408794b218040438de91d8a3af46c986870df60ca4cd7829119bd021e62898a319ae1a34043436f9d163a347478dcf129e332a1b3c6a90e22572404886cd1a761a1c1b342a39d8a379466d91531a71093638d87072d9d08c67638f531c99021e37d954a8007000c5af889916f1000e1518e8f000615d47628e751d8e135c37e96d9117a211c28581331a79000e151823506de093400182310fee0be42e585970e46021a118c36f0a3a000c3fb82a3046231f428c85110e123b1c11a8e8f049a2c9ca128ea709be31243a68bd329fa054c34c97212a8e5a7a5e9ce8f1b261c6426f8c7d0d2a3af42ee87371a791fde055836f049a2f4c3fb4c499d4e37a48cc955333a508c61b7937f0a3a0a8c1b7824d000608c45e98b27964e3b125e9d4250b952c9e9268957207108c61518ec70b2a165c747836f01561fdc5439425017a4664753808909be08c42cf8ebd1333219c46094be8fef0a8c7638ec50d0e3884726895708ae11e441988bf0e691d863a690d08daf1c443878e8885470a8c2e5824c85471b5c151836f0aea4dfcc7787611d1639c47618bd318f11d863fb92850da21c447308e8d164e1a1c98046d780060dbc15186d70ec22664503465194b219424ccd37b0aea58e41c69229168e125c9cb84950fee009c94298810da21c449558e611d1a2c9c98048f3858212723b0c2a30dae281c2ba8761325a1fdc94294730e223a223fbc8c90ee2232c42396b51d1a39cc69d84d71b591d8650398ef14b21d8446488010ee25ad490e46d785460dbc00186d6884b1094ae446d7a1e6171c503963905f248a439c919d21c5081610286d70d8a1c444e88dcf0732332a36bc20531461a1c3bb8faf2aa10a8e1b7824d00061b5c15185ca8eaf1c443ab88c90ee21f2c69c934918f11f2eb5387771a651d5ec6b8ee70ec1148e39a88b7289e4cacc6b8ea329ae3872151c3a931d667249bf85950b2e509429182a1054623cc3ce81fb12be036c06e85a70a32022482290d50da70944b494523b1de148c3ab876131d20e7c3694757919a23243ed87710e6a3b0c70f990d18f51b5e12685cb0e8a0dbca1298ef0eae0e3c1d585230ec22334464883d10d61b5c6f28de71b72089c6d58d510d0e115c3fb93ab0d924cd23abc36f284a1d5c6f28dcf1bce3124c6b475786de000cc75824d31de50943ab8e8b1d1a)) (q (ReplayFast.packedGroup 6 0x6584a27886d1dae0fa625c85d8874b0f7c1b2d381191a06a43b48e5f15722ad400183a906ca070c76b86a709721a2c4229425249a1b6c715946501661514419883520aa417c1d2887111460f141e383c11016175435f8f7b07d24852422ce811fca211422f48639916519471443df8006564c45f88bd116e23044358847289e1dd422f83df32c2218c75a88998d0e200a431c71b00060ea411a874d270206a4ce48863115a509419686db11360a8435b82511e8a015c42486812a8e2264018489b98a64d8c62b8e2919721a9c9fe4863a702319434a8e7f100712e44be46b599921ad473f880332690f7e0019593117a211c22f88b7289e1bfc71888631c86137cac5888f1c12194c32e9565060a0f7a431ca452b2622fc3ed871b046a0ea43a693810ed206a44568c5f284a67241968e090db6257c2d3886319820a8435b825128ae2124340954720da226634f887d8c863912431d90d1cb91ece3d988b0906f117cada93788eef1ddc26f8940866b137c19381990669200e73f87ff995631923fbcc7519aa39a43c188d90c5a1f8ea7e8eaa896f63647344315896e1c443f18315192e331c099870519c51f8e4b28c951a82331225bc7110d661d6c46787750fc612dc69485d6896f1c44359875b11921dc44b284b72bbe37223f1c7110d661d6c46487711196211c048845f2b26372a3bbca7b0eed1b6ebe296230db50dae193836a8eaf37f46468327051e06641b8936d2ec51926b8382b50f061d5c74a43f98e0e19241fc47698752161a19ac3352ec51a8e38386491e0e112c3a043fb8c920fec78345a39bf63b5c6a48ce90fbe3692231d38d10ce0dc446099b8851b137c2d140c381866594062421f85f20dd491b4093851a1a8c2ef88bf117a1f6c43d8063307e0ad415b990d0126118c271821f0ed11f6638c89008f97666c703476d997e643415a88d91c0e087472887070d32054c3038e2f0c861c1472b876d1ae11ee603b8e948f6720e43b899b68edb1acc1cf83252b3a63923acc69527e11d5e10e986c89671adc3f144ad843a1a1c35384b3095a247c8088e990bde683474a474f8352287451447378c5a1cd635b9870853f1c6c35b829f1c011be6ac996b51a691b6e06180c52c9e009403e8e368daf1adc18042b78d160c2414682b68d775d64c88465faa1a033a2a2d90d2862504225ed4911ae909461288647300505ee0bd969a896f1ffc0488d26895b12cc48f86bf07c618b431799371d290a8e20786ad0e2a177c26f846105462194431883d110a213c25684a7097a231c2a285490d7612dc31a934d138628143c88295019d1946207868732c2219441e8885128a65f446389c12dee36cc6f8862d1b9a1be4a7d43678c860d9cadc43218d4e1a1c2599413123e504435f8e9507c60c84636447d872a1c4c23e4613b2aa35a2300c6890d0a3864ab28eaa88fb0ca423e459fa9fa3ab223ec9df08f9148e343845709664fd4a0884790162548223ec58508f9124634e84908a173484c5d8cc089c317743dc449f8d6e266a1efcd891ae6366c4cc996085133a8c6688d3318de1f6475042318d321eca102d3ed116e513c0cc85a10b3e198436c99ae80c7178427088a8807b066401e400380062dec5bc868700062df45af8b7b15f21bfc3888b790d4a5542001c0031d8e08c463e8695040a3a3c0318d3d05123a9cad488b7289e658472643058e321cda144cd3d1d8e06a4a128e752c0e04cc45e87e91cea135c37f87431b261c641929887067e20a4760821d07fe3af2118c0031a7a018c0018ec71d1e1bfc9c08ea709be364c38c8325134e564a102c00300c63a3c1028ea704623b12102cec51c423b1c72695ff270222fc5ca8c7c80af11b423580570061000e14480031d163a3435283050409000e388828907be000c7618c79060a1a54c77955080070a24001806307be127c35287110a4634ec75295451ce636443828b44893f1c4424f8d3b1ce6135c38287110e8a4a1446688cb0fb621ac3f4850b315e0c8c49e8829307e0d4c75d8ebf0c8661ba285cc7b19ba47f415a878311b2087431696431d750f7e144806307be3b0c738998927023a8a1efc06327020f7c9bf449f8d4a0c14487428998a218041448e8b1d1a1db474142898c020a2424f86010c26314403186a50a161a941d68c510e8a148c6c88d3b1d4a1d6c26f88c9114e509c75d870b07fa27d4ce4818d3042392a291c6a50eb64fec3e5450b8a16148c752461398a21d14c5186130ca2197c6c88d3b19ba3a9463d943d073e0c2426f868b1192254c453862d29fa3aea32fd8a30ead194676187771d45184ec51871111d2142c7528ea319a238543a787348c033144031849f0352509494288cd119220cc3b887351d8631ec70f94111c95161e0d4970f146d142e3bb9264893f018c3a6800307520e2caf086e90de61bd426a80630752578437a86e326fe06341c5849f0536000c2e18601314631442c38e8b1d1a35ec695850b1995180634e831711ce0b440ec96fd27420f422c3d8a331b23a947518d331b063344285c6870eb113564ac97dd040e48a224fd38100c501863808060884b1c6c35b83db8d12252a1b7c40f0c250dae0cc8ba90cb6636219ac7490cbd0a8e0cc99e680c7018c15183ab1d8e3b143438de9071e63ea151c063071e0a8c6f28dcf1bce1a9438888b32805) (q (ReplayFast.packedGroup 6 0x1d2c6f582e50aea13242de84d489c713a437f874b046a37ec5068a11189e1a9cb5384b91bd61e2c45f85750af215ec1868309106621ac26a85230b7a36ca1d2c6ff0626117c6458847117a5442059c71b0006015c37f874b000a08d405984e9115a0c8c1d2992d284a16f4ab2818d31064fb445f88b710d64dcc25b8dfb317233a225bcdeb328615d431684d5078261ba1d2c71b046a22b419184e90e12000c3a584c905ca2acc42f8e290d2666dc45f883326d602ac1d283ab0d6e0c5c14b96952bb23f7c1978a3309474f4c5aa81e320710e9634985a285cb1bfc3a186a72d4e12e46f588b7202215d4316874123c20f048bd8fc50a7614fc3c040b38dfe021c04985770626135c22f87ed108e087445e9a0d297e3b32049c8991cfd021e6fd83131b99015e0028dc3064e28fc52186ff00061d0c2cd8e5d0d0e5a9c02b88bf117a22dc435884726e6117c718870905ca396485685df0e2a021c1c68c5f051e0a1c049992306e2394c6608455031a4a34a12924d1c12255c0599933105a0e9482a4087ad4e22dc9b988bd0fd222fc4428327148a1bfc0439503284a16f4251897b031a394c285941d062e649223ac2d72a410b960018e5d000a370cb5388bd108e117c7188709117e1f6c02b8a4305ca0e3462f828f050e394cab28e0912ae1324059990d305a20b482a8cc1074b0c1cb27973c85cb000c72e80051b865a9c45e884708be38c445b937305ca64b4a12818d0a150b960018e5d010f1a1c4ab897c80af0e3c1d5892d1981001600183a9000a015c04382e50b963a1471d8e9b06ca12dc635868b074a534c74b945b099e233473194a910d625acca196bd1d250e9674284b718d61a2c25c94290d621c6c1d295651d2608942f9862d08ea1c24ce4823924f249fc93e83c7078229fc3a044b7871658dc23acd81031a67a4a2042e5875206a4ce4938118d629841ad8e3b0d62000c74d84b90d160b94a698e970eb62334a54883310d625aca3299430d863a4c708862d06121c1cc30984d08ce4d6466684950f3a212401842e59d364e0463581a905ca50941d2ce631b020c94a2088cb0fd266ec10e822507fe3a4a172ce3b00063a6c6358e1128ca20cc43883e8810f001402b8087000608eeac988b726561ac43ad871311821dd41f48d7e810f564c45b932b1c7251046b440578006015c11d80870b960b941d2845d8d620a7c20d845d08ea68047594475897229a4b46862d0c5e11843f1445d9d5e3ca4a98441b8d62680473443a580060d961ef8305896264aa172c003010e08ec02b8e411cae1aac1728e5b09be1c441d48fb12ab6063443b884326fe672422f8c5d1c5e25ac1188e5085cb1f2c72040878476015c00183a92702021c0d4829f05ca509473e98d709720882172c6b129de2334419883d110a21ac1d284b9202e1b0c18382e5081e22c4ce184ab1ac608f412280c705f632da172cc8528ca389214fc7110e0a04cc41b8ce3081e3b42043c23b00ae395c9c08c5d1cb6635c04388cd0dd21f84c578d7105ca32fa11dc057060a172c1b2800329de233446588c91066211ca13845f053e106c11d99611d6508ee1d486b129de233443588c9284e232c423845f08ba559495584b90d7e18b438488cf0eea1f6c38d9961322e31d475587f70aea089415086b704761d041e0927888bb6584734441b874a12e41ef429fa9de2324a1388cd10d61ac42f383a9071658dcabc8ee512c206340d284b72e7e29cc759851309721804361830707be380414f8edd21ce188466a841b2cc630921efc4c932fd0d96001830500ae390472d84df0e221d1435298d71f62556cccd88cb031a1f5c4218e0726fe117c62e876d1c5e5f24ab2832310523942182c3052702015c00194ef119a232c4678833108e1dd422f81a900060d94a1283e9074b3224a328e2686cb0fa473e430580ae1c6c043d38118ba06a43b480030752396cc6b88cd1196233c43588470eea117c7178709284a493470386db097e02ccb6185d520aa18b42ba957a80af000c38886ff0e665becac988bd116e211c995845f28e653bc3ad86a10d66367471f83a9270206a4ce4871b0bce1d347168cbd284a22b4150879d04a2015c36d86812a8e212434f887d1471001600183a5000a3a7c74c8e3d010e3a1c23083a92b2622fc45b94a91066513c2d0932f031a39949bf99c918da5194709823119063a72043c1a9270231b437f9511117e20cca328e1310d61f6ca5483a933923a6474e8c6d0dfe37ac4b593090c9215d474a862d199e1a64b2098af211261ba002c3a5000a3b5472f840f0d5a397c0018ed709720d9475b846112de6582002c0050005018e71885c10aee04cc898963926390016ac988bd108e117c45b944f117e21ac442800532c2018c75a8eb11cd64c243d9997d0c5a167c70d406387520014ac988bd108e117c4608775117e21ac442883d10664e040d48063284a0fa443140639cf639fc20786ad33861a1c25c823d0d6a1e2c2558307010d001672c8e5d0bbe42b434380051c86137c1828d72800b1a1c38a9593117a211c22f8e31147e290c4608775117e21ac41994a90dfe1d0c9c081a918be50944b58e0912ae35cc4a180b332661754192959d0c6618d423a8479061e15ec03184e308ba1dbc0028764874b000c1d28e9f1c7a226474e43a587be397c00183a51d6e) (ReplayFast.packedGroup 6 0x70c74d84b9015a534c74b945b119a232441e886b100236043588093072a587c2c2836d0cc20a5414986c3032e129c254840d01da197a056c6b1064e024c6668e9b0e363604ceb80ad119226c474240ad8d6e644cceb8c6b119a64b41ed8e1081270e64320993a810f18b49844077800600f4002805704761bfc3098db680af00f4002800300ae01dc2e580870e220d9422e8093064e02b4ab280b1075604b47598ecb0e060cd2096c6b70e361ac4c6b84b9119a232441e886b284e65845368a710c023aacca186c333e218b4183812d18e902c6388809106d63352056c7110e8a170420d8fff11ad024e3589a011bb9021e6e0836b1c8101de002803d00ae021c0498327000601dc056829f1da239f40588e27284a06347eb86ba816312c4d0240ad8e22024c0488ce7015a64b46448fd733bd02b600187110126024467383270e8a132471384b1015a02c476584b10d621c443ad88cd1196233c41e892b0eea5b7429c85d4815b39f42e38fed11ad01de00187110126024419398d70972233446588c9107a221443588471002117c05680770516085ca12818d0d760dc41ca86612d1a367a10bd8d7119a21ac442883d09721ac473c821706290a2e3588e25196e085e207968d33860eac2558653047a031ccf086c280ef000cc6b88c910022334435883d09721c440498091064e1ac42f3871b00ee22b410b9425031a068c0d383710caa1984ca184a70c5a10247fe8628842f1c6c466886b107a12e43588a1f144632dc1d586b70162388cc1999f132861b0c62a862d060e04b6aa495d90167102406384aa8163190cadc8cf92a7a3e8c9ca40adb1ae233c3ba88cd10d620f441986b114965b0c48f894529aa4fd499c94650872012c13880ed0af6548203bc71b31ae232c423845f119a0c545288a550d6e0f6c706992d18c601dccf88e76812737e400198d70972233446588cf108e1dd422f8dcb01262f545349a050c5a4414a7e8db0812713a4384886b00061d2c2f3871b0dee024c6d894250b7a55940d189131bde0b94342994e81271c6c43588330d125b0c99c83db27ea4daca32862d0aea199433a8307015631343a083c105a1021e0018005007a015c6e08e5b064e635c46588c9119e211c400877508be38bc04394671c0d021ea12818d06da0e546b840639356635a02bc6ff0e66564c45b932b29de1bfc6df99551add00f6002803d1d3e375471e832700ae3a1c0cc846332b9015e001803d1d3e38f40028dd500ae3a6474e86ad064e12e4808862d0c5e3a5438380871cca018ca7e8e12810f5a9c45e87e9117e21ac41999bb043a181c19086991c25015e74e871b0e961bfc71e82350d0e5a9c45f886b00ae13a445680631c2616f425b40638d4e12e4808862d2d4e22fc43588330f1609c434383270e86298c533845732964daca3283e3087202c40568c6d1e0e12b474a8879316e0f94096812f05264f9202bd6a7117a1fa442388bf10d61f6c41986a7097240443c583271cca04cc4ad99bb043a0c84709805718da192411287b9199d015e10e82710d0e298c533992d341a333c74a87df061618dc2f793dd0afe035201ec0050006070c02b803d1bfa2ad472f8eb7064e137c3ab819908c265744d8841310d220e41c7947f31720dc4675828b0cb60c5c0318ed505463b5a031ce5f0dae3b5c06384b9095100f600180570b96001403186ff0166024c01e821705323ad40438d9c85331a9c34384b9202218fc3168eb129fa18bc75642179bf62f543288dde8167370c7218e59010f1c5419a40638b961bfc049803d2aca620c9f688b7289e018ccb088031d69018e6e197651c8500f60318087064e226475a803d1cfd024e83183de80af015c72f80051bfa000c76b84b901261c2427480b31daa103c10b8e2b1f4a540ca1285bd12f6068c0d381eb03b6244c2138299071a488a14ccabb1dba13a438485bd122650942338ed70e9608d434e82990d021ae418b82fb08b24e4c7fe8da702a642cc45697f30c9a598c3959074842f3b543a488b134121a2433188390c5a5fcc147882f191a652c1f18f068167000c00280571cbe3b5c04984e90e121d2c11a871b115a02cc7d29503284a16f4ab281a303d6244c7678da72fce0cbc17282170c5a0e941c6926319190e96a128ed72aca3b3c342818d1cbe37f4193992d19d662e4ca4880485cb3f7c1978421042e18a2059ce5f00063b5c25c86a71bfa1d2471584c908ae1a24059838d191a3f141478897282102ce11a871b115a13a43848e5f000612e455d8dfd0e9602cc67583ab0d6e0c5c24f829706023f7c4dd93332d2a28cc25180308167397c148836701663b3a143d53d2b7102ce22b86a70e9262dc4389362812712e4422405780ae1bfc0018005012602cc143832705ca22646ce8c8b0f6654441478e29116e6334a1242e5850e0c9c27487090dfe1d0c3a5823511322acc6ce8715081e1ab43d98e2908ce3e94a8194250b7a1a744bd88bb0346069c0f58edd23224c0c14c86810d720c5c17d823d1ffa369444088ad068a14ec391872b25c50a1e37f8dfb17aa1a9c25c8deb0f6640442ba8db30c5e543c6f840b38e86021c19388991b3a39fc2ef871511ad024e02b86ff0006001411a871b01660e341d2809309c60b945588c8b2a220a1c45f8ecd1066559443142e5915a0c8c27487090dfe)))) (q (q (ReplayFast.packedGroup 6 0x42c7fd8cff19de33cc3ae8cfc8217120c9688fe91ebe452206bc38d0d3a2f8c291875f21b502a6002813d00260f042e087090e3a1d0427383b3078e63ac00384d5153a08ec1f88487015240e40fa818b093e120c18d80d711f64dfc0854347a1ae44dc0dc902085234bac54689b4827b001c00285c10e3a13e4273858f0e120a441de83ab075207e40fb83b7168e15bc3a085270c3e3d640028303168e1c74bee93d30ac205a48b6832f2fce4614532813c855350a4723413d9f4203ac0028537038602c4241813d201220fca5e843b0b050a4600285c10e12163c273871d05220f440f08207041215bc24f93a70a150a4600284e7079a2d1cb9a85272a3e07ec2b78523051303f49d34007800e170a058d2cf22f64ad420990be800f001400380b107820f142e0871d0026139c384899306b208b68a187410a1e65d41c699a9088e1a7421195650c8e2a9411b867d0a120b3c0db81192df902c600381db03e2001438e85c109ce163c384899306b202c47728961034a284c28989fd06ca107c20c84d5275a4e6c1e88741010645b4a6493c102a623cc11840b1800a17042c7871d000e139c0f781db03e265d405882058b821c249d6939b0232149c1e88741010a45b40db882b01322f8c55240b18b82264c384858f09ce1c7426a96fd07ee121c03d83cb0e8217fc7ce407ba3d20f42003c0b12cb2001c1db81f707760ecc1d483ab077a001438e85c109ce1c242b787413352103403d8485092e08147ac93d3227108161548f5921b501ee0028007076e02c4b2c871d0b821c243a083ab03ee149c1dd83b307520ef41c7807b22da3d64609407b800a1c74384874109ce15bc30f844733522f8c2918c130ab61bdc04195652fce01ec102813d244908161a3894d19ca20fc37f89d110e904f68d3852f022f40c47d392008163001c1d983bd000a138c5a34007800a04f41e383c1078a170438e80130e121d0405897350a4e07ec05c800701fa368205cc7090e3a1d04273856f088e593cb1982bd26960b1c0a980592d260bf4338855a800f0f0400280130e121c743a084e72e6a15bccd4812b078e0f145f185231826436c003934b0d3a1d7a003c00500261c2438e874109ce15bccd48be321b60c8c0b488e30c5a13e4c75846f071a128cce489fd02a659a424e97452d261a0c20f808b000e3fec0568117194a36646c28edb1ad902b66208c3718861d7461c400794ca001c14492d1015a045c54c8ebc815b02b462d875d18f9001e7bd92d1000e141405c95931f5221e4460826b0f6e070415892c5200e47c48a3834d27b902e672884b91d95001e08b80ad2b263ea47bc97b1118210d43db820504d6001c3c480b92059081621a826f000e1e244b481c0815b02b460f839f191902c609e83c1000a004c2e087090e3a1d0431684e7078e63ac1e297ab04765bf41f183f1090e0ff454e9039015207d40c5849f0636035c085934b14b208b419384bd01621bfc7bc865505220814669422d845a564c7bc88b7195e354cccf8df0845b370425c8580816312f4ac98f79116e02c4c9e410b871a41b409440a987e263ac0fd810b02ba056c2b19463045a0e34ce480a9006104f600284ad2e6a596409e916d2cba04fc00f84f30e3a15bc22193a70fba03f40fd413d895a5cd4002850b03f6596438e85c10a52149c29283d1027a593c18b9632827b5cd40fd83d101f6001438e84e70ade1d0414289dd027a0daccd4964902562f8c86d97e7000a1c743a084e70ade66a45f190db064618b429b81c302a65c7402c921f24220e9429c8347068a452a29cd1a70a5e045c0588ded1bde22646dd40b1833202c41ca8d848a5f14bc6278c45188e1d74626452f833231cc25c8c588a4b149c294836107961ceca8f94fd005608dc29184972c9e646cb1945238a4a2f8c9e9450bacb25cd4bc2972502fe08241e683cf09ce14a429380250e3a1d042b78c132fda19f498f8be2895b001425684e3892a1356bd585c0896f0b7c85544ad800a2d1c0f0820704120f3424f44aba38e44540dc905489472a9c10989f4893f170438e870909ce163cbd5856f0e823cec32393d8890733bc8378cfa842b083c10a4463aebe0514b1c975330b9117638e87392e8a27742b7441b850208ca181c3030a49104e0049294881b186435c43e5a0c63e3a1d2d17b127e4a521b5d87334160e121b2c58f09ce1c741ac8335834a1502190d7352cb215b20acc145028658e40ac431588761622185cd1d2d6a347a172d7ab27b220ea151c56b29a215b422396ac853f17048bf9299127e4b4a14cd2fb0a7a460214ad72b21610a4e8e6911b0372416a106c101041a5a22145c1b9223108ee29784830a61085e0bf9514832f441c82481b9237901ee34e807a825b05fcbee40b19c8612e475a40ada0ca368a03bd12d2f0a494202bc4b9195900f638189e4800b001401e8d2d000a00f468c8003113234ba01ec005007a351c002803d1a3e000c25c8d4b044253ba01ec00500ae00f403b94ef11921dc478e80ad0df253bc46487711002259468587552bbe1d4c32a8d270d9a612ca1240ad9e3a1ac438889651a6a4e049b88c2e80ef0014001803d1132352202bc005000600f402b94ef119e1dd49b189651a25015e68a803d18c2000a01ecd2112ca3472002c005007a015c03b8dd3064e38ec52d8a5f0006) (ReplayFast.packedGroup 6 0x16b40d481e90172540c45697ab013a1c24ca689ef2e760cbcbf38219179a0bec34d8a85081a181a080c101173d02e6002800709de1c742e4856d03d216b40d3815b0ad2231401d874b0b8e02e41e2972d14060aec473841d0d7102e624b8495000a001c277871d0b9215b40f48d95035216b40d3815d0ad2231401d83210e96055439d90db07a25cec1c680b905f610320aac005000e13bc38e85c90ada0574462803b0e9605540bf913d07a105fe0aa82ab1e0a001438e80070b9213bc2b4856d118a00ec3a583c1058e0af4c37821b04da4f240bf82d71e7a07e490d94c71e8248320bfc0050e3a001c2e484ef04b615a20aac005000e17241c6922a81730af41648680807f3bec3be4007807e0f3410480b902fe04fc00f80052f0a139cb9a80070e3a4f342c7852b0ade1d0405893d8817300fc05c81e503c2078c0ed8005000e0f9c29b81c3040e08241e683cf078e0554473829f1f72014405898dc82ab001429b81c3053e4b4c88c92b925da45fc8e5972f24ee295a05cc00701724bf2056c71d0ad602b4151805301621d02081c56b00a6285205cc3c7007d02b636e86e10ad901de82c828b2395016614b820d059d002696090c725b6462400492a0807f001c002803f00b201dc9149735015a0ecc3c981fa815b5cd405680fd274e45b4268813f028a1124279856f0dba14aa056d735076607ea03bc059007e001c17c8103342a00fc0038059000a01dc17c922902064e9c1e0871d015a3684b5640ad9e2a15a203bc03f000e016417c95f502064e9c264846f24520f1490583c1243209bc0fc90a32496490c17b80ed124d01660039229007e0164002801307660f041e280070a6e070c9059219246e07e4137807522ae07ac92e4075868a055202cd16d273500fe19a83c5000e48a40028013078201d43848007000a139c29583e3001a0164b9a871d0ade520c9ec8993007e1d0412696451e9e191c7a593d30dee59341029219076648dc8b39a0f015901d600280592e6a04ac01f8f7b000e5dfc0a181452ebe4864905802d010a01f40b488af084609342b3849b04de04340128007000a14dc0e183b303f6038c03b82d70f3a2a3c1f2838d05560c443f287f90f4a0d740a88395231101660028013007e001c905925105f23dec1e083b3243207e491b826f24ae10ec92e81ef03d625447c5910322ad00fe0039229000a004c1d983c10342001c00281c3007e5cd40fd96332c9e5fbc14b80b902860514016810d010a22bc211824d2d26016491b925f243239548ab403f8386482c90c826f00ea593c163925d03ea00fa03ad23724164864137925103f2070c10081fb0ac6433485182df249643dc92b8075006a60420d0c1a1066b001c91441a1800e00140e183c107660684c24838d252e05741638ef7007d068600283c100261c7404c85370e9a06841c5964f07aa3cf403e98972fba49740f581f930fe486487b92512416495c8ab826f006a043c21d831b868a21fa185c5550a990c0e01a803721c900fe8ab9187243243dc01f923684773c6c8e9816f21a5086e100815d28b2086c98784f104760f82154c10f10fd0a2620f825c84770bec10d930f083e0f74774422d84c647ca106d5d927be0bea0fccdf303f108163e9869d0a124614785849c836f1c7c21140a5ab5e45a2003c007000a1c742e185c109ce163c4c98a9110761c24190815d02b608ecb7e84d523620fdc1f884870926081410683c1078a0ecc788822d03ce450c1c680a5036d08b6002871d04025944116874d096a1502116c38d1dfe1d7c37b420d800a163c8d88a9102ba1c24273871d168e0d9477f8aa4840b17042e18005000e1c7427383210b1e1c24b7e8a91078e075c14941f983e2485a0fbd0930d7a429a0f8c17121e9062e0589802827b20649ef94008217164c2c8808881ef190c78240d7808e011483940b18c8a2462054c6ff31bd01ee8e490570372445a003c5c3015200142e0871d09ce163c384899306b2001c1e083c50459001e00285c10b1e139c054871d06b21c240ed81f1000e0264b7e93ad02325d2410283d10e9a3b947cd820d083e457a003c0050b82163c27380a90e3a0d644c9870903b607c41818007275a4e6c08c8527040a1d048b695af1dca069450989fd06d2107cba24007800a17042c784e701521c741ac899303d607bc0ed81f1000e135490f83f7090e0ff49ec807b0796062c7c18a03016223ec4da8cef19e633ec6768cfd138e33da058c1a1066902a62e180a9000a125424780d7071e0eac1d483b3077607e40fb83b709aa5964003800503861c742e084e70e1215bc3a0861f021602c407b8482821734f468d8d3b0eba34ca07bc0f7322a1c4ca0188c90ee20c2c25c8d0b2b02024c64a40f79a4212e46a440d78152123c00280d72e6a596408598eb03f6593c07b80972c660c5c14b813d078202e42e0413d87a24c7cbaf951f030209fc015808907f608da085c3c70a15035e054849509aa0012054c5c3000a02a41e283cf168e5cd41dd81fb01f60dacb2c98eb0796001c2e0871d09ce1c2429387410ade0a143bf84090606111c0448be30a4605a486d97e702a601640858ffb19fe33bc6798cfb19fa0aa467a40a9800e001409e83c707820ecc2e0871d0026139c384874101525cd429381fb0ade0c0c1448be3182605a406b99c92cd2)) (q (ReplayFast.packedGroup 6 0x175c00141f580763f847ad41ed801a0f8c37286f10dd6179436f8fb4827704ec05b80131ed216a42e5413b8de610640918679004202dc009803b07660e2c14884f903da3ecc7be813b1e4107b605b859709f219e433382cf002619bc33b86eb03da0134bf789e7284a07d42e741ed8bca09b420985e70bd202dcbfe803b03da174c0fd82b9021a058a15cc00d07c63c4a148c6790cce0b3c33786770de21bac89585c700be279c0a3829103ea4faa148c2350cde179caec85d311fe14d40019067187a232c464884f0ee2151caef8b6482471ce405bcf5708320bbc76483c50246104c05b841905de5dac14885e70bd25cd47b28f25008e117427c82b90a6e14f4c148f6088bb1b7c37286eb08c50b9e2f285e715f62bf41738b00816f1064177976b007646c405b975a8887158c0b244139ec603d47a8429188263dc41348f7283db012c0228f0c8247003421a84371fd502de00683e32ecd00ee01d81ed252219bc01d81ed079e1ce4221800d07c619e437985e50bd600146ab84c7077a08dc07c80ff2caa0e041808f97024602dc1484443878e07b2129c779102225b20f6c0051ed200ec2e980131ead00ee01d825303d90fee37286f117a1094e1e6803b9ed20fec177803b04a65d1c9cd43fb80764eb412942b9801a00e41fd960284a7106417782531eae5dac33c86f30cce0f14167802084a70014129841905de00ecba39a1f0dca1bc433c86eb0bca199c2f386df2ed65cd4231813f004a4e5c98f96bb050a509422e85ce84a7001420c86790de61b7c37283b307120bbcba39a1f00761bac2f3973508c604fc012958301825e5ca128f3f04a500ee01d82b903db0bbc00281ec85730f3401d41ed8bca179ca268d570c9900ee7b48f67236200ec79398311dc500ee8d89831236200347718f631eae10d422182b92bc63c040778419078a07e41778f01008a3d5c00680390cf21bcc7a89a4700761dec3f38021055607b41884443800a174a20cc3c11ead104e7b88f9287f705bc79243dd823e29aa1eac03320510e963a585d086f716946eb436b8e964eba1b2c6e918950d7e2e892750ba50d662d485d0869b0d341a28f5e869b45341a491f68687439c16590fd27fe08da19ac49306bd0cbe0b6817522a90c868a481c723490c6e8b99146814f029c2d881b08617480c35e923a800f123423f800685ef487c7ec914a85932d1c15ec5a924510a8e15184aa8577039ccb280e48547065c35e9164853f42f48bc81c523890a2e1459036852b00e40199034834309bc134926c8187030ca1281a0851706e4878425b8b8246c4b444123800a2e940914257a3ae428a129c2351eb60e445e58bc1155a2f1a0d2ceef034a00c2127c09d052908b6bd58f4f1075086e7c484d483d31c740f44219a0a2470c0dc9110841f0a6cab641b7836e276c8bc8349252508361fe870b0a610816012916d027d07f60b6831a80b35cf402c41eda3f23d420f5c02727c107a654890190ad907961399076817302e419041b793b60d141a19160834305140a1807d104105fe7fa916722e905661e083cd245105561e9842d2f7a1052080c71d2e6a2a440ac40eb876648a205cc4e702b102b6273856e813b0b6c25b407582ea05c488b405d81da03d485f403b84de08b2010c3b3254900662b581b70ad9001e3a6837a800b001c00280192f6a00840eb820704120f3409b86730b925eb4277871d118a02b42b98a490e72164408594dd049e0172010c007000a00642e4925c8033001400385c9013a006401083bb079e0f140ff9735168d0086003800500321724010858f27a9008600380050032505c01083cd0b9219dcb6a874b27aa1c74096870910765eac7a787408043001400385c90ed2001c0028019282e19dc335809d0b9213bc9ea871d115a2a44190815d168e1d7c1c6401980320f3c00c83cd0412081c0eb80070352068c00285c909de1d2c38e88c50ada15cc01d872f0b221ce4185973b004100fe0b680748033006400280070b9248aa00cc0070352068c04e80050b9213bc1d9838d078a51641e0871d002600ec190856d0ad200642e388ad2f561c24788875f0bee094a00cc005000e13bc38e85c9002615b40f385690766516401d83c103520e3415583c5034e068c04e874b08de540c34e875f00b2157c20290db265a00649eb91850511006604e8005000e1724277871d064214dc77a80eb0032480c9049205241e43a48f891ff087e140c1a1945e80333bec80681f9003202e43bc9521007e1e1c52998a12131006612b90fb248a496c00c8503193d02e621f8439248102760038005013a03fc05c94170cee475205cc09d000e00142e484ef0e96068c0d498d503ae0fbc24b83cf078e1c74462856d0ae600ec3978b9f0615027600280070b9213bc38e88c5013a5fbcb2796d503da079c2b685910b261cf4009901a813b001c00285c9118a00ec38e809d0e5e004cc27874f0172505cb6a81fd0cd64754ca6815d020102e600280070b92231404e80130e9e068c01d871d0e5e613c2c885930e7a02e4b9d81e903860eec6f140b9834e4a3c1e8409d800e00142e488c500761c74277874b0ada15a40ae809d282e5b54100866b0cfe19cc235846d23aa65341d996bb006202043a797e7041e22d486d9802813b001400384ef0e3a17242b6815d0ad2231401d83210e96) (q (ReplayFast.packedGroup 6 0x1f2e1d9842880a30144026804f0f951f5e35292d88fa74dbc3ad47cba28a42440e291a08f732a6c25c8a788f671c6c7a2477d8efa4b1a3cec79d12191e964c985d28f3b244448286a50d0e01bc036807100e6239438989f311b5014e029804d009e2b023c5c6a732691016277874b0e3a1012092c12524de06ba3c0c6991e091df685c84a525951dee60e81fe8ee7001458b476fb28e1d4a030c62f00c11db638298848ec35934314475fa452659c83846838d6203343414759a9fe23043ba936289670e9c259951c8eaf149c24a928a8d8309bc13986c08ea3064c304472ba636096a394d5a308511c7e8c681c521951ad607c8fac8c6718cc7b745598d6a15649f54715980a2f246018c070d4a1c4c3ad88c90ee25a9c5da42d98c5a15d4ab5400380062b0a13fd51f04fe00ac16c46f9887605d43bd46158c2a1c24c1846f7800a2ba2379c005171d1bc6bfb929e8dd70b2c87390fd1bfd1b962288ab68dbf047c0eb957e8cb300bc2ff4373872a1c4c1a788672942198432c880906e51b6ec3d94c28db32c645c88b65169627545c446cd802655aa35dda432e661d0235ac58129391ab63a187588d570e2cbc845478a8e1a86a93986e8c2b16a430a871d0b9d1a6e20287070c165cdc8db986e8d0712a441e998c8d0339cc5a9800517da39d46918e712d4e22dc99584e31aed179e38e85e68cfb2ccc0028bdd1a22384c7089593116e4cacaf58d5c873f0e7c38998b08cf30e6c3b988d5116e23249a346778e3a1c24273855e8cdf21342a446678d0e5bda331c6ff2d4e0c9ccfd465f88c20a3232dc8cb2bd50a7614e8f36896b610459784b51bbd0e661cc8aeb18fe2cba1ccca7d160a0e64570425b941227fc12d8bda8ca30654638429985324bd21b7c71506dd19261d18aa080b72d9c58d8b4d00b62e2a323c45710665b22322d32b06d7138c8904199832a06645ec400d801a0daa003c00d000d1906006938a825b00340964217801a085a0bdc00d02f518d600695148c6700343b04631801a1ca2314c00d21b5120600684808c430034c64409b801a026a30ac00d23dd184e00692068c03003470045f3801a3c5a2f7c00d1b510046006801086d300341b445eb801a25fa2f4c00d13010a0e00682828bcf0034c2745e5801a65a22dcc00d145916de00688308b5b0034bd445a3801a4ada2d0c00d1345167e00697dc831300340c44593801a5f52272c00d09c9160e00697da8b030034b4c4579801a5a722b9c00d2d4115b600696888ad700344564569801a50222a8c00d0aa1158600686808abf003437b455b8d0e64c22aac1952e7d153614d962e8a8f568c1164545872a2c6229fca7d31bd14ee56f9349160514e6b778b088a6b0894cdd452f87a61052295c19511c114a635286ab1da114960a48c148a471d6ca39871116c1144e3438693166d0b9ebf782e68a1700a4017846b13c5142684186c50d9a631a271c3a12cfd13760ca98371bb9055e36c815689ab6164cb041a5ae4e0692173c2e7085112f60a6944322b112de35299952d6912d60ca8c68895b00340c0951485d7003407d82ea89470eec1d99100893f09c4a90448b968e40e482083c509150c2e90f9233078a0c2a249c6bd2401122e35e933c890b4fecb534483946a0ecc526447fa81a610a22ec9ff1781106691c91b503924292209ce05165d0fee35286b116910bbebf7848905cf0594c2f816681271acc04942b9831a41f2148c5b90b6d09b6092928084b7070c51841f182ea07c2128c6b704a108dea03936128b508d638284dc83eb10bc4b141ed875233620abc71510a104ee34a875082470e6c64840b7877a0e02006c00d024600ee036807309a1003605b800d07c6458c091803b11f223c447684b11fdd02de09d812300a6014400f804f016e17942f396910e7a1ce41e394c51eee26e44de899f0c622094799413b824602dc1e6975505dd048e05b813b2522048a09dc0b70246041c1e68da105dd048e09181ed1f99048e05b83cf02ae59640f68157046a02dc1de87390e7a061c2ba800d07c619bc33b86790cce048c6b0849d0416122c180813b2f5616f42e58fd0827702dc0c386670cee00341f18d61041607b437982350cf20e042ba803b0dca1bc437585e50bd617a436f85c1148e272c7da813b1eee120c47d82e6824702dc01d800d07c619bc33b86eb0bca179c2f585c702465eac7bb8239046e37fc6ab88ff000655f4833415783ea096c17780b70cee1bc4d0f9747041640040ab82b884b702dc1e780b703ea0bbc0f6800d07c619bc33b86790dd6199c1de9a1f2e8e08d4105826d093a0a4412d82b92ed619e433382cd2e6a261215cc1e107f6172a148da1f016e5d1c105862d007619bc33c85e70dbe289cb6a8a890006078c1808c3d11fe1d6c46688cf110a1dd42ec861509722e1c58b87f515cd09b605b86df05de687cba3820b007619bc33b86790bce170c5138a89282e078c0018301187a23fc3ad88cf0eea2a7c2ec41f5879a02da0f6c3c7016f02dc7ab412395de2bfc57c975d097e3fe205bcf670246596405b4123816e048c00984af0aea00ec11a813b8bca04ec2f3947316fe2ddc5b08b890baa1c4437d955e8277232446787710eea1754c554123878a04ec33781230cf2179c11a83b303da09d417e88ff0bce02dc00982350aea419c467877503ea) (ReplayFast.packedGroup 6 0x18409284e31615049699588310d0101861748063033a115c420812506d62e0c0308b8886d71bf4a098b7f0e1e24ba092c46f0006171c264819d0e8a018c22b86a710821a242f681252a5e11fc7f688bf118218b4419886b10f61dd43d584790d860ab49b183e310a1049623780030b8e13241748063033a049438e86a710821a245bd8b8910561c3ca3993191fe218b43e988cd0ba215d441984ef0f560f8c34d42e9833a049438e85f300c6210422b86a70d062ba435b83db117e2334a979385163106765c8800316b61bf403196eb16f904960018063024a2e445ad8b6706262df2092c5f300c6115c42081250d062ba41b5800300c6115c3538841033904960928b64833b2334464883d10d61dc4253855b2a5e102431687350339049622b94ef340a1a0c466840f1711000e03184570d4e210442f81250aea163c174840b16be000ca779a050d0623345bb840f884a2ba2205c7d30d8a53a2174c74308ae1a9c3448b7d16ce209420794e90baa1fac5c584090d9221c4316871b2a9221ec41e886b0a8d049642f806310820494384840f0812102c5b3871d015a1a242378b032e6a5a9c1748647117d103e22b86a70d12129c50d8838881710242078b8b081622fc4b995b91709102e38d87090d4e1a24237883310d60f6c48f86bf0ce20f8c31682e9095a1d02092c85f09f2018c22b86a71082049429b94ef340a233441e886b094e156c204862d04a6000c5bb86830e36552457442538d121c443eb94ef119a21ac2ad827108ae1a9c41e84a901da129c205804b106611dc46487710fa625cc48f857b04a504960928b5f135620d2092c85f0e12018c22b884109ce04943a5871d0d4e218c41e886b094e156c204862d1089218e45f88cd12050496031942f08ae1a245b48125106220cc99588bf1205217e4208b9116f62c64110944085d3234c296415785d20534207815688ff1a2423f952e90a32dd47838ad6909b2dac7838ad4909354e49ec80ac908b55ac421c4ef2dc215bc2e485ea8143115c3538689106620f4435887b08f25354050878a8a8f4eac574406396962d340318b3f0e661bfc578406388de210c2e185c700c63bfc2c78677152204842a38b09169a1da458f89a115e1210e031846f0992210498c423793422c22031c23710862d340318b4290872cfc2e48b43169a17cc418932b2bd62c2211bcb41046e2d32420c46f166120fe3ce8834906f2d9c57a8b2316ca268458641a592c20692242caf516ca121441ad441161904ee1cd813a8c8b2d94322867d0d0e17cc59f85d3285a2d74a818b4f0dfa08fc58646458be61914418c4bf10da1762417c4ed065a157a416c00516dd20ae25c870f299d209625888b1288e175200bccb1196a32ccb5a801719351d4619387508d6730d4359459d8da21672410c39b330d1c5e34493a327ea028438b480b9cd6202c45b932b104200145a8482195ca2faa405ce692d6a399a2f9cac5158e202c45b932b1592510455f417d802605f42f94811874e0c5c47395e30dd51ace35999928b0316040af480b958a5a9c55e48098df64fba00dd425035a006c00e412588de12fc23985c3293d007600e812489670074259429d803a0a72285c01d0a15069600e81a4890700742414803803a25d20c5c01d031502c600e80b082170074085474f803a1d3a3eec01d0fb91fe600e8a208523007414847f7803a3efa3f6c01d1af11f9600e88408253007409445f9803a17e23f1c01d1db9180600e8600836b00740da4369803a0da2248c01d09210a9600e82a48483007412047df803a246a260c01d09811ee600e8a4c8f67007452047a5803a28d23cec01d145d184600e97be86b700741ad44f1803a2242268c01d14490f4e00e8a1c841f0074a3141af803a28620a0c01d09e1030600e8a0e811300745054073803a280a038c01d140101be00e89f880db00744f84053803a27aa028c01d13d1013e00e89e280630074018404d803a0222021c20f2ce1007e2e1856b0b8d0076021801f003a1e74037806d00e201cc0028915124a24e48ae893a808700743ce8005126100ee0d485ca804712e47fd401f8f3a00144c9801f00761704011401f803a1c54498801f0076263400a891d0972489200fc06f0f3a01b4002820a803b01bc03681c304160134027801d0076008c0a083bb08510076036807309a201cc037806d00e206bcbf280c107165e2c34e979108de070c10587df0086007c00e804d009e008c79e895d303e014c214915b218601448a7842f076e04fca62826300720f4c7c085ed2a6d06be037879d00da070c105801f009a013c01d8023028210a41d9813f168d05063ef81c30b5251d2060c06f003e1e7403681c3041600740d7804d009e10a43ef83b30c2203045a387a50281184600f81c3003a06bc308805180de01b40e1820b00a11846037879d00da070c105804d009e007c00e81af08521f7c3f183b30c222d1c0a085bd1326173a308c01f038600740d7804f00de01b4105804d08520ebc027806f00da070c105801f003a06bc02687e300e6599486184290fbe0ecc02987b30ba617444c687390fca1ee4308922c8fcb1e7452289fb268a28f23f1c06f00da070c105804d009e007c00e81af29851f7e0e1899d009e01343ef84888fc3072c89f47df803e00740e181af009a013c91583752e25))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc7d581b513c23f547c2843f0092038478480ed012a4f920bbcf19004a097c2ef85dd02ee3f5414086e51eea3e1419987c105ae0b7406f8f0882ef3c64012853708923b642f085df087e099c4438889103e1f0c20a822b1f823f2c7ba85b9090e101a0b8c6df1e86097c0bc80711f2a178c2ef81df03ba3edc78480ed05be0f243c887d1104609247c28279262a3eac1338fd480e301c47e584871be901c60388f54812f54f47e0407187963eac2ef85dd012e3f2422587df00e205dc7ea81e504fa3e147ba817127d65cc40ef81dd1e323edc784833305c61f020b8c0370bbe17740a181710f1e209a04bc10502f20f2c7d58fc5014a178c2ef843b04ee3e7c0268f8504be0a1413e80491faa3dd41338037110e217440a806b0f9a259c07782491dda3c2416b809703ba037a13bc43b02f217842ef844d08823f547e08267110e207c20a8537152a3f3a115c5e30bba0ccc115420f850a083a133c5df0bba09cc21f863c833717842ee850307d905de13b807082e3155c7e0804b014a050c219876a828717842ef85370aae3f0421984148263098c1338f950fbe3f52052cf55079a3eac0ba817102da3f2478c8f2f02ee3f3a04dc09b2472019c04d923706f6185490f409bb2ce019e03395952352019e38a8131024a019c04d8a9d2b4610a417b914d2066011c019923703364f1415f80a524265e8cbaf81811e4613e428b85270c6a421ca8f863104fe1c6c0b79489005648ecb9993b6814b1c54098809b024a019c54e95a3085240cc91b82bf278a0bdc0cd8033229a011c052819302da050c8f3826b05ce480c4d684750e2a039421442e78e2a10a4a1c88ab05da0b9a15fc0f101e6480c91984c929e612341754143a29a05b48198033024a2a74b2c908705d2050c07880af240665ac15f834d1875050e9e2804729120bcc27c85370a7a05140a19231010a5842174c26f04ca480ccb591f6833740cc019914d008e1c542148125153a04c437186e90dea066c04281690302118c30d921309f20d948c790870876162c42c80f328c20ba4137900f24050ba68a6965723cd0296092806701362a7403e8715014a04c40c785d285cf0d346a8419b8dd218d20c7d3cd0e3a18d204dc0670e2a04c404d95a32c4205e4abf85e5041613cc38480f905d2017c985409ba89a1c54092809b01f23eb410598ed098e05a430d8f39031e011c1739015209e418401a843b02220f0c825826f01ea066c97042e7808e00cc0dc80f30222448c88683c308764424a65826f03370534179418fa1b206e4811409b8e2a0f1c14f40678e2a04940c995e300ce355ca26861102f20a7c1e380678e2a04c4af18139083210a491b806731fa5b9c0b28167243e0b9c03e8025273a493c24b809b0cea0e244fb8d068273568c923842882631d343a5819a814b568c8d68fad01f2462a033c715014a0ba409c824f0852154c85085630a6e41ac0b980670d02140c12b83150b8e3c9c42984950f1a48fc8d5909b026248f2033d06b05ae10a42a990a10ac615742b2853709f21c241f397ab00ce5bf442d88530b861ff43c6874b0ad6210cafa986f212a0abc0c78ef107a1063e8ce8ae31e7a467c1e4908e8273049405282e90e2a10a42a990a10a6e48dc90f906b278a46a47ae81730b12063c42a879706d613e43848677027217acab58ae313ed0dae34085c70a061254917424f849e1c5218ac067062a162427c84370862171c793849526190ba605287150852154c0928b47153a093c1e283c105f60b4c02c99c90542008436b9a4330dd093e12783a1073a337a127cca30746364a052c3c7289a355c38a82e90d0202944bb85c7049e03fc1208495255241e4169999125cd093e38a89770b8213bc2e3871d024a093cc76820b098e225408882d327760e14c7883830a8261bc6d088e2849f355c09281050e2a0444169838528ae499c1278cdf0742328a052c2e9289a355c38a812501a61eb407f810500ee17042e3836b0b4e17e4052849d0d3a04440cb8ba510ea0e961cd83a3002d0daea26817905d217041b58707080600b4abf436b8e961792174c7092f560ba40bc83a50bc90ba61e6858f0e3a02b4384956b25663d3a0cdc19b1e910ab64718468833b5cd41f3412596f62de45be8af916221c4c35296a7116e4cac3ad4063835a0072030c6b10951000e0318841000601845ad8b910e86115c35386892a5e504c23f88bf170a18b4419886b0e0e1eac23c86c307c61814b9b866515be0ab4c288b8b0e360f6a030c0610386018c4208125033a0dac1748b7110ca115c353883d095221ac26c84cf0d9e1c5a1b5c003033a11bc2e2812500c6115c35388410d1250bca09847f2a5e18b445f883310d61eac23c86c307c62134156898909923fb20cec19d024a0184001806310821a241b5952f29de22fc2078837075220fa207c5c908ae20cc23c80ab0f560f8c23784c90b8e11c21b5c19d00c2000c031884108de53bc5b285c90992171c98c419d824a01840318841119a23244678833110a509c3b887752a5e0ba40ce85c909de1c743a586890d1e1eac5c183e306d65b8434d84090c5a190c44f8b8886d715d4c8b8b7a85d352ec5b8419d919e1dd44648771024a018ca978b651ba22dea092c0610006018c5ac942f16a20494a778b4f0b921da459099d71615018600185f3033a) (ReplayFast.packedGroup 6 0x2361c1832d2afd01de8c091cd038e4bba010c0052bc60082035c4dd00ed0086002806b0d6a46cc01080eb077a0082045c6513242376a010c06b2e6a022c04683c7223e455c08a92370042495c0b78097078248641a286f0812f025c1e092188043023404583c70782486404b808d01160f1c0359157246e0f142a7920b06ca060c08a911f24324a7c3d487e7000a04fc05282d705ea0c441558020814b0094cd396e8812f09ac13791eb32d6482a045c06b011648a204ac0051f59023e950817f23120d2496d408d80d65cd404691fb223e455c08a808f02d2060490c834d04ca273c3d487fd06ba4862047c06b2e6a02348ab811523f6012488f9229000a051409f808f01d203f407d92512416098c1e0921902da0d340a789170f4e1e8408e946b24ae1484921408f804a0014070408d80d6022e00286b480ef06645ff406b80ee0f1c17c406988920b52032c0ff01a5010629d8b9080733f2c0208f55020e00e47de84492c8d01067aa80391f7a01ac7e4844b1f8a01047978047014a178c2f0818700d23d0c08a808d1dda00cc079808f0ece1d943ca878501163c2407c804d04be01943bc8f19085e60bcb1586031f81022e0208f2f022a071404540658bc2178c0208f2f00d23d0c08a808d1dda00cc023808f0ece1f3c7e280f300723ef40358fc90896029403f825f0ef2019421e8fd4811b00e47de806b1f923f2c28c84950b8d01a60358fc900723ef403485191f9501a601c8fbd00d63f2422580690a6e35f2034c0411e5e00e47de806b1f92023478c810f006a011c2f185e1012a22843d187a70ece01a40bc80391f7a01ac7e4808d1e3200d42258fc500823cbc02380a50482549412f8f0901de5182034c0391f7a01047978fc500d63f240468f19012a025c7e0980908de0f5c45087a30f0e1ea43e485e30bba01a421e8fd50fbe594c7ca8f75045225c415583ef1dd9025e2f085df0f3102560e180391f7a01ac7e4808d1e3200d40c38fc500823cbc02380a50bbe17745158eed01e61cf439c80c91f550236290964a80d73d5403580411e5e02547aa806b011a10ac7a1408d80823cbc0e3808c812b3c240e5808d877a3eda035cf5500723ef40208f2f008e02942f185e100d63c647e585f10a4e1d5cb418f431dda0434019808f0ece1e8c04a8150811703bc01c8fbd00823cbc02380a50bc617843b3808d0f4612940a881711f8101ae01c8fbd00823cbc035808a811b178c2f080d081173f3c0208f2f021e00d401c8fbd008e178c2f088a10f461d9c0458fcb30463bb4046808f1e1223dc7a1409580723ef40208f2f00d714dc29e8096807300e40358fc90bc2177421b83eb08de0fb427c80ce80d700e42f085dd012a3f142278f5500d60fac23784ca80d702547e2844f1eaa061c083804d04be01ac78c8439085a050c7ea8fc10f9e200cbf687c31f5608ac7ba40cf8b8e3f2a064cfd504e6067a04ac5e10bba00e421a83eb1efe3f2c23784f90b8d01ae0358fd50bba178401c8439012901ae2ee85e1007201ac04ac3ed09f258e2035c4530306178c2ee8069086a10b47e28fc109e23e547aa8143020e1f3c02697ed0f863dd411482ab05620ee4776403980723d52032c0411e5e178c2ef818309822adc7d5824b1f0900e640d87d50286019427c80391f92140cbc28f188073206c3ea8143102e1e24406803900823cbc02380a5012a3f1406480e9020a03e407f806b1f2a3c24776813104d259bc7c28f7505565cba064c0951f8a061c40d87d50286204c40f80390bbe03247e08ba31f9e14dc06785d28193203440d80411e5e011c05285df0bba1114064825f00d603bc07a8f091f2a30b43c78fd4812b061c40d87d50286019427c8813103e20540208f2f0bbe1774083844f009a35f412f85370c7a2e8c7ea8fc110062adc04a414380823cbc2ef8437086a10e42168fc91f8a3f547e08187020e1b944018095afda3e147d582611ee90196406879f102600e40208f2f008e178c2f081431e32043c0328765000a02547a1817702f33bb4046842b1e1105de0a1880d0f3e01047978f1900ca178401c8813008e178c0878765253a001404a8f43014a54941f78f09145606147d583331eea0b047ca826f01da01aa04acf190372025477695e31e11050e409803900823cbc02385e30bc25c9408681190eca3d0c04a808f1e123bb4af18fcf019f010479780470bc617840ed81e31e863c2408a817680833f3c7aa817900823ef42ef81e10886568cb1089831f823c6429b8fc9086214bcbdd819a80e31394a4e40419eaa06d47a181432b463c640388f951db205e4b10957f005604840678fd503ca07cc7d587c70bfe1e6c7ba804114563bb2067c1432c4214dc0bc80711f2a033c7e285e10bbe1774138843d0d7a18ec443881f1f9e10542218fc083e700ac78c8ed903ca3eac137822b0bfe3dd20f2c4f30c6106d636f8f5482e314dca9e41439eaa07847e740cf80e23e5422481711f923d543d686df04be3d0c0f281c303be07747db8f0905be03b404a80cf0f22203c3e287d1036a3e1413c827504f63eac7ba8fd50456050cb988f1883cb11246ab87ac82e305c47aa41b58bc6177c12482db05ba3edc0f98f0882ef02543b24171889201c47ca80a50bc617840bc87ad0dbe041c12f8f4302e25884abf95a3004a04340908f19006a)) (q (ReplayFast.packedGroup 6 0x77e00283cd077a14dc0eb83cf038604842e184c9002e00fe9829195259200fc96e4017953e0492004c2fb0012023c28f8399002e271465041dd806a0aa20ebc1dd03be0f3c0eb827303c2099c17d86f683af0f1c0eb425d8ce2643a0ebc27704e6077c0eb81e1079e081c104827904ba09ec002839884f70e144b08675054e28ec0b1427990320854ce482cb1df909de0ef81dd11ce07841e682472e6a5cbc4a44273878e077c0f092ee84d3365c6c58d990d0e25f425c8d6c84cf321c85782db21710996153803084c7000c59d4261a2a2104a12dc133155d092e2c7871d07ce568c056422b917a232caae40ed81da09bc11542498cb259b2123c00502f100fe137803e84570b7ca904229ae4e0d0a10fc29705a219a4375420184aa4f8447741e5a4ee4b4a008c07901fe0a6c00880b731aa5494bf583cd077a5c9cabc88e70dea0cb4c37860103ca190c35c41f397722e6c5df87f5175502de1de838480230a6c00880b68347466c953834925c900460088079030e03fc0d1937f098d068e195832d01fe0a6c1be98d52a4a5fac515860111ce4f7c0d1401180f20cb407f829b0022131c1d4987526fe00140ec97eb0b42239c9ef931315d101e603c92fd0536478c2e141a38a3e1bda03cc29b23c643f403c81a30b6501e63d2874f2dbe0b2c03c837d2c9a5d34c79407980f20a6c8f18723003d01e6b6f82cb00f207cc1de922a83e70b2cb93957906860a04c3740a99a2e359c7168e2f015238c203cd74d00f10796140874d0ec1068e27481a2834f1c242af85150e81068e3d281ab26ce171cbd680312e4e0ef4914411ba75a547c08d8382833f08441c24143ae4e06fa090c5c90ed21d2c0808143282e5b549ea866b045a19dc5488aa333060484bf34143831a17243b4819f171a2e4459681431631067e09281a3031a17240bc87690dfe067c59789bf16362e3c3b787530d0e2ba445f91e52a7621ac1478adf169a000cca18c810c5a64b45c5862f170a1014bf3800e833f05e42e48769033e540c0d389a1160e000c58b41a7963a000c595419f82f21bfc2e48769033e1c4c4d0892f1655067e2e493d5031a1da40cf8005024a2c142e48769000a05e437f83272bbe22dc9959373077e0db41b88ae9051e44bc584875928e62c1cc968b14833f00140bc819f169e17243b48b2113422c2a0cfc00502f21bfc58589a1164206a41d4934b15a22cf434a86b1337d067620c82010be505560aa8ade82ef53f41fe869928a64274250415595b604ec56e9129285a2b3a09dc04102aa05c409d8505284a04940bb85f315b61a1456f819d159e12e438483e70b1e1c749d68741030618b48bb8acc833b05dc7ed815482ef04ec56d813b02aa2b7c0208acf08ce04dc56994ef119a21ac442942503522b34a8181ef0346069c7d2812502e214140c6868532fa650c3c58ad90c5a0c1c384871b0ad60c8c3598ae92d2e1cd4128973d0fca54f424c804c827705540208171284a0634233813b02ee067c0ce8b851652050c589419f8e1250940d581ad03061c8c91487e5077a5c9a0cec68b0e9607cc33b819f207a1a940f2819d163107ce345832303e62e4459786fb0c2d07ce19181e5160a0a3c30483710be651fc09b88d131ae20da0f2c6a50e26644c0ce8b2c82ef04ec0aa804102ee0e320cfcb91170a2c6c59786fb0652185a0bbc17102ee2e145c894bf117e52a40c1871b033e2e2a0bbd6ab003605c434581250e961a9433b81830c8a1c3438d98d7119a2324a54877103ca2e0ccdf934902ed0796352819d1712067e4b58178827705545c784670e9601041fd819f026e17cc5c6813b165606d600d8676833f5094a8185d303522cac5c783fb31ce2c5a0cec6911f0d055656a8b6f0d162d045b9812502aa2dac5b886fb0d4e55443898b0e82ab5594a7e8b6d0c5a20aa020c5bd02aa2dcc0cf81790dfe1d1c0aa8041116e513c0ce8b6709be223c32e96ed163506760aa819d033e05e456f8041117a1fa437f874d0cee0c8c1958231170a220c11283e3067e04acbd5419f82aa2e420cec155172206743a3815515be2d3434a828f08c22e3c3538e90833b05545974185a71a22dca2784ba82ab06740aa8185159e684456d4185830a1c4c0aa83fb26e106760c2871302aa16f456a85bd32524dc20c2c5bd161e055456586951c6905560c28b2d15ba04942de8b710e9a11bc27c8b8d0d4a2c64a2088cd02f252a441e819d090a19dc1958231170625ac99d8b4b02aa5b5a0cecdd9169506162de818516e22b740ce824711922004b048b18833b15140c2c47d030a2c220cdd473162906663888776830b16f40c2875d161d061635885bd31ce1d7456a417982f22bdc5788b031602684457f417f833a2a420bccb0115fe000c5778b0302fe2bec37d817883075aac00d856a82ff05fc579818189d216f4a12950f2e3641a20bfcb030dfa05e6576892e82e3119c0b8417788ce1bec57d81718ff2165ca87416f9672000c5c6416da5464b0c16e90c882a313d41f0414f8e96210a0a1c3950c3904c610f9228823b2764310411583861caa087c4652d71041e3a6882e820b012498840f380a60da2026c5950b2e0132077d72f0d464f5a075c5330fc5023636f808c81a30e741c98016819f0e4412d40c982425cea047c17f011d0296abc934b2776007204bc3ef2551) (q (ReplayFast.packedGroup 6 0x5482043c2750e2a0a1c36386c9010e540c12586ff177e12e427c8253175d092e38a84b90d4e0a22043c27505960a1c38a827509721bec1ef868705ea53bc6008c0d049653f444e808685eb1a1c46688c910d6092c98496bd17f50a1e13a82870596199c3998c00859730646ec8bfe850f1c5413a84b90d4e540c2648ff71fe60a1c144cc1917c2635c3448457340a233443d8c11107a21ac9d584a70d7e2e9c2048736850f5bac38a427597ca09d45f393ef116e4cac5f49441178509d65f386ff176109ce16590e72dbe5ca2134c869118626ba131c00501ed09864d296d88497509c3b89979295903de07b883682e300dc1ea41378d0e1a145c140f781ee2e3c0928b91169a000c1898b3b16b604dca7e8261170904de5c78b4d172218b4984889d0ee25a9c0bc40ef84ea03bc3ee40f782e22c6405f8b8d33ae2324a13813702f205bc5a580f732c22dc207bc69d16962c64ceb88cd110a232c194874901ee2ba4c968b8932fa1db45c1818116b103de58c87110a6e0cc436c818d284a2d6426b892b17060a1c07b41718e2205c40bc86ff16121ac4aa88687162d05c605f89a102f104de05f8171026e2e441318b8c826f02fc0b8813704962e3c09296eb1699092ea8888b726566554c6b8b16826f05c405f824b04d21bec09b4269817e05c45c8824b17062e34c6b8907121667c40bc424b84962e445c680bf02e2098ec898b18849702fc0b886fd049609cc4b28b1684972d6c5c7828904c505c656e8adb12ca2b7a09bcb8504e609a2065d4fd0c8618b41b78b88817f2cbc05f80cb165a2cac3438b1f000650b41018b25027616f4a12846702e21d2c34e870d0e221c3c0c4883717aa04dc2c7992d04960474206817a82e32cb458f86b10eb623243b88171164a68445954171817e2cb42de8171297e2ca205fc0bf05e90b66c8b82d932850bd65908e4f16590bce1ce814d3456224a178d4270ee226ba0abc5f316922e1c5b1815715d10bb6a9498a92a4d0bae37a832d0a1a00c2148d1a3240607248494289824a2e445c7868705124fb445f886b171e53f43168b91024a4c245a64289a9fa18b45c886cb03022dcc5a694ad1fc64c22130c26111821dd41228b8e84c32e3c4048b90848b0fa45a6423b896a60f2101cd4d1b6636bca208db111921dc4b538d0082af0914357815682f7002c3a0409582f6025410485d282f702549bd851d02b30f1c97e40959f5a02541e783bd02f61d343a58eff19c205620bdc723025905660f1825d07323f720a7d2ef2302072c86040e38be63eb4149409d9bf20ca46d1403f926a324c35e803f013a42340e38fd2813b072c0e49140807f324c49a86bd0e3e00fa005c3c1001501be03799c905220e24235846d00870cb4018400b8e761cf43988725076e0f341e582eb01c605642e9814f06c60d842d485d30bce1d2c2f2818f001626ec02182f70be5010e164922d243e48042fe90ff1ed9002e11d84ef28ae4d2cb9398f12776067c2a0828901ce14c49928fa10852171c2f98043245a487c900809d0015038e1758361079a0edc3a587250e621cf439d80050b9205ec91482030b4e16a4176938128ae5c9c9dd81a5070a067c07182550cda19d404086070c4e109c1238ae902a21b641f195d10dfe09849f683fb27f6148a176c5c9245200140928837244e15dc17685bd02de005c289897c85db2d6c5ac896516ad015e02b8b5885d70f349154203991e080a174d22905cf16a4915426197222e144418ade81f710640e195e3235a568c5a382e701f64314130923885cf070c8d68f6b07a217a4a9342e3abc60bc487341e583ca446216fc6db2325039607480e526a10b762309349117e22dccf686ac85b730ec61b8c3f1846310425c96b32d4d0b569f788bf10d620f434384b92dde4eac36a892885a34cb43a042bfa4e64abc1589052857302641ba8078855329dc6d9428f8e32212a142c4c30c6e1afa13fcb67090a2d8a021c043245109f64d5944082071cf4081427b853a55b2132d9c904ca0e2213cc4b10d62102a0e7c807029a064c0e74277b1061a4c0c08e2884e70e54b0493431115044e0899798809f19dc2e74025805600940c4804e84cf08bc2a186e32cf9097e0ca94f92ec508561d3838b11cd050601881411e99081e35e926083fb1e941d887b882db099c0b641e18572462c3f0908a83bf1dcc2be413f8642484a09ac5ad2e2a1802086c43b2699042e2e180410b8102de2db898b0ac102c60aa8ad080872d1c2479224807f47648e886bd237d00260eb800915220f1c00281210b824bf2004c71d079a075c10382090b9200242e087090b1e02b43a084470162108c9ec802d027e5eaa004c1db03be0ef41e38209016e4a440048043070900260e183cf03ae14dc1de83cd016e4a4401f82090216097c2e488dd0a961cbc2c88739040e07840f181db03be1c741e3800904ea08543778593067a091c7ef973b1322079483f8135021a437488780f509fa07f210ac551048e5e140f28f1e816f082410381d7079a07840f181db0b92077c1de83c7079e070c05b86e30e0e4f344ca8383000a091c2b393a700123f9cc0693d706020e644c840b783c6076c2e481df0e3a0f341de83c703ae0f3c103820903861d046d08215008602da10ac7410162002435d9315042a126a0f0c71d0e12163c42480b10e81) (ReplayFast.packedGroup 6 0x87402080f3024636946b7875d1b0d048e02086ff08f503ce6968d351a86135468e40b981721d34273815329fa0a041fe870b0e3a5eacab281810cee167c0968101020e5cd4256832b2a8e01f444a80f3274e56bc35c85d1058e0b041d683d081730ff4385871d0b1e5eac0c0953901721744056c041000a091c05f8b1713422e3a04ec6770b81010676b8b8d000a2e340208eb3182a06546d183a1069e219cb9f8e5a8083396c76b86b1024630542be9385015a01041d0818d119220040c540419dae396c3588123182a15f49c288cf0eea0e8438980ad031a1044673814d1c4e02b45c6809d0b5201041d38d470e3a060c73e977f30f105369b18ec2815b010404e8e5b1d863b5c0918c15015a149403785fb24ea1154182857d0e2619241d38ce6815b3b5c72d86b1024630542be9385119220046fc839b2a02048c60a80ad1bf1027676b8123182a01042778e5b0d6215f438983a1270a3b0c46688cb107a1fcc0a685bb0cfe19cc23391251c4e0c148ed94d52b1a4c1c06381c519ce0eec1d382ff013a0d420a6ced71cb61ac40918c150afa4e144648801074206340a6818baa0237e20a6c14d19ce3b5c0918c150afa0e841d392ef078e48e20a6c18d1dae048c2be87131cb6104460a40419b46010460a8123800a2e32020ced707423a6c6a3832500823b44294943b1196233c3f987bd1126272411e8ce7029a37e40918b8c829b0e840a683a7269e074c0c680c728ae0f1417d40419d36351c0d18e7d064a0e840a687190316339caf38199119a232c46488cf09be1f6c3f988010f7a3acc4498b8d2d8a01046fc81d305e6322405082e1305a389a020c7192bce232440083a12d8a37e41c5804083171c6c74d8d47034639f40e186b704a2062c2b581a9300633e43168ecb2c9a196c40e95ed19120a5c18b82fd05fe0eccc7b41a99a8e0c941d0823d11261fcc32d41a3864a0e843a2814d0e32135c38295ad03323b446739997034608f444987f10fe6660446586572e05068e38d871919f218ac7658409114e19ba0ccc3250e8a053438c95e711961fcc42787d9139215247658b351da1062e7598e9b171a065420b4041838601040c6806d0a4a1e92020c7192bce233c3de83a1029a01040ea40ad83262e32020c0cd1cb5008e1e7818b004602b40209228815b02b407b83cf0242058e2e19228815b058c01183cf00e7042c91440238796062c1dd83cf063a0c5c18f804d00465c9c0d2896102c65784275986f2452170c300840d021d008e0c5831d063e01341e5870901ee55ac38e831707760e6405f8125079e1dfc91c8023015a056c039820f2e6a1632011cae90ac6187c0bc892d171a2d2c0118b1882c70eec3ce83bb12c20f3c0b1418b87760f3c0c585c1024203dc4b08163a70261d40d49649054207ec678816283170f3c91441878ace09349ec416da4264f148f389f704d640ea0acc00516c5054637f82d481c7407c8a3405f801203da012c3bd078e4bf44eb85c103fa03dc02f86e10dda1b9c2bc802501fe0a4a012c05f0dc21bb437398ed13ae17bc2e085c708ce054400b80250a16355ca2683cf01c6125c13d8561084205b49cb81eb02b105b647382cd1032056614c8077036e2f120a8c6ed0dce1b842f780f92bc6038e03b80e2827b0ecc8d6412981fa081407040dfaf6e037a077c3a1073a3082067c0cf08ba0a1a075cdfd1bd222e46874097838610a4a729192812b12fc25c8e06811f367460b947300c723243b882f1297e577c5fe8c0917de0604aff8bde802f0ef403180f7076a0f3c0318017030e082c07c80f71aae08042e982fb02d9005e03180f7012a061c10483a90e5e0f1c0d289612e4e00a400b808f01de025c085840101d61662077c3a9079e00440ed934a811f1194129835b299a35f200bc06301ee0ea41e381a504120f3404a8179079e061cbf1808f0b8e170c28885190b0e61d423583e1002e078c33a90d5204a04f40c5408f878e1c8c03180f703ae0ea41e6809502f204942ba87f703ca175c077886f011e509c5868b0f29ae2c1a031c0050ba658d42ba8063010e09d409495030e2a305c5ef8279182904a60319635010e305c5fa8c1503322ff2031d63500c614440ac4063812a061ca78820b01f203fcb1a82cb27d60544bfa82b300c601540748d57079e0f34094971504020ab4972826f03464c648989317085e4b82156c2cb2c6a4fac0c3820b01f2018c04a94f101fe0544bfa81290b860ab4ab882f4855b1d3404a87230a3504a660d85190b86238c15682eb070e0ec409442eb86560baa0a8c063059658d40c3820b01fe03e46ab94f1012a0f3c017941f09d6080460d85190b86143455490d50e72600a031c2cb2c6a1d349f58187041603e4a2684e900c611acbd6850b0a32054486a963b06f20bd61be814e80c758d427482cb0e120bd403183d285eb1d34391855e8597061ca7882cb079e1ce41e392f685970ef41e38f6d25dd0ace1e7916f21721df413a92bb03960ec49614289869244fa0b6c16d15d10a1e08a8b9c84a750940ed9502813358a4c1880990565092e466886b0e2a09d4cbb8c1481431c6c0c1408784ea1a9c38a85d30972021c4918bf712422fe43a18687285a2fcca81867d099209e47f98863001620cc41e886b1312028496f936b0f561a5c98493f50d824eac0ba80f10872)))) (q (q (ReplayFast.packedGroup 6 0x1a2c3c5827480d302c45f0942517e2232c3f48847119a21ac44285f3179e30643a2893307162e5c5de868b064a04cc382912733760d5410e822518161c1cb8f83ff0d32590c1d983c5078e3044306862d00de1c54ace83e300d264c4ca1889f092a136c06a8f7b03e902c600e8c19179e09f438a400f866e0cec10e8703001e302a056c3d72fb20b42051cc271526028a047c0ef05b5010e195804281170e1433a866d03861d348de92af2402071c0e4808d0c8241ca029d34b033d01460b581dc809b1d34028402b822a033a00dd6ab0035009e1de84a2803b009c02688b7289e00ac00e8b8f0aaa3972020c19510c1009e04580530056070c2be801d008257ac46494070ee22cdca5f80271701022e01581c30afa1c4c1d0801d2b320102029c02b038602e42be404dac160102015c053000a2e3c0158005011500ae00e80410c9e194c349868d009a00acac982f1116e2324a27859d0eb5022e00e8041285a2d22031c2fb04ba096433b40098d6e0eac004841d1e76030406d80d92d2e097420f818902ba07ea029c041003a305c3ae8274805700ac73f8e29004e3b32026c02b00c6349a00ec1df0056013400e80b91cfd007604584e9009a070c056805303be0074a1285b502920f4c3dc928d03fa0bbc2b583a708da039c38d848902ae5cc4615401d809a023c00e805303860f1c6ac408f815a00741c5808b03be014c02681c3008216f40a48c53078e1d5445b932b2bd612f474e401d803a0ef4056808f00990076056804d003a023e91581492451007600e86e9015a5784b93870901160e04152866d337a08e4ab1804d00a6077c1e7801707de1d7c0a4971901de4bba00ec08b015a06b4026870909d2070c3a5805303be060c2b5861306fe0df400e808f079e005ca268d57042e6354298817b0ebe08a41fa824902920f64326971925de1adc077408f815a022c27487090c26013404781492455023e056808b09d21c243099228809b022c0568053009a2fd45dd804100562fbc37f8c17011e02845ef970b04e90136056808b00a6077c0ac8719000a01049c08b8f15b601345a440ad815a077c02080b11bf62f5caf588c90ee2564c68540b183be02b47b6805301623a7460b80f7039e6512058c1df08fa0102056c05304c5022e04580b080a7014c0568bfd0117077c75a95eb27f6022a056c82d00a702b40ef802b00a639fc5f780b9abd623243b8802b0082564c693405383be1d2c02981b50172010408380f307cd041e384871d09de163c0bd80b9008218cc7a78f8d01e7052460b8bdf177656f4389869313e5014e0ef805300823db4083888b1192200407986550d264fcc6d741078e3a15ac1918f6d0082305c7628e291cba37ec13b8b8f03266514bc18805025620cc76f97aa81e73db402096311115014e2c7871d0e1205ec31684ef0e960104a1285bd004e06244ac8f8d2b460f8c424856f0c32047434e813b1ef2014c76640b98b1e2a44ad195030e3a1c24116817a816320b45fe408b8056202c02094bf2bfe3aa40138e1680c7344c0138d3e80a701046f693451811013635893708057010401580532ace018c045804d015b17243b480ac811705640264063809a001402980410dfa2dbc26c93370e260104029875d1add014e379804d80a6018c026804109f235245c795ef03261eba029c0630082014c2be4063809a010460b847d0af90136020804d00c6013460b857d0e2656f43ad404d8afa022c02680b11d6a1d340208b8f2b9e57340ca886919161efc0288ce9073a07440668e5c8163014c020404d8116010401586fd016202e4af587130456232442787712b12013205cc02b051e3a72058c04109f2014caf7802b171e010437e84f90ea623043ba87b70bb206ec0c693d502920d7c1f2409b8b5a1014196832b0d720b8c3d981ad0695022e0208dfb00a736f4af5404d8082564c696402b824a013409280410056363ca3e9944805700ac6f2838b00560a6c09284f91a7258bc09991190292446a028c38b102100ae092804118f2581c45b93730056336c02881c31d8a4d546f283a71a7204cc6c783a101362aaa028c125009b001438a402b808231e4b0388b7265667d476240278e161a640a994fd07fa02e40918027045e00ac2de804d09da13ac0288053053a02ec24e845102123cc48f1838b0161013605c8123004e00ac2de8153045e53f414083fd0d321c2c2989565009a1c9cb3080bd021e022c85b8d612e2e03f40588107068600c43098340816303dc0a680050b9a30aa045c02702a653f414083fd02461c2c298804d017a1c9cab2802b01721cfc2de822f0cf6014c2b98189020e03dc9c980050b9a022c2be8219051246ea015c153045e12448344027a9fa18b405c956502c2119c07986730cf6054c1408233004e084409183fd0d321c2c27c802b0a5a114c02681772c9e5cb4c0b9047016200142e6925c816302c402041778466010424d81091e6203f48238177016302c45a48b6f05ba2ba20bbc0052e2a0be2015c02b021615b400280b70b9a30ac14983b12fa20e320b0d56502a653f414082330056009c09180b90c5a0ff434c81770b7a042c00297150b9a0fe40cc964f302e4e5c03e816109122fd45f28bfd09aa303a0ccc49d1e6230aa0c5c3bb0571053607b80050365048e05c94fd2aca060409581530c5a) (q (ReplayFast.packedGroup 6 0xf3400782fb00ea082c7d680d302d2035c8b591dd20f2017405f88e7018103168b891c1038a42ea060c0d304160f3ca2680c5302e55b401486d70ba2174c211835f0b4a225205fc43b05ae087c870905d2e5e09bc37c80c1208501d600483cf05f6097400a83cd003a02ec16b807d01d203fc10f972f017e1c84396812d095601ec0cb90e120ba410c21d81a100ea160406b86f9018354843fe82af2b4d02fe00a8009001e00fcb9a82a281770f3c0078017098e154c07c83bd0e7200fa05cd22521da007425c80868163008c6f34093a456002400780690012003c04997350279024e6158014810f340c0998db480d3578c031c3b30831010644c801c80330054011800900320e34031804105560f1400780872419018e1e38019801206fc011800f002a006417483cf1aae018c00a8009001e008c00c82e91aae0f3c0df92bb01220f3496a83bd00d24bba048c2ab07de08ccb8c406385d20ef41e685a9003a4bb496992b92d6a018c46082ab0f6e08ccc4581bc810f0f041d9921b247201a6031801c80830054004800f004600641e28069071a0aac2d4801d07820eccb5a9219246e2304020877502ea175a034c3c7241616a4906405f802a00240078023071a0aac034404184de1a1cb5a897d116e230407a84c30f761edc02081bb00be4b82034c3c1078e0ecc00e91a52352018e34396b504de25f445b88c101ea130c3dd87750f6e01042eb81bb25c205cc02fc035073a5482020c047008a073200cc009001e00640208d050dfe377c3a988b7265657ac6a740418012005400c8041001e1894ac2947f11865ad400e40418012003c1c98015268a00646c440238012005401186ff001e010419382d30326641432a94f48083003c6f4814b1741008e0078d07268a34f200cc0150012003c0ca801900825e9c43988672bd62304ac98cec8033002400a800f032a007400c81852d6900663438195141a37a45088d0f2d4e116c12d86ff117e230410180eb12fa373412f94a90f6e15d426184c51baa06ec273812b025e08346f897ab2c060f8c1118a5c802b007400a8b910012003c05f8125169612e41108820802b049405f81790012003c33c805e8013001412380f7017e0c9c01180090b9204941e2801d002a006457483ab00d21a940438b1916962dc438e83950e2626dc47584b908c216144f6876329022d64253862d018e1c24204873505f6018c22c86ba810f02fc37f8687125e27444d086d10a722a5a034cb9100bf22645a64019864e024c5c88b4d02a22dca004c005048e03dc011838d00be01a457483ab003a000c08080130242002407b923924ba32042e083f72f55002638e8297062e0eac00c815b24ba170441d870905ca5eac369800880d302fc16b8399114a51fc46188d1003a5a9c5c8967f163100660ff877b0a1e049c00c4023800a008c0028069024203da034c005017e091c0348b4d046e2d2a034c05f017e01a45c8808716320e5490f408787562c645748713012101a637f8069010e0eac58d876f15d1021e0348b7307a20d4c13495930fde22dca2794bb16b6058c19c821d064e054c5c284e1016a2ba40aa869d32a501a63ae89a1161d00f6574830915b9003e00e8715001e00f45df96a711821dd4034403d801e00f438a959311821dd400e806987d209d201ec00f175600f423e8bac807b2eac389803d003a1a94007804d26e22e4a01ec00f173600740348bb7007a2ebcaff88b7265650f45d54069801e1a1c37d839f175500f60078b9b003a1a1c5d5839f007a5594a7e862d03e500f600786ff0dfa2eca007c5f318322f3c389803d003a2f641ca9405119a21ac38a806917c25b0c352993304e218b425f8689119220045de96c1172e233c3ba88cb0fd220cc194893712660244a8d961f0cc211e423980f1037210e4a9085db02ea003a034cc19179e1c4c01e801d17b20e54a0288c910022ef4b608b97126e24cc0348bf111d62ffc2f9809102662e9cae58235325a092c60840698be62ef460c8bcf0e2600f400e8bd9072a5014464880106e6546cafb8bfe807b00745e7803d010e01a2052c2a7071602ecad5408798321c54a2088c9284e233441e8bff0d4a09d42e894bb08c212e42538bf1081220ea034cc19179e00f4a2088c9284e2ffc13a808729762fc201ec0b117c230643528bcf0e261d6c03480a5179e2ef4192838b172e23243d880b909d216f40c0818318161b7401e40b9977a06342f9953f17e1029660c86a5179e1c4c3ad8069035a232c3f488cd01622f842f980a5172e02e4ab18bbd0dc60c8c00d8043309a2fc429a8c0a814b02c45f0829b18321a945e787130eb623344428069035606b402680c104ea04d446787751196213ca5484670e2a02940678031028213d41f08bf7010e10249bc8bf0819f1c5413a8c19179e06ac09a87130e8a050c1dd88df177a08741178325181620a434287030bea02845f884fb322d0296a5483e3019e029401883bb11be2ef410e822f18161a1450b40cf87c61a7443594a907e60fc46058bf10d0a1c042fa878b043a0c1c35540c1974e1a745e78c1918224f0cb6687f5181618b43c0826707e600c2034c8cb108e23340588be10be6119ca128bf100d2515cb43806d0e2a02e414d856926960e1c5de83bb065a117c8f18bf7017612540a086b881731c544358b971a12) (ReplayFast.packedGroup 6 0x6945c1840909ce261a03cc29b024a4e04005809b00ba04dc1c386e305b101b6004829b05ae000c09281790dfe01ec0438093169a2cec03c82d50ce62dcc2b8809b00da01741719687070e0d2cad5832d028202f4c0f409382f21bfc29f406da702017403640878d0e000c58d8b09160e50b4587938101423f841308b0a80f705e437f800905ae049435c96a7116e4cac03c943d033501e60018b4d16760b542d68b7280e305e437f8733090901a61d183a11951018e1d380de8033006400440258dc6156200cc071001e01ec031802500322234c7e82a10f69009603d802b00e20064ad18079001e00940858069185500960bf802480f748ac038c01900120f1c1de808c8033002400c8a910049006600c922b0032515c1de800f01f6078403895e880330ecc1e38018804b01e401285c124b901e6241800880e303e4007807d02ca174c0f0405d80e201e4015874d00f60ef402e407b80e201ec1d3951680f701c403c809f005657841e880430016507a03cc3171f3101c6008807100f216a41de802b245101e6038801106fa00741de83bb00561d3403c920d24ba16ac6ca92530c52081a038c01106fa00741de83bb00561d342e8818b00f206c4093925d0c523654801401180565784b9386e30dd21bd41968071079e0f340089967053651346ab80a7068603fcc6a82412fd65bf43a085ff1e620262038c071001e5c4c038800f06b2464a03bc00f0b9e5c4a038d5e1065a1bd401582150e9a568ca2180712a521a8491585632e4e003c0538077036200c42d483e10bfe48dc0f2805e80ef06b42e8406b99ba0334725405f838629d467f839d1931016639e87390386017c1e880130ba65f0c02c8793200501660e185d31c16016202fc73d03860f4400985d300323dac0be40598386174c91c402b8716002200cd1ad03fe003a00ac5a903c9002601583bd00560f1c00a8009036601642d4801925d9005e2d4907107ce005a02ec9a92a4a1baa02cc02b002a0024007842b029e005436f802a808b002c1e8403fadea452a015c009002a06cc01f85a9005648a2020c62921c500fe915802b876600ac91c8019802a00240c6800f0032319c6d383931bf900ae1e2803f003a00ac1c682ab001200540d989d90b5216bc90583b3246e010492b83c1243207e44a8804524be09b431440458d7a10fc92892b1214601140764041836616a44ec800f2d0a1c8c8c996a30e5e062201fc015007e00240d985a9078a0464b51802b071a003c1d98059022a48da01fc01500120464b519735001e0eccb89402b80120054af183dd001e0ecc04b9713001d0056004800f007e00ac00a806900b9008e12b800e802b00ac02e803f00120054b9a800f2bc61f2a00ac0090ba200ac0048015224a5e342fd4015807e0024007805d076600ac3a595e3002a0074011906b085205f485083c1212a07c41c682c305220b1c18182ab1e7a017c02084f9284a01dc022806b02da46a203bd09f210212fc0c9820280d701140e480ed087646ba02fd0a323ae48da020c05d071a00ac161803f0012578c00783b3002a0074011906b0522017c0c9806b0082021a035c0150012003c035807680bf017401f8009001e017c8d4806b98ce684a011c0150012003c05880231a761d44763402b807e0054004807b168e0e3403583c5076600aa03dd735007e0024007806b0f963b82015ca9d00b200aa03ac5c12f56173a035c03f001201ac3a585d11ed501ae01f809300ba01ac00a80210b8e0e3434e85c108ce007403a849d0b4a0f141e0803f0012433c2e982cf00261c740c3856f2e6a122c31482130bfd01d634e800929e6186c283965d21660fe4162406b801201ac03a92b3099101d600a805d078a00fc99e83c1150609bc1d98a9d003a0e341558009091640e47bd87390e42188c0f8843b12a202fc08294e3205603242b5804e80d713e400a805d004200741d983c507820e34155803f0012003cb9a96590252149c09f831b231e421c1978f7b00ea0a540354075801e011c89981932566089a035c43b04de53aca909603073a584a02ec05d007e0024007807b07760e3c00a91a71eb2064c03a801d017201ac6fe86a5048612bc25f910104061c84396942508c502e600e84b70082370a03dc05d071e00fc00a8009001e48a403a91a721da00740c980770d0e25f425b84af04760aa4a1280b880ef003c0c9806b1a1a37f409986a50486372c25f85bd040501d602e838f002a002400780b1004634ecb62947f11a23b1ccc3801c80bb00fc00a8009001e0bdcb9a8b47243e003c8d381c92bc6425a01fc3bd007e0f1c8e680150012003c977807703925cd486095e3052500fe004944d00ea0f1c1de805d1e6200fa02ec009001e1d2c7a38fbb074a12d201fc009002a0f1c1e68075003a02ec1de83cf001e017403d97350d6a04b4390803e80bb00241e383cd00ea007405d83bd289a355c1e7800f01fe578c30880d302d2035c8b591dd018a0a7c83c805d087609bc80280d1074a53ac9708037156a198c506407b801e12ac03d819721c24174088843b02ea401406883a529d6265c55c8397142101d61e38009289a3cc41de8009002a007405d83cf079a003c03a80f90d6a082c06981692276578c03d90e1022210ec1a3804720ba0d14a758196817f011c88140758012005400e80bb079e))) (q (ReplayFast.packedGroup 6 0x1744268802b002a003c15082d70e9a0104371832b065a0de40bd806f232e0c0c0268051028e0bb42b1815f03f23f1c924808300fa23d407096b5018e593c45b8f7b005e4cf481c8a830f76073402c86bb0b46183c19a805b00960a2a02dc3032c0651aca90881f1b8e2e8c28190f080b33be4842902a80a31c740098537000600ac1c7856f08520c6c8c7907b210e59a4b2791df01ea10eca7183c11fd20142026c38f054201ea020c0710ba2134400782a1071218540d585b100824ac48b691b9232501063a68040806b011400380710ba61c740098537071e1744268802b001e0a843a695a3031e15bc041836322da00d41c486772efd00d61c7874d0dc60cac1bc954730de118c8c7908706423f1cb3484f908760d34a2f4031a8865852017c6230c2a495a016d20d243640fc8ac91ed068a0ac416d4007805e01141e080710032003c1c797132a0e01f49cd8f8101d201fc0408fc30056027c00a925d06f20a843a6801d00b21a1cb5a81e9117e21ac87c921b24b2494c21d80352d2e1adc38d82330062007c016941f08ca02dc01e800680631c6c210873500621cb40c44035806a42b436080bf22b100be022807100320de4150838f2886047ca3c80850106013436b88f5005e5f442f384232fad0136038801928f201f49c74045809a0e3cb93945700e20a84022809f00c248aa022c0712ac60cb4b939457054206c40228d57085623d2026c38f2e4e01c415085d1008a4eec6ab981911e90056026801500e20e3c02d806d00d2510c03b406d80e2005402680690b9e01b41e0922a80db0e3c00a804d00b6027c0368071001e01cc2e797d10362046492e85c30b8208c411c94c680db01c402e4069802a013402d80690e9a48ac92e8379013901a6038804d0ba1016e0388038809b005403882a1071e0134034801d00b66724a2b8389078a1b8c19685d30016000c007838f0d9a01b403d918f2b46057c81c80832c9e23d203dcda12cba03f447a406da0ca0e8476384b91cbd016e03480150b52016c1bc922880b701a42d481ab035a01c4007800b003a0e3c268804d002a01cc3a695630c520f1403686772efe016c17d972f09a6464c0af916d21bd01b603480710ba501a6038800f00e6013400a838f001648ac1e2806905f65c4cb9795a3298d01a6038874d071e005491583c500320de400e8fc324ba00f43149002800f0de43a686290b66400c1bc8007003e133434f86dd0c150056038800f071e0f3c026806d002a00646ab83c72e4e024200ac071001e01a403983c7079a01c4026956328ae659c6ab9547002901ce6a583a119f901c6002800280db0b6c1d08c8c80d30e3c15083cf2fa20f1cab19457065a06c404f80619aae23d202dc50721c5015e314848a807b1bd427b84f50b56099201dc06919d60e746d340398ba20062001c01d02f200e401e8b6500062e242ef8b910e221d140b78b4b29de29a4464862d0c5e2e0ca7e8b5909ae660458c400380722e4401e8b650e8a00ec0bc800316e2635c26f88cb00ae2c62001c03900062ba401d992d02dd015e3ec8367170500f6004800315d200f401d403980062ba4004803b007200f638e83a707160854026831726965c9c0ec80dd03de079c08183d0807305e4b5388b726561a1c13f803900e218fc5a6403980062ba401d800904fe635c026938116e5000e004803b02f204941c580392d4e1bfc45f8885000601b4038827f169a2cec02d866706261c6c5b9818316b500e60bc80090076049458c8325071600e45c88713287a232c01e8b71139a2d643a2806d02de2d2c5b284b908c2137c06587d9170500f60048b9100762c64a1e88cb0fe60e2c14d938100ba0e141de83bb00da002414d8387065a1ba4b43800f02f22c641928b6502ce27247708b892bc609ca01dc03d15d205e401d96a7116e4cac02b943d2252635caf28485001e048471a8b0e807b00f402bc12502f200ecb5388c10eea091201ec009074e1a94150817900765a9c45b932b117e21ac41e9129007a015c00784e3024a2c2425c93090f1618b4183873501661b5a02bc03b0d4a05e4b5388b72656513c37f91290012635c24287ed2aa251043688b0f295a2c2201ec1792d4e22dc995947328822c5201dcb910076510458c403b97220494352874515ba242c8948179119a232ca54886b0fd200ec5c18703044a57b4142933b0c722c645a583250e2624043c580b5067e0c3c1ab84ff022500ee466886b024a44a401d862d32862d2a01dc707007600f402b83cd001601ca02bc8cf0eea0494ab585750bad00f61e086cc80772e4409286a515ba05e45b298d7119a1f6c435803b15d200f446c82b50f0664cc5c1821d0c5a590c59c403b80122e445b286a5074e015c030803b00f62c62030c009074e0f1c0308009074e015c2cd83c503860f1c0928b6502de174c02c813b16b215dc92c4057874e2d940928b91001e021c1e3816f16960184b55805680c304945a584b917222d94c6b88cd107a2dc42e58461051a01840c680c70339021e1d382a11722515cc3a818d16e2197c5a5407b83860e84ac894448077515c0c68b1916ca00ec2df800e807700eca2b40798ba60062036c6a905ae0494004806d17222c640b78b4b0e8a50f425c88cd1192233c41e886b284e1dd49d5807916e255cc23094bb001e62dc2538b590752) (q (ReplayFast.packedGroup 6 0xa0cad1801300220e1c0d7854d2ada26543969229015a4e9c471801e8003003c000801b000e568c009837d004d002e007800100160df403c400b802a004c008874d000e48a400580170c52069cbbf40178a2e4062005c0150026001c3a682832452007cad1800f0032173c005922502523b8200ac013000e1ba438e9731002e01f4002800f000200540318ee0802b004c374800524521d3400a922a802f001c9cd80130e3a48a400386e92ac61c8438d81ed07065a1c1c38019077619b414d85cf0026001c01680c33102480411c922d022e141463b92830d7a6682008c007076e046a006c0010011001e0038005001e003400b80010366004200bc0090e9a00441be922b002200549144011803248a45a3821b0b9d00360028007001e00340d98038800f0014007801124520b9c0079229168e5e3491280170042255c34386a50a1212dc003822680430254c5940178042005c0018009000a003c00083bb003a1ce41d984932459008600e800b801201c4007800b07660002005c02300e2003c01085a9002e16f43a584af0012515c00380012d0e0eec2e980e5004a12e4261800b0e3a02a49139211240244042bf826f0e5a54d420d846323ea0c0c7ce804927b5009600785a90006009416495a3004f0aec77040258b7a1a0400784952bc6488484b9227240214040359269047e21d2011c0710042005c01585a908ce002c011800928ae1ae42b440238ba600ac2d48467049a64b4011802b2d0e0a6cad580a5070e125419681408047003c1d78115243d008603880190b5600243a58019001e12bc00e8001004e0df4314401b874e000200bc003002700140078011801200361de8001801a0f1cb938001038601741f7801d00220f346ab83cf000e659c11982bf13220b6c6188c330146005c9774011801a000c1e681c31aae0f3c00080072fa201741e3801d07de659c11982bf132230c4619852b18510036006802b003a00040e180070e9a0de40089479288619dc91b85c109de18a48b6830a802300041bc81c30e9a0044b89801505bd004600083790022070c003874d013e578c009939b2efe01f40b488fd2a565f8431493c5229a40cc90182d72e5e48ec023803301e226b424f401383861d34af1800106f2000c0038131002a48e2008c3c5001b001c90f40018386001c3a68019000201bc2e792370006070c00c871d025a00844bb8065194d000600e800700020f3c1e2921e8003070c00c800700ce67249a5800d070a0e241e083c7065a484c9e2920304de004491984c50d7a12fc25c923b0e72106c91a91e702ea004cad180311e1e43bc29b9231055e00043fd4013806e000c8d48191038610a48a695e3021a40cc3c496788023070c0018d45153a568c0948428801b000c00381c300324d2c3a6867505420044006848129e61ca454e4011854e0a840e180071aaa0f1c046829e801b001c3a6920324661af491d872d0e421cec1e883770c52022401e85ce800f0094003838f0e9a00440158071078a000c007824f0076023c02f86952b5222fc46087db0eea1edc00e8013339200642ec9467001a00a40559797027206f415b81c108520a4401181c90266274c35e8495092e07dc42b988100ea18a400d8cc280530074003801100e2093c007803b0056023c34a805f2b5223043ba80250026176426284c30bae15d41c799c90f6e0f14014832d07820064007800330de465ca9a802f0256568c0dd81c701c500be7e38171150607e499e80bf00b23c3c80f4029800e0044038824f0006003c01d874d004a004c00e802b011e1a5402f95a911821dd400c85d9095e0e3c1c482a701ce00a2016c527028900a6007838f0852568c4e980568027001c0088071001e00ec127801d0056023c34a805f2b5223043ba83c5004a1d341bc80130bb212bca8b801505be438c4e98628802b60c42d4804e80270044001800700e2003c02f824f007600ac04786952b5223043db818d037604bcce380af015600cca9f8379003a1dd41e280250e9a004c325920d061a0f04016805522b2486c2ec88191fd2694a009c00f071e5c4c90694430cee004a008c38f000e0094008934b07060cb4014838f03860bdc0af9527002900461c79727004a001c0088071001e5e5ca958f9900fe08a40478233022d0046008802980e2003a008c025000e0e3c0e1802928f254a41e8801119e100a601f8025800e01c4007803b078e0e3c046824f2e4e0f341e7874d0006355c12a805f2b2623040db8775004a4d2c1c1838500a6022c00e808f065a19b433a82a70bb20c3c186972506121904c0b84c32b4e25e497080c4804b003c01d805f2b2623043db838f011a5c9c0c689a900ba06ec047823307de3e440e58a8a802b33c41e840139dd61ffa006cc9d1ac9001e00383cf078a515c00682bd001a01c42e8400d801a001c1e29457071e0f3c038800f28e25c4a006c007078a558c37486e3071e0f2c1e780710e9a00943a0922b00e20a8401897272ac6158c006804327761742006d45700e251e404295630dea004c00680150cd617dc1f04015862e558c37183cf337a171c914400da8ae0c5c03882a129921a7c35b800d0ba1004e014945700e251e40428319062e558caa386e3079e5c7c17594c909660cd49144007808a0f1c00e8035008a000c00380710ba61c740098537071e) (ReplayFast.packedGroup 1 0x6007400083b3000a00340074001801200143a680070016000433b977f0e9a001c00a800b000219dc2c1807d010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37137 : (runProg 6 (evenMask 217) (s37137,get4 s37137 0) p37137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h16 h30 h46 h47 h64 h78 h90 h91 h96 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s37137 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R (R Z6690 u46 46) u47 47),(R u1 Z7 1)⟩,⟨Z755,(R Z4394 u112 112),(R (R Z7424 u16 16) u30 30),Z755⟩,⟨Z1761,(R Z5035 u127 127),Z1761,Z1761⟩,⟨Z2605,(R (R Z5656 u103 103) u112 112),Z2605,Z2605⟩⟩,⟨⟨(R u68 Z170 68),Z3786,(R Z6917 u16 16),(R u68 Z170 68)⟩,⟨(R u68 Z1012 68),(R (R Z4668 u112 112) u126 126),Z7567,(R u68 Z1012 68)⟩,⟨Z1954,(R Z5181 u126 126),Z1954,Z1954⟩,⟨(R u117 Z2752 117),(R (R Z5788 u126 126) u127 127),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4034 u78 78) u120 120),Z7086,(R u68 Z372 68)⟩,⟨Z1179,(R (R (R Z4797 u78 78) u90 90) u126 126),(R (R Z7766 u30 30) u47 47),Z1179⟩,⟨Z2150,(R Z5328 u90 90),Z2150,Z2150⟩,⟨(R u57 Z2954 57),(R Z6042 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4214,(R (R Z7254 u30 30) u47 47),(R u68 Z586 68)⟩,⟨Z1495,(R (R Z4890 u78 78) u120 120),Z1495,Z1495⟩,⟨(R Z2263 u60 60),(R (R Z5479 u91 91) u126 126),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3357,Z6402,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R Z6754 u30 30),(R u65 Z26 65)⟩,⟨Z875,(R Z4506 u126 126),(R (R Z7445 u16 16) u30 30),Z875⟩,⟨(R Z1813 u103 103),(R Z5072 u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2658,(R (R Z5692 u112 112) u127 127),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3830,(R Z6941 u16 16),(R u65 Z213 65)⟩,⟨(R u117 Z1064 117),(R Z4705 u127 127),(R Z7601 u46 46),(R u117 Z1064 117)⟩,⟨Z1975,(R Z5214 u91 91),Z1975,Z1975⟩,⟨Z2806,(R Z5817 u112 112),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),Z4085,Z7139,(R u65 Z427 65)⟩,⟨(R Z1231 u120 120),(R Z4816 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2177,(R (R (R Z5372 u90 90) u103 103) u127 127),Z2177,Z2177⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6158 u47 47),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z637,(R Z4257 u90 90),(R Z7294 u16 16),Z637⟩,⟨Z1572,(R Z4926 u103 103),Z1572,Z1572⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5502 u91 91) u127 127),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3422,Z6470,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,(R Z6791 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨Z926,(R (R Z4550 u103 103) u127 127),(R Z7463 u16 16),Z926⟩,⟨(R u68 Z1848 68),(R (R Z5100 u91 91) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2692 u60 60),(R (R Z5730 u103 103) u126 126),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z276 u78 78),Z3878,(R (R Z6998 u30 30) u47 47),(R Z276 u78 78)⟩,⟨Z1114,(R (R Z4740 u78 78) u103 103),(R Z7656 u46 46),Z1114⟩,⟨Z2045,(R (R Z5267 u103 103) u127 127),Z2045,Z2045⟩,⟨(R Z2881 u64 64),(R (R Z5846 u112 112) u127 127),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4125 u90 90),Z7186,(R Z490 u90 90)⟩,⟨Z1344,(R (R Z4851 u78 78) u103 103),Z1344,Z1344⟩,⟨Z2204,(R (R Z5407 u90 90) u127 127),Z2204,Z2204⟩,⟨(R u124 Z3102 124),Z6246,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4298 u90 90) u120 120),(R Z7343 u30 30),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z4952 u91 91),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R Z5540 u103 103) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3488,(R Z6541 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3735,Z6851,(R u4 Z153 4)⟩,⟨(R u4 Z973 4),(R Z4616 u126 126),(R (R Z7486 u16 16) u47 47),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R Z5153 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),(R Z5754 u112 112),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z3988 u78 78) u90 90),(R Z7053 u16 16),(R Z329 u103 103)⟩,⟨Z1141,(R (R Z4769 u78 78) u91 91),Z7721,Z1141⟩,⟨(R u57 Z2097 57),(R Z5302 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2933 121),Z5966,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z541,Z4169,(R Z7217 u30 30),Z541⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z4871 u78 78),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2232,(R (R Z5450 u91 91) u120 120),Z2232,Z2232⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6322 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z738,(R (R Z4344 u91 91) u112 112),(R Z7399 u16 16),Z738⟩,⟨Z1706,(R Z5000 u126 126),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5566 u112 112),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3540,Z6606,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z6722,(R u1 Z12 1)⟩,⟨(R u96 Z792 96),(R Z4413 u126 126),(R Z7429 u16 16),(R u96 Z792 96)⟩,⟨Z1765,(R Z5043 u120 120),Z1765,Z1765⟩,⟨Z2609,(R (R Z5662 u103 103) u127 127),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z174 68),Z3794,(R Z6928 u46 46),(R u68 Z174 68)⟩,⟨Z1018,Z4673,Z7576,Z1018⟩,⟨Z1962,(R (R Z5188 u120 120) u126 126),Z1962,Z1962⟩,⟨(R u53 Z2756 53),(R Z5797 u112 112),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4042 u78 78) u126 126),Z7109,(R u68 Z379 68)⟩,⟨Z1186,(R (R (R Z4802 u78 78) u91 91) u103 103),Z7785,Z1186⟩,⟨(R Z2158 u46 46),(R Z5335 u90 90),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6061 u30 30),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4230,(R Z7261 u46 46),(R u68 Z592 68)⟩,⟨Z1499,(R (R Z4896 u78 78) u126 126),Z1499,Z1499⟩,⟨(R Z2267 u60 60),(R (R Z5487 u91 91) u127 127),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3375,Z6414,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z6779 u16 16),(R u65 Z30 65)⟩,⟨Z887,(R Z4516 u103 103),(R (R (R Z7449 u16 16) u30 30) u46 46),Z887⟩,⟨(R Z1817 u103 103),(R Z5080 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2663,(R (R Z5704 u120 120) u127 127),Z2663,Z2663⟩⟩,⟨⟨Z225,Z3837,(R Z6949 u30 30),Z225⟩,⟨Z1070,(R (R Z4714 u120 120) u126 126),(R Z7633 u30 30),Z1070⟩,⟨(R Z2001 u47 47),(R (R Z5220 u91 91) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2810 53),(R Z5824 u120 120),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,Z4100,Z7146,Z436⟩,⟨(R u57 Z1248 57),(R Z4820 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2181,(R (R Z5380 u90 90) u126 126),Z2181,Z2181⟩,⟨(R u124 Z3087 124),Z6182,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z641,(R (R Z4272 u90 90) u103 103),(R Z7298 u16 16),Z641⟩,⟨(R u96 Z1582 96),(R Z4936 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2325,(R Z5521 u103 103),Z2325,Z2325⟩,⟨Z3428,Z6486,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3713,(R Z6819 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,Z4566,(R Z7469 u16 16),Z940⟩,⟨(R u68 Z1857 68),(R Z5108 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2706 124),(R (R (R Z5734 u103 103) u112 112) u120 120),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z290,Z3882,(R Z7006 u47 47),Z290⟩,⟨Z1122,(R (R Z4750 u78 78) u127 127),(R Z7674 u46 46),Z1122⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5276 u127 127),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2916 57),(R Z5856 u127 127),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z499,Z4141,(R Z7191 u16 16),Z499⟩,⟨Z1349,(R (R (R Z4855 u78 78) u103 103) u120 120),Z1349,Z1349⟩,⟨(R Z2215 u47 47),(R (R (R Z5414 u90 90) u120 120) u127 127),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6260,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z719,(R (R Z4310 u90 90) u127 127),(R Z7357 u30 30),Z719⟩,⟨(R u96 Z1649 96),(R (R Z4959 u91 91) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2440,(R Z5547 u120 120),Z2440,Z2440⟩,⟨Z3495,(R Z6549 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3741,(R (R Z6878 u46 46) u47 47),(R u4 Z157 4)⟩,⟨(R u4 Z982 4),Z4629,(R Z7508 u46 46),(R u4 Z982 4)⟩,⟨(R u117 Z1907 117),Z5159,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),(R Z5766 u126 126),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,(R Z3996 u78 78),(R Z7070 u16 16),Z334⟩,⟨Z1155,(R (R Z4782 u78 78) u126 126),(R Z7734 u30 30),Z1155⟩,⟨(R u121 Z2115 121),(R (R Z5309 u120 120) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2938 121),Z5982,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,(R Z4175 u120 120),(R Z7224 u47 47),Z546⟩,⟨Z1461,(R (R Z4876 u78 78) u112 112),Z1461,Z1461⟩,⟨Z2236,(R (R Z5455 u91 91) u103 103),Z2236,Z2236⟩,⟨Z3321,(R (R Z6338 u16 16) u47 47),Z3321,Z3321⟩⟩,⟨⟨Z743,(R (R Z4353 u91 91) u120 120),(R Z7403 u16 16),Z743⟩,⟨Z1734,(R (R Z5011 u103 103) u127 127),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5571 u112 112) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,Z6646,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3625,Z6736,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4419 u127 127),(R (R Z7434 u16 16) u30 30),(R u65 Z843 65)⟩,⟨Z1787,(R Z5049 u126 126),Z1787,Z1787⟩,⟨Z2623,(R Z5678 u126 126),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z181 1),Z3801,(R Z6933 u16 16),(R u1 Z181 1)⟩,⟨(R u53 Z1038 53),(R Z4686 u126 126),Z7586,(R u53 Z1038 53)⟩,⟨Z1966,(R Z5194 u90 90),Z1966,Z1966⟩,⟨(R u53 Z2760 53),Z5802,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4048 u78 78) u127 127),(R Z7125 u47 47),(R u1 Z392 1)⟩,⟨(R Z1203 u32 32),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z7804 u46 46),(R Z1203 u32 32)⟩,⟨Z2163,(R Z5354 u90 90),Z2163,Z2163⟩,⟨(R u57 Z3011 57),(R Z6086 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z601,(R Z4245 u126 126),(R Z7274 u46 46),Z601⟩,⟨Z1564,(R (R (R Z4903 u78 78) u126 126) u127 127),Z1564,Z1564⟩,⟨(R u124 Z2276 124),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3385,Z6442,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,(R (R Z6783 u16 16) u30 30),(R u65 Z34 65)⟩,⟨Z903,(R Z4533 u103 103),(R Z7454 u16 16),Z903⟩,⟨(R u4 Z1827 4),(R (R Z5086 u90 90) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,(R (R Z5716 u103 103) u127 127),Z2670,Z2670⟩⟩,⟨⟨Z243,Z3861,(R Z6972 u30 30),Z243⟩,⟨Z1088,(R (R Z4719 u120 120) u127 127),(R Z7644 u30 30),Z1088⟩,⟨Z2032,(R Z5231 u120 120),Z2032,Z2032⟩,⟨(R u53 Z2820 53),(R Z5831 u127 127),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z453,(R Z4108 u120 120),(R (R Z7167 u46 46) u47 47),Z453⟩,⟨Z1291,(R (R Z4838 u78 78) u103 103),Z1291,Z1291⟩,⟨Z2186,(R (R Z5389 u90 90) u127 127),Z2186,Z2186⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z6194 u30 30),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4281 u90 90),(R Z7302 u16 16),(R Z647 u78 78)⟩,⟨(R u96 Z1635 96),(R (R Z4941 u90 90) u103 103),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2336,(R Z5530 u126 126),Z2336,Z2336⟩,⟨Z3452,(R Z6518 u46 46),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3721,(R Z6836 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨Z950,(R Z4581 u126 126),(R (R Z7475 u16 16) u46 46),Z950⟩,⟨(R u68 Z1863 68),(R Z5131 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),(R (R Z5741 u103 103) u126 126),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z303,Z3886,(R (R Z7031 u46 46) u47 47),Z303⟩,⟨Z1126,(R Z4758 u78 78),(R Z7692 u30 30),Z1126⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z5285 u112 112),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2921 57),(R (R Z5864 u120 120) u126 126),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z515,Z4150,(R Z7195 u16 16),Z515⟩,⟨Z1367,(R Z4860 u78 78),Z1367,Z1367⟩,⟨Z2221,(R (R Z5424 u91 91) u112 112),Z2221,Z2221⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6302 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R (R Z4326 u91 91) u103 103),Z7364,(R (R Z729 u16 16) u47 47)⟩,⟨(R u96 Z1653 96),(R (R Z4965 u91 91) u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z5554,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3501,(R (R Z6558 u30 30) u47 47),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3761,Z6905,(R u68 Z162 68)⟩,⟨(R u4 Z989 4),(R Z4643 u126 126),Z7520,(R u4 Z989 4)⟩,⟨Z1937,Z5166,Z1937,Z1937⟩,⟨(R u117 Z2743 117),(R (R Z5770 u112 112) u120 120),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4008 u78 78) u103 103),(R Z7075 u16 16),(R u4 Z346 4)⟩,⟨Z1165,(R (R (R Z4788 u78 78) u90 90) u103 103),(R Z7739 u30 30),Z1165⟩,⟨(R u121 Z2123 121),(R (R Z5317 u90 90) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),Z5994,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4186 u127 127),(R Z7238 u30 30),(R u4 Z560 4)⟩,⟨(R Z1472 u30 30),(R (R Z4881 u78 78) u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2240,(R (R (R Z5462 u91 91) u103 103) u126 126),Z2240,Z2240⟩,⟨Z3331,Z6354,Z3331,Z3331⟩⟩,⟨⟨Z747,(R (R Z4362 u91 91) u126 126),(R Z7411 u16 16),Z747⟩,⟨Z1743,(R Z5019 u126 126),Z1743,Z1743⟩,⟨Z2581,(R Z5576 u127 127),Z2581,Z2581⟩,⟨Z3574,(R Z6660 u46 46),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,Z6742,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4498 u120 120),(R (R Z7440 u16 16) u46 46),(R u65 Z854 65)⟩,⟨Z1793,(R (R Z5056 u126 126) u127 127),Z1793,Z1793⟩,⟨Z2645,(R Z5685 u126 126),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R Z6937 u16 16),(R u65 Z206 65)⟩,⟨(R u117 Z1056 117),(R Z4695 u120 120),(R (R Z7593 u30 30) u46 46),(R u117 Z1056 117)⟩,⟨Z1971,(R (R Z5207 u90 90) u127 127),Z1971,Z1971⟩,⟨(R u117 Z2785 117),(R Z5810 u127 127),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4062 u91 91),(R (R Z7133 u30 30) u46 46),(R u65 Z418 65)⟩,⟨(R u96 Z1213 96),(R (R (R Z4811 u78 78) u91 91) u126 126),(R (R Z7837 u46 46) u47 47),(R u96 Z1213 96)⟩,⟨Z2173,(R (R Z5364 u90 90) u103 103),Z2173,Z2173⟩,⟨(R u57 Z3015 57),(R Z6129 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z609,(R Z4252 u127 127),Z7281,Z609⟩,⟨Z1568,(R Z4920 u127 127),Z1568,Z1568⟩,⟨(R Z2290 u112 112),(R (R Z5497 u91 91) u126 126),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3415,(R Z6455 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3682,(R Z6787 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z915 u90 90),(R (R Z4540 u103 103) u120 120),(R (R Z7458 u16 16) u47 47),(R Z915 u90 90)⟩,⟨(R u4 Z1834 4),(R Z5094 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2679,(R (R Z5721 u103 103) u120 120),Z2679,Z2679⟩⟩,⟨⟨Z251,Z3874,(R Z6979 u47 47),Z251⟩,⟨(R Z1101 u30 30),(R (R Z4731 u126 126) u127 127),(R (R Z7648 u30 30) u46 46),(R Z1101 u30 30)⟩,⟨Z2038,(R Z5257 u127 127),Z2038,Z2038⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R Z5839 u112 112) u120 120),(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z464,(R Z4116 u126 126),Z7182,Z464⟩,⟨(R Z1310 u30 30),(R (R Z4847 u78 78) u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2191,(R (R (R Z5399 u90 90) u112 112) u120 120),Z2191,Z2191⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z6222 u47 47),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z657,(R Z4292 u90 90),(R Z7310 u30 30),Z657⟩,⟨(R u96 Z1640 96),(R Z4947 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2346,(R (R Z5535 u103 103) u112 112),Z2346,Z2346⟩,⟨Z3458,(R Z6534 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3729,(R (R Z6844 u30 30) u46 46),(R u4 Z145 4)⟩,⟨(R Z967 u91 91),(R Z4606 u120 120),(R (R Z7480 u16 16) u47 47),(R Z967 u91 91)⟩,⟨(R u53 Z1877 53),(R Z5140 u103 103),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2728 53),(R (R Z5746 u103 103) u127 127),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z310,(R Z3982 u78 78),Z7044,Z310⟩,⟨Z1132,(R Z4763 u78 78),Z7699,Z1132⟩,⟨(R u57 Z2089 57),(R Z5293 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),(R Z5914 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z523,(R Z4162 u112 112),(R (R Z7199 u16 16) u47 47),Z523⟩,⟨(R Z1415 u32 32),(R (R Z4866 u78 78) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2225,(R (R Z5429 u91 91) u126 126),Z2225,Z2225⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z6312 u16 16) u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z733,(R Z4338 u91 91),Z7368,Z733⟩,⟨(R u65 Z1692 65),(R Z4977 u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),Z5561,(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3530,Z6574,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3776,Z6912,(R u68 Z166 68)⟩,⟨(R u68 Z1004 68),(R Z4656 u112 112),(R (R Z7528 u30 30) u47 47),(R u68 Z1004 68)⟩,⟨(R Z1948 u46 46),(R (R Z5174 u112 112) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2748 117),(R Z5781 u126 126),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4024 u78 78) u112 112),(R (R Z7079 u16 16) u47 47),(R u68 Z365 68)⟩,⟨Z1174,(R (R (R Z4792 u78 78) u90 90) u112 112),(R Z7757 u30 30),Z1174⟩,⟨Z2136,(R (R Z5322 u90 90) u91 91),Z2136,Z2136⟩,⟨Z2946,Z6010,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z577 68),(R Z4195 u91 91),(R Z7248 u30 30),(R u68 Z577 68)⟩,⟨Z1479,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1479,Z1479⟩,⟨Z2247,(R (R Z5469 u91 91) u120 120),Z2247,Z2247⟩,⟨Z3351,Z6374,Z3351,Z3351⟩⟩,⟨⟨Z751,Z4374,(R Z7416 u16 16),Z751⟩,⟨Z1750,(R Z5028 u127 127),Z1750,Z1750⟩,⟨Z2599,(R (R Z5582 u120 120) u126 126),Z2599,Z2599⟩,⟨Z3583,Z6666,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R Z6716 u16 16),(R u1 Z8 1)⟩,⟨Z756,Z4398,(R Z7425 u16 16),Z756⟩,⟨Z1762,(R (R Z5038 u112 112) u120 120),Z1762,Z1762⟩,⟨Z2606,(R Z5657 u103 103),Z2606,Z2606⟩⟩,⟨⟨(R u68 Z171 68),Z3787,Z6920,(R u68 Z171 68)⟩,⟨(R u68 Z1013 68),(R (R Z4670 u112 112) u127 127),(R Z7568 u30 30),(R u68 Z1013 68)⟩,⟨Z1955,(R Z5182 u127 127),Z1955,Z1955⟩,⟨Z2753,(R Z5789 u112 112),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4035 u78 78) u120 120),Z7087,(R u68 Z373 68)⟩,⟨Z1180,(R (R (R Z4798 u78 78) u90 90) u127 127),(R Z7778 u46 46),Z1180⟩,⟨Z2151,(R (R Z5329 u90 90) u103 103),Z2151,Z2151⟩,⟨(R u57 Z2955 57),Z6050,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4218,(R Z7255 u30 30),(R u68 Z587 68)⟩,⟨Z1496,(R (R Z4892 u78 78) u126 126),Z1496,Z1496⟩,⟨Z2264,(R (R Z5481 u91 91) u112 112),Z2264,Z2264⟩,⟨Z3359,Z6406,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z6755,(R u65 Z27 65)⟩,⟨Z879,(R Z4507 u126 126),(R (R Z7446 u16 16) u30 30),Z879⟩,⟨(R Z1814 u103 103),(R (R Z5073 u90 90) u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2659,(R Z5696 u126 126),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z214 65),Z3831,(R (R Z6942 u16 16) u46 46),(R u65 Z214 65)⟩,⟨(R u117 Z1065 117),(R Z4706 u127 127),(R Z7602 u47 47),(R u117 Z1065 117)⟩,⟨Z1976,(R (R Z5215 u91 91) u112 112),Z1976,Z1976⟩,⟨(R u53 Z2807 53),(R (R Z5819 u112 112) u120 120),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4087,Z7140,(R u65 Z428 65)⟩,⟨Z1235,(R Z4817 u78 78),Z1235,Z1235⟩,⟨Z2178,(R (R Z5375 u90 90) u112 112),Z2178,Z2178⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6162,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z638,(R Z4258 u90 90),(R Z7295 u16 16),Z638⟩,⟨Z1573,(R Z4930 u112 112),Z1573,Z1573⟩,⟨(R Z2320 u46 46),(R (R (R Z5504 u91 91) u120 120) u126 126),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3424,Z6474,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R Z6796 u30 30),Z88⟩,⟨Z928,(R (R Z4551 u103 103) u127 127),(R (R Z7464 u16 16) u46 46),Z928⟩,⟨(R u68 Z1851 68),(R (R Z5101 u91 91) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2694 124),(R (R Z5731 u103 103) u127 127),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z279 u78 78),Z3879,Z7003,(R Z279 u78 78)⟩,⟨Z1116,(R (R Z4744 u78 78) u112 112),(R Z7657 u47 47),Z1116⟩,⟨Z2047,Z5271,Z2047,Z2047⟩,⟨(R Z2883 u64 64),(R (R (R Z5848 u112 112) u120 120) u126 126),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4129 u91 91),(R Z7188 u16 16),(R (R Z491 u78 78) u90 90)⟩,⟨Z1346,(R (R (R Z4852 u78 78) u103 103) u112 112),Z1346,Z1346⟩,⟨Z2209,(R (R Z5408 u90 90) u120 120),Z2209,Z2209⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6253 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z705,(R (R Z4300 u90 90) u120 120),(R Z7350 u47 47),Z705⟩,⟨(R u96 Z1646 96),(R (R Z4955 u91 91) u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R Z5541 u103 103) u127 127),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3489,(R Z6542 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3737,(R Z6852 u46 46),(R u4 Z154 4)⟩,⟨(R u4 Z976 4),(R Z4617 u127 127),(R Z7491 u30 30),(R u4 Z976 4)⟩,⟨Z1893,(R Z5155 u126 126),Z1893,Z1893⟩,⟨(R u53 Z2736 53),(R Z5759 u126 126),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z3990 u78 78) u91 91),Z7060,(R Z330 u103 103)⟩,⟨Z1146,(R (R Z4773 u78 78) u103 103),(R Z7723 u46 46),Z1146⟩,⟨(R u57 Z2099 57),(R Z5303 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2934 121),(R Z5970 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4171,Z7220,(R Z543 u91 91)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R Z4872 u78 78) u120 120),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2233,(R (R Z5452 u91 91) u126 126),Z2233,Z2233⟩,⟨(R Z3237 u47 47),(R Z6326 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z740,(R Z4346 u91 91),(R Z7400 u16 16),Z740⟩,⟨Z1712,(R (R Z5005 u103 103) u112 112),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5567 u112 112),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3546,Z6622,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,(R Z6733 u16 16),(R u1 Z13 1)⟩,⟨(R (R Z806 u78 78) u112 112),(R Z4414 u126 126),(R (R Z7430 u16 16) u46 46),(R (R Z806 u78 78) u112 112)⟩,⟨Z1770,(R Z5045 u126 126),Z1770,Z1770⟩,⟨Z2610,(R Z5668 u120 120),Z2610,Z2610⟩⟩,⟨⟨Z175,Z3795,(R Z6929 u47 47),Z175⟩,⟨Z1023,(R Z4678 u120 120),(R Z7578 u30 30),Z1023⟩,⟨Z1963,(R (R Z5189 u120 120) u127 127),Z1963,Z1963⟩,⟨(R u53 Z2757 53),(R (R Z5798 u112 112) u120 120),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z384,(R (R Z4043 u78 78) u126 126),(R Z7118 u30 30),Z384⟩,⟨Z1192,(R (R Z4803 u78 78) u91 91),(R (R Z7791 u46 46) u47 47),Z1192⟩,⟨(R Z2159 u46 46),(R (R Z5336 u90 90) u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2980 121),Z6066,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z595,Z4233,(R Z7262 u47 47),Z595⟩,⟨(R u96 Z1528 96),(R (R Z4897 u78 78) u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2268 u60 60),(R (R Z5488 u91 91) u112 112),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3376,Z6418,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R Z6780 u16 16),(R u65 Z31 65)⟩,⟨Z888,(R Z4520 u103 103),(R (R (R Z7450 u16 16) u30 30) u47 47),Z888⟩,⟨Z1818,(R (R Z5081 u90 90) u112 112),Z1818,Z1818⟩,⟨Z2665,(R (R Z5707 u126 126) u127 127),Z2665,Z2665⟩⟩,⟨⟨Z228,Z3840,(R Z6961 u30 30),Z228⟩,⟨Z1076,(R (R Z4716 u120 120) u126 126),(R Z7639 u46 46),Z1076⟩,⟨(R Z2002 u47 47),(R (R Z5221 u91 91) u127 127),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2817 53),(R Z5826 u126 126),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,Z4101,(R Z7148 u46 46),Z440⟩,⟨(R u121 Z1279 121),(R (R Z4822 u78 78) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2183,(R (R Z5383 u90 90) u112 112),Z2183,Z2183⟩,⟨(R u124 Z3088 124),Z6186,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z644,(R Z4273 u90 90),(R Z7299 u16 16),Z644⟩,⟨(R u96 Z1587 96),(R (R Z4937 u90 90) u91 91),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2328,(R Z5525 u112 112),Z2328,Z2328⟩,⟨Z3430,(R Z6493 u30 30),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3716,Z6820,(R u4 (R u1 Z92 1) 4)⟩,⟨Z941,Z4569,(R (R Z7470 u16 16) u46 46),Z941⟩,⟨(R u68 Z1859 68),Z5109,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2707 124),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z291,Z3883,Z7007,Z291⟩,⟨Z1123,(R (R Z4753 u78 78) u91 91),(R Z7675 u47 47),Z1123⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5278 u112 112),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2917 57),(R (R Z5858 u120 120) u126 126),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z505,Z4142,(R (R Z7192 u16 16) u30 30),Z505⟩,⟨Z1351,(R (R (R Z4857 u78 78) u103 103) u126 126),Z1351,Z1351⟩,⟨Z2216,(R (R (R Z5417 u90 90) u126 126) u127 127),Z2216,Z2216⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6278 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z722,(R Z4313 u91 91),(R (R Z7358 u30 30) u46 46),Z722⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z4961 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),(R Z5549 u126 126),(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3496,(R (R Z6553 u30 30) u46 46),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R Z6886 u16 16),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),(R Z4634 u120 120),Z7510,(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),(R Z5163 u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),(R Z5767 u127 127),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4001 u78 78),(R Z7071 u16 16),(R u4 Z335 4)⟩,⟨Z1158,(R (R Z4783 u78 78) u127 127),(R Z7735 u30 30),Z1158⟩,⟨(R u121 Z2117 121),(R (R Z5312 u126 126) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2939 121),Z5986,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4181 u126 126),(R Z7228 u30 30),(R u4 Z548 4)⟩,⟨(R Z1469 u30 30),(R Z4877 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2237,(R (R (R Z5457 u91 91) u103 103) u112 112),Z2237,Z2237⟩,⟨Z3323,(R (R Z6340 u16 16) u47 47),Z3323,Z3323⟩⟩,⟨⟨Z744,(R (R Z4354 u91 91) u120 120),(R (R Z7407 u16 16) u46 46),Z744⟩,⟨Z1735,Z5013,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5572,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,Z6654,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z6738 u30 30),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4472 u103 103),(R Z7435 u16 16),(R u65 Z845 65)⟩,⟨Z1788,(R Z5050 u127 127),Z1788,Z1788⟩,⟨Z2634,(R Z5679 u127 127),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z182 1),Z3803,(R Z6934 u16 16),(R u1 Z182 1)⟩,⟨(R u53 Z1041 53),(R Z4690 u127 127),(R Z7588 u30 30),(R u53 Z1041 53)⟩,⟨Z1967,(R Z5202 u90 90),Z1967,Z1967⟩,⟨(R u53 Z2761 53),(R Z5805 u126 126),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4057 u90 90),(R Z7128 u30 30),(R u1 Z396 1)⟩,⟨(R Z1207 u32 32),(R (R Z4807 u78 78) u91 91),(R (R Z7812 u46 46) u47 47),(R Z1207 u32 32)⟩,⟨Z2164,(R (R Z5359 u90 90) u120 120),Z2164,Z2164⟩,⟨(R u57 Z3012 57),(R Z6110 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z602,(R Z4246 u126 126),(R Z7275 u47 47),Z602⟩,⟨Z1565,(R Z4905 u90 90),Z1565,Z1565⟩,⟨(R u124 Z2278 124),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3386,Z6450,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3675,(R Z6784 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z911 u90 90),(R Z4534 u103 103),(R Z7455 u16 16),(R Z911 u90 90)⟩,⟨(R u4 Z1828 4),(R (R Z5087 u90 90) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2672,(R (R Z5718 u103 103) u112 112),Z2672,Z2672⟩⟩,⟨⟨Z248,Z3866,Z6973,Z248⟩,⟨Z1095,(R (R Z4720 u120 120) u127 127),(R Z7645 u30 30),Z1095⟩,⟨Z2033,(R Z5233 u126 126),Z2033,Z2033⟩,⟨(R u53 Z2821 53),(R (R Z5833 u120 120) u126 126),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z459,(R Z4113 u126 126),(R Z7173 u16 16),Z459⟩,⟨Z1302,(R Z4840 u78 78),Z1302,Z1302⟩,⟨Z2187,(R (R Z5390 u90 90) u112 112),Z2187,Z2187⟩,⟨(R u124 Z3092 124),Z6206,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4282 u90 90),(R (R Z7303 u16 16) u46 46),(R Z648 u78 78)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z4942 u90 90),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2342,(R Z5531 u127 127),Z2342,Z2342⟩,⟨Z3454,(R Z6522 u47 47),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,(R Z6839 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z956,(R Z4582 u126 126),(R (R Z7476 u16 16) u47 47),Z956⟩,⟨(R u68 Z1864 68),(R Z5134 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),(R (R Z5742 u103 103) u127 127),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z304,(R Z3959 u120 120),(R Z7038 u16 16),Z304⟩,⟨Z1127,(R Z4759 u78 78),(R (R Z7693 u30 30) u46 46),Z1127⟩,⟨(R (R Z2082 u112 112) u120 120),Z5286,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2922 57),(R (R Z5865 u120 120) u127 127),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z517,Z4154,(R Z7196 u16 16),Z517⟩,⟨Z1394,(R (R Z4861 u78 78) u112 112),Z1394,Z1394⟩,⟨Z2222,(R Z5425 u91 91),Z2222,Z2222⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6306 u16 16),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R (R Z4328 u91 91) u103 103),Z7365,(R (R Z730 u16 16) u47 47)⟩,⟨(R u1 Z1663 1),(R Z4972 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),(R Z5557 u126 126),(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3503,(R (R Z6560 u30 30) u47 47),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3762,(R Z6907 u30 30),(R u68 Z163 68)⟩,⟨(R u4 Z990 4),(R Z4644 u126 126),(R Z7522 u30 30),(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),(R Z5168 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2744 117),(R (R Z5772 u112 112) u126 126),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4009 u78 78),(R Z7076 u16 16),(R u4 Z347 4)⟩,⟨Z1166,(R (R Z4789 u78 78) u90 90),(R Z7746 u30 30),Z1166⟩,⟨(R u121 Z2125 121),(R (R Z5319 u90 90) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z5998,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4187 u127 127),Z7242,(R u4 Z561 4)⟩,⟨Z1473,(R (R Z4882 u78 78) u127 127),Z1473,Z1473⟩,⟨Z2241,(R (R (R Z5463 u91 91) u103 103) u127 127),Z2241,Z2241⟩,⟨Z3333,Z6358,Z3333,Z3333⟩⟩,⟨⟨Z748,(R (R Z4366 u91 91) u127 127),(R Z7412 u16 16),Z748⟩,⟨Z1744,Z5021,Z1744,Z1744⟩,⟨Z2582,(R Z5577 u120 120),Z2582,Z2582⟩,⟨Z3575,(R Z6661 u47 47),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z6744 u46 46),(R u65 Z23 65)⟩,⟨Z859,(R Z4499 u120 120),(R (R Z7441 u16 16) u47 47),Z859⟩,⟨Z1794,(R Z5058 u91 91),Z1794,Z1794⟩,⟨Z2647,(R Z5686 u127 127),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R Z6938 u16 16),(R u65 Z207 65)⟩,⟨(R u117 Z1058 117),(R Z4696 u120 120),(R (R Z7594 u30 30) u47 47),(R u117 Z1058 117)⟩,⟨Z1972,(R Z5208 u91 91),Z1972,Z1972⟩,⟨(R u117 Z2786 117),(R (R Z5812 u120 120) u126 126),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4076,(R (R Z7134 u30 30) u47 47),(R u65 Z421 65)⟩,⟨(R u96 Z1216 96),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z7838 u46 46),(R u96 Z1216 96)⟩,⟨Z2174,(R (R (R Z5366 u90 90) u103 103) u112 112),Z2174,Z2174⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6130 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z615,(R (R Z4253 u90 90) u91 91),(R (R Z7287 u46 46) u47 47),Z615⟩,⟨Z1569,(R Z4921 u90 90),Z1569,Z1569⟩,⟨Z2295,(R (R Z5498 u91 91) u127 127),Z2295,Z2295⟩,⟨Z3417,(R Z6456 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3683,(R Z6788 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z916 u90 90),(R (R Z4546 u103 103) u126 126),(R Z7459 u16 16),(R Z916 u90 90)⟩,⟨(R u4 Z1836 4),(R (R Z5095 u91 91) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,(R (R Z5723 u103 103) u126 126),Z2689,Z2689⟩⟩,⟨⟨Z264,Z3875,(R Z6982 u30 30),Z264⟩,⟨Z1105,(R (R Z4732 u126 126) u127 127),(R (R Z7649 u30 30) u47 47),Z1105⟩,⟨Z2039,(R (R Z5261 u103 103) u112 112),Z2039,Z2039⟩,⟨Z2871,(R (R Z5841 u112 112) u126 126),Z2871,Z2871⟩⟩,⟨⟨Z466,(R Z4118 u127 127),Z7183,Z466⟩,⟨(R Z1311 u30 30),(R (R Z4848 u78 78) u127 127),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2193,(R (R (R Z5401 u90 90) u112 112) u126 126),Z2193,Z2193⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z6224 u47 47),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4293 u90 90),(R Z7329 u47 47),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z4948 u90 90) u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2347,(R Z5536 u103 103),Z2347,Z2347⟩,⟨Z3460,(R Z6536 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3730,(R (R Z6845 u30 30) u47 47),(R u4 Z146 4)⟩,⟨(R Z968 u91 91),(R Z4613 u126 126),(R Z7481 u16 16),(R Z968 u91 91)⟩,⟨(R u53 Z1879 53),(R (R Z5141 u103 103) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),(R (R (R Z5748 u103 103) u120 120) u126 126),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z315,(R Z3984 u78 78),Z7048,Z315⟩,⟨Z1134,(R (R Z4764 u78 78) u120 120),(R Z7701 u46 46),Z1134⟩,⟨(R u57 Z2091 57),(R (R Z5294 u112 112) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2929 57),Z5954,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z526,Z4166,(R Z7200 u16 16),Z526⟩,⟨(R Z1418 u60 60),(R (R Z4867 u78 78) u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2226,(R (R Z5430 u91 91) u127 127),Z2226,Z2226⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6314 u16 16),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z735,(R (R Z4341 u91 91) u112 112),(R Z7385 u47 47),Z735⟩,⟨(R u65 Z1694 65),(R Z4978 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5562 u120 120),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3531,(R Z6586 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3778,(R Z6913 u46 46),(R u68 Z167 68)⟩,⟨(R u68 Z1006 68),(R (R Z4660 u112 112) u120 120),(R Z7529 u30 30),(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),(R (R Z5176 u112 112) u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2749 117),(R Z5782 u127 127),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4025 u78 78),(R Z7080 u16 16),(R u68 Z366 68)⟩,⟨Z1176,(R (R Z4793 u78 78) u90 90),(R (R Z7760 u30 30) u47 47),Z1176⟩,⟨Z2138,(R (R (R Z5323 u90 90) u91 91) u120 120),Z2138,Z2138⟩,⟨(R u57 Z2951 57),(R Z6014 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4198,(R Z7251 u30 30),(R u68 Z580 68)⟩,⟨Z1481,(R (R (R Z4887 u78 78) u112 112) u126 126),Z1481,Z1481⟩,⟨Z2249,(R (R Z5474 u91 91) u112 112),Z2249,Z2249⟩,⟨Z3352,(R Z6386 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z752,(R Z4380 u103 103),(R (R Z7419 u16 16) u46 46),Z752⟩,⟨Z1752,Z5030,Z1752,Z1752⟩,⟨Z2600,(R (R Z5583 u120 120) u127 127),Z2600,Z2600⟩,⟨Z3585,(R Z6674 u46 46),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3594,Z6718,(R u1 Z10 1)⟩,⟨Z757,(R Z4405 u120 120),(R Z7426 u16 16),Z757⟩,⟨Z1763,(R (R Z5040 u112 112) u126 126),Z1763,Z1763⟩,⟨Z2607,(R Z5658 u103 103),Z2607,Z2607⟩⟩,⟨⟨(R u68 Z172 68),Z3789,Z6926,(R u68 Z172 68)⟩,⟨(R u68 Z1015 68),(R (R Z4671 u112 112) u127 127),(R Z7574 u46 46),(R u68 Z1015 68)⟩,⟨Z1959,(R Z5185 u126 126),Z1959,Z1959⟩,⟨(R u53 Z2754 53),(R Z5794 u126 126),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4036 u78 78) u120 120),(R Z7091 u46 46),(R u68 Z377 68)⟩,⟨Z1181,(R (R Z4799 u78 78) u91 91),(R Z7783 u46 46),Z1181⟩,⟨Z2152,(R Z5332 u90 90),Z2152,Z2152⟩,⟨(R u57 Z2956 57),Z6054,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4225 u112 112),Z7259,(R u68 Z589 68)⟩,⟨Z1497,(R (R Z4893 u78 78) u127 127),Z1497,Z1497⟩,⟨(R Z2265 u60 60),(R Z5482 u91 91),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3372,(R Z6409 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z6761 u47 47),(R u65 Z28 65)⟩,⟨Z882,(R Z4510 u127 127),(R (R Z7447 u16 16) u30 30),Z882⟩,⟨Z1815,(R Z5076 u90 90),Z1815,Z1815⟩,⟨Z2660,(R Z5700 u126 126),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z218 65),Z3833,(R (R Z6943 u16 16) u47 47),(R u65 Z218 65)⟩,⟨(R u117 Z1067 117),(R Z4708 u127 127),(R Z7620 u47 47),(R u117 Z1067 117)⟩,⟨Z1984,(R Z5216 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2808 53),(R (R Z5821 u112 112) u126 126),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4088,(R Z7141 u46 46),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z4818 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2179,(R Z5376 u90 90),Z2179,Z2179⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z6174 u16 16),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z639,(R Z4265 u90 90),(R Z7296 u16 16),Z639⟩,⟨(R Z1577 u32 32),(R Z4933 u120 120),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2322,(R (R (R Z5505 u91 91) u120 120) u127 127),Z2322,Z2322⟩,⟨Z3425,(R Z6478 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3708,Z6798,(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,(R (R Z4552 u103 103) u127 127),(R Z7466 u16 16),Z935⟩,⟨(R u68 Z1853 68),(R Z5104 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2700 124),(R (R Z5732 u103 103) u112 112),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z280 u78 78),Z3880,Z7004,(R Z280 u78 78)⟩,⟨Z1118,(R (R Z4747 u78 78) u120 120),Z7662,Z1118⟩,⟨Z2050,(R Z5273 u120 120),Z2050,Z2050⟩,⟨(R u57 Z2914 57),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4130 u91 91),(R Z7189 u16 16),(R (R Z492 u78 78) u90 90)⟩,⟨Z1347,(R (R Z4853 u78 78) u103 103),Z1347,Z1347⟩,⟨(R Z2210 u47 47),(R (R Z5411 u90 90) u127 127),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6254 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z716,(R (R Z4305 u90 90) u126 126),(R Z7353 u30 30),Z716⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z4957 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R Z2399 u78 78) u126 126),(R Z5544 u112 112),(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3491,(R Z6545 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3738,(R Z6859 u46 46),(R u4 Z155 4)⟩,⟨(R u4 Z978 4),(R Z4618 u127 127),Z7501,(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),(R Z5156 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),(R Z5760 u127 127),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z3992 u78 78) u91 91),(R Z7068 u16 16),(R Z332 u103 103)⟩,⟨Z1151,(R Z4774 u78 78),(R (R Z7727 u46 46) u47 47),Z1151⟩,⟨(R u57 Z2100 57),(R Z5306 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),Z5974,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4173 u120 120),Z7221,(R Z544 u91 91)⟩,⟨Z1447,(R (R Z4874 u78 78) u126 126),Z1447,Z1447⟩,⟨Z2234,(R (R Z5453 u91 91) u127 127),Z2234,Z2234⟩,⟨Z3317,(R Z6330 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z741,(R Z4349 u91 91),(R (R Z7401 u16 16) u30 30),Z741⟩,⟨Z1718,(R (R Z5008 u103 103) u120 120),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5568 u112 112) u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3547,(R Z6638 u46 46),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z6734,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4417 u127 127),(R (R Z7431 u16 16) u47 47),(R u1 Z814 1)⟩,⟨Z1777,(R Z5046 u127 127),Z1777,Z1777⟩,⟨Z2611,(R Z5670 u126 126),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z176 1),Z3799,Z6930,(R u1 Z176 1)⟩,⟨(R u53 Z1027 53),(R Z4679 u120 120),Z7582,(R u53 Z1027 53)⟩,⟨Z1964,(R (R Z5192 u126 126) u127 127),Z1964,Z1964⟩,⟨(R u53 Z2758 53),(R (R Z5800 u112 112) u126 126),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z387,(R (R Z4044 u78 78) u126 126),Z7119,Z387⟩,⟨Z1195,(R (R Z4804 u78 78) u91 91),Z7797,Z1195⟩,⟨(R Z2161 u46 46),(R (R Z5338 u90 90) u126 126),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2999,Z6074,Z2999,Z2999⟩⟩,⟨⟨Z599,(R Z4238 u120 120),Z7263,Z599⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z4899 u78 78) u120 120) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨Z2270,(R (R Z5489 u91 91) u112 112),Z2270,Z2270⟩,⟨Z3382,(R Z6434 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R Z6781 u16 16),(R u65 Z32 65)⟩,⟨Z891,(R (R Z4528 u103 103) u112 112),(R (R Z7451 u16 16) u30 30),Z891⟩,⟨(R u4 Z1822 4),(R Z5082 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,(R (R Z5713 u103 103) u120 120),Z2666,Z2666⟩⟩,⟨⟨Z237,Z3841,(R Z6967 u46 46),Z237⟩,⟨Z1079,(R (R Z4717 u120 120) u127 127),Z7641,Z1079⟩,⟨(R Z2003 u47 47),(R Z5228 u112 112),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2818 53),(R Z5827 u127 127),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z446,Z4104,(R Z7159 u46 46),Z446⟩,⟨(R u121 Z1280 121),(R (R Z4824 u78 78) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2184,(R (R Z5386 u90 90) u120 120),Z2184,Z2184⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6190,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z645,(R Z4274 u90 90),(R Z7300 u16 16),Z645⟩,⟨Z1593,(R Z4938 u90 90),Z1593,Z1593⟩,⟨Z2330,Z5527,Z2330,Z2330⟩,⟨Z3441,(R Z6494 u30 30),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3718,(R Z6829 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨Z944,(R Z4574 u120 120),(R Z7472 u16 16),Z944⟩,⟨(R u68 Z1860 68),(R Z5113 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2715 u120 120),(R (R (R Z5737 u103 103) u112 112) u127 127),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z301,Z3884,(R Z7018 u46 46),Z301⟩,⟨Z1124,(R Z4754 u78 78),(R Z7688 u30 30),Z1124⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5283 u126 126),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2918 57),(R (R Z5859 u120 120) u127 127),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z512,Z4143,(R Z7193 u16 16),Z512⟩,⟨Z1358,(R (R (R Z4858 u78 78) u103 103) u127 127),Z1358,Z1358⟩,⟨Z2217,(R Z5419 u91 91),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6294 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z727 u16 16) u47 47),(R Z4314 u91 91),(R (R Z7359 u30 30) u47 47),(R (R Z727 u16 16) u47 47)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z4962 u91 91) u120 120),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z5550 u127 127),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3498,(R (R Z6554 u30 30) u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,(R Z6902 u16 16),(R u68 Z160 68)⟩,⟨(R u4 Z986 4),(R Z4641 u126 126),(R Z7512 u30 30),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),(R Z5164 u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),(R Z5768 u112 112),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4004 u78 78),(R (R Z7072 u16 16) u30 30),(R u4 Z340 4)⟩,⟨Z1161,(R (R (R Z4784 u78 78) u90 90) u91 91),(R (R Z7737 u30 30) u46 46),Z1161⟩,⟨(R u121 Z2119 121),(R (R Z5313 u90 90) u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2940 121),(R Z5989 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4182 u126 126),Z7229,(R u4 Z554 4)⟩,⟨(R Z1470 u30 30),(R Z4878 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2238,(R (R Z5458 u91 91) u103 103),Z2238,Z2238⟩,⟨Z3325,(R Z6342 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z745,(R (R Z4355 u91 91) u120 120),(R (R Z7408 u16 16) u47 47),Z745⟩,⟨Z1736,(R Z5014 u112 112),Z1736,Z1736⟩,⟨Z2560,(R Z5573 u120 120),Z2560,Z2560⟩,⟨Z3569,(R Z6657 u46 46),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z6739,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4474,(R Z7438 u16 16),(R u65 Z849 65)⟩,⟨Z1789,(R (R Z5052 u120 120) u126 126),Z1789,Z1789⟩,⟨Z2635,(R Z5680 u112 112),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z186 1),Z3806,(R Z6935 u16 16),(R u1 Z186 1)⟩,⟨(R u53 Z1043 53),(R Z4692 u127 127),(R Z7591 u30 30),(R u53 Z1043 53)⟩,⟨Z1968,(R (R Z5204 u90 90) u120 120),Z1968,Z1968⟩,⟨(R u53 Z2762 53),(R Z5806 u127 127),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4060 u90 90),(R Z7131 u30 30),(R u1 Z398 1)⟩,⟨(R Z1208 u32 32),(R (R Z4808 u78 78) u91 91),(R Z7820 u47 47),(R Z1208 u32 32)⟩,⟨Z2166,(R (R Z5362 u90 90) u127 127),Z2166,Z2166⟩,⟨(R u57 Z3013 57),Z6118,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z603,(R Z4250 u127 127),(R Z7279 u46 46),Z603⟩,⟨Z1566,Z4915,Z1566,Z1566⟩,⟨(R u124 Z2282 124),(R Z5494 u91 91),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3412,(R Z6453 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3677,(R Z6785 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨Z913,(R (R Z4538 u103 103) u120 120),(R Z7456 u16 16),Z913⟩,⟨(R u4 Z1831 4),(R Z5088 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2673,(R Z5719 u103 103),Z2673,Z2673⟩⟩,⟨⟨Z249,Z3868,Z6976,Z249⟩,⟨(R Z1098 u30 30),(R (R Z4729 u126 126) u127 127),(R Z7646 u30 30),(R Z1098 u30 30)⟩,⟨Z2035,(R Z5234 u127 127),Z2035,Z2035⟩,⟨(R u53 Z2822 53),(R (R Z5834 u120 120) u127 127),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z461,(R Z4114 u126 126),Z7176,Z461⟩,⟨Z1304,(R (R Z4842 u78 78) u112 112),Z1304,Z1304⟩,⟨Z2188,(R (R Z5393 u90 90) u120 120),Z2188,Z2188⟩,⟨(R u124 Z3093 124),Z6210,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4285 u90 90) u112 112),(R (R Z7304 u16 16) u47 47),(R Z649 u78 78)⟩,⟨(R u96 Z1638 96),(R (R Z4945 u90 90) u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2344,(R Z5532 u103 103),Z2344,Z2344⟩,⟨Z3455,Z6526,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3726,(R Z6842 u30 30),(R u4 Z143 4)⟩,⟨(R Z964 u91 91),(R Z4583 u126 126),(R Z7477 u16 16),(R Z964 u91 91)⟩,⟨Z1871,(R Z5136 u126 126),Z1871,Z1871⟩,⟨(R u53 Z2725 53),(R (R Z5743 u103 103) u120 120),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z306,(R Z3976 u78 78),Z7039,Z306⟩,⟨Z1128,(R Z4760 u78 78),(R (R Z7694 u30 30) u47 47),Z1128⟩,⟨Z2083,(R Z5290 u126 126),Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R (R Z5868 u126 126) u127 127),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z518,Z4158,(R Z7197 u16 16),Z518⟩,⟨Z1396,(R Z4863 u78 78),Z1396,Z1396⟩,⟨Z2223,(R Z5426 u91 91),Z2223,Z2223⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z6309 u16 16) u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z731 u47 47),(R Z4330 u91 91),(R Z7366 u46 46),(R Z731 u47 47)⟩,⟨Z1680,Z4974,Z1680,Z1680⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5558 u127 127),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3505,(R Z6561 u30 30),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,Z6910,(R u68 Z164 68)⟩,⟨(R u68 Z999 68),(R Z4646 u127 127),(R Z7525 u30 30),(R u68 Z999 68)⟩,⟨(R Z1946 u46 46),(R Z5170 u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2745 117),(R (R Z5773 u112 112) u127 127),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4016 u78 78),(R Z7077 u16 16),(R u4 Z353 4)⟩,⟨Z1167,(R (R Z4790 u78 78) u90 90),(R (R Z7751 u30 30) u47 47),Z1167⟩,⟨(R u121 Z2126 121),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),Z6002,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4190 u90 90),(R Z7244 u46 46),(R u4 Z566 4)⟩,⟨Z1476,(R (R Z4883 u78 78) u112 112),Z1476,Z1476⟩,⟨Z2242,(R Z5465 u91 91),Z2242,Z2242⟩,⟨Z3337,(R Z6361 u30 30),Z3337,Z3337⟩⟩,⟨⟨Z749,(R (R Z4368 u91 91) u127 127),(R (R Z7413 u16 16) u30 30),Z749⟩,⟨Z1746,(R Z5025 u120 120),Z1746,Z1746⟩,⟨Z2585,(R Z5579 u126 126),Z2585,Z2585⟩,⟨Z3577,(R Z6662 u47 47),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,Z6746,(R u65 Z24 65)⟩,⟨Z864,(R Z4500 u120 120),(R Z7442 u16 16),Z864⟩,⟨Z1799,Z5059,Z1799,Z1799⟩,⟨Z2648,(R (R Z5689 u112 112) u120 120),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z208 65),Z3827,(R Z6939 u16 16),(R u65 Z208 65)⟩,⟨(R u117 Z1059 117),(R Z4701 u126 126),(R Z7595 u30 30),(R u117 Z1059 117)⟩,⟨Z1973,(R Z5210 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2789 117),(R (R Z5813 u120 120) u127 127),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4080 u103 103),(R Z7135 u30 30),(R u65 Z422 65)⟩,⟨(R u96 Z1219 96),(R Z4814 u78 78),(R (R Z7843 u46 46) u47 47),(R u96 Z1219 96)⟩,⟨Z2175,(R (R (R Z5369 u90 90) u103 103) u120 120),Z2175,Z2175⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6154 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z621,(R (R Z4254 u90 90) u91 91),(R Z7290 u47 47),Z621⟩,⟨Z1570,(R Z4922 u91 91),Z1570,Z1570⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5499 u91 91) u120 120),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3418,Z6462,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3684,(R (R Z6789 u16 16) u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,(R (R Z4548 u103 103) u126 126),(R Z7461 u16 16),Z917⟩,⟨(R u4 Z1837 4),(R Z5096 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2690 u60 60),(R (R Z5724 u103 103) u127 127),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z270,Z3876,(R Z6992 u30 30),Z270⟩,⟨Z1110,(R (R Z4735 u78 78) u90 90),(R Z7650 u30 30),Z1110⟩,⟨Z2040,(R (R Z5264 u103 103) u120 120),Z2040,Z2040⟩,⟨Z2878,(R (R Z5842 u112 112) u127 127),Z2878,Z2878⟩⟩,⟨⟨Z470,(R Z4120 u127 127),(R Z7184 u46 46),Z470⟩,⟨Z1312,(R (R Z4849 u78 78) u103 103),Z1312,Z1312⟩,⟨Z2198,(R (R (R Z5402 u90 90) u112 112) u127 127),Z2198,Z2198⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6226,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4296 u90 90),(R Z7333 u30 30),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z4950 u90 90) u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2379,(R Z5537 u103 103),Z2379,Z2379⟩,⟨Z3465,(R Z6537 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3732,(R Z6846 u30 30),(R u4 Z147 4)⟩,⟨(R Z969 u91 91),(R Z4614 u126 126),(R (R (R Z7483 u16 16) u46 46) u47 47),(R Z969 u91 91)⟩,⟨(R u53 Z1881 53),(R (R Z5146 u103 103) u126 126),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2731 53),(R (R (R Z5749 u103 103) u120 120) u127 127),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z321,(R (R Z3985 u78 78) u90 90),(R Z7049 u46 46),Z321⟩,⟨Z1135,(R (R Z4766 u78 78) u126 126),(R Z7719 u46 46),Z1135⟩,⟨(R u57 Z2093 57),(R (R Z5296 u112 112) u126 126),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2930 121),Z5958,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z532,Z4167,(R Z7205 u30 30),Z532⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z4868 u78 78),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2228,(R Z5445 u91 91),Z2228,Z2228⟩,⟨(R Z3233 u64 64),(R Z6316 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z736,(R (R Z4342 u91 91) u112 112),(R (R Z7392 u46 46) u47 47),Z736⟩,⟨(R u65 Z1698 65),Z4993,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5564 u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3533,(R Z6588 u46 46),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3780,(R Z6914 u47 47),(R u68 Z168 68)⟩,⟨(R u68 Z1008 68),(R (R Z4665 u112 112) u126 126),(R Z7554 u47 47),(R u68 Z1008 68)⟩,⟨(R Z1950 u46 46),(R (R Z5177 u112 112) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2750 117),(R (R Z5784 u120 120) u126 126),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4032 u78 78),Z7084,(R u68 Z367 68)⟩,⟨Z1177,(R (R Z4794 u78 78) u90 90),(R (R (R Z7763 u30 30) u46 46) u47 47),Z1177⟩,⟨Z2140,(R (R (R Z5325 u90 90) u91 91) u126 126),Z2140,Z2140⟩,⟨(R u57 Z2952 57),(R Z6018 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4205,(R Z7252 u30 30),(R u68 Z581 68)⟩,⟨Z1485,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1485,Z1485⟩,⟨Z2253,(R Z5476 u91 91),Z2253,Z2253⟩,⟨Z3353,(R Z6390 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z753,Z4382,(R Z7421 u16 16),Z753⟩,⟨Z1755,(R Z5032 u120 120),Z1755,Z1755⟩,⟨Z2601,(R (R Z5586 u126 126) u127 127),Z2601,Z2601⟩,⟨Z3586,(R Z6678 u47 47),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R Z6721 u30 30),(R u1 Z11 1)⟩,⟨(R u96 Z790 96),(R Z4407 u120 120),(R Z7428 u16 16),(R u96 Z790 96)⟩,⟨Z1764,(R (R Z5041 u112 112) u127 127),Z1764,Z1764⟩,⟨Z2608,(R (R Z5661 u103 103) u126 126),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z173 68),Z3793,Z6927,(R u68 Z173 68)⟩,⟨(R u68 Z1016 68),(R (R Z4672 u112 112) u127 127),(R Z7575 u47 47),(R u68 Z1016 68)⟩,⟨Z1961,(R Z5186 u127 127),Z1961,Z1961⟩,⟨(R u53 Z2755 53),(R Z5795 u127 127),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4041 u78 78) u126 126),(R Z7108 u30 30),(R u68 Z378 68)⟩,⟨Z1182,(R (R Z4801 u78 78) u91 91),(R Z7784 u47 47),Z1182⟩,⟨(R Z2157 u46 46),(R (R Z5333 u90 90) u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6058,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4226 u112 112),Z7260,(R u68 Z590 68)⟩,⟨Z1498,(R (R Z4894 u78 78) u120 120),Z1498,Z1498⟩,⟨(R Z2266 u60 60),(R (R Z5484 u91 91) u120 120),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3373,(R Z6410 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R Z6769 u30 30),(R u65 Z29 65)⟩,⟨Z885,(R Z4514 u103 103),(R (R Z7448 u16 16) u30 30),Z885⟩,⟨(R Z1816 u103 103),(R Z5078 u90 90),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2661,(R (R Z5703 u120 120) u126 126),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z219 65),Z3835,(R Z6944 u16 16),(R u65 Z219 65)⟩,⟨(R u117 Z1069 117),(R (R Z4713 u120 120) u126 126),(R (R Z7627 u46 46) u47 47),(R u117 Z1069 117)⟩,⟨(R Z1998 u47 47),(R (R Z5218 u91 91) u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2809 53),(R (R Z5822 u112 112) u127 127),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4096 u112 112),(R Z7142 u47 47),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z4819 u78 78) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,(R (R Z5378 u90 90) u120 120),Z2180,Z2180⟩,⟨(R u124 Z3086 124),Z6178,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z640,(R (R Z4270 u90 90) u103 103),(R (R Z7297 u16 16) u30 30),Z640⟩,⟨(R u96 Z1581 96),(R Z4935 u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2323,(R (R (R Z5508 u91 91) u126 126) u127 127),Z2323,Z2323⟩,⟨Z3427,(R Z6482 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3710,Z6809,(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,(R Z4564 u112 112),(R Z7468 u16 16),Z938⟩,⟨(R u68 Z1854 68),Z5107,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2701 124),(R (R Z5733 u103 103) u112 112),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z281,Z3881,(R Z7005 u46 46),Z281⟩,⟨Z1119,(R (R Z4749 u78 78) u126 126),(R Z7670 u47 47),Z1119⟩,⟨Z2053,(R Z5275 u126 126),Z2053,Z2053⟩,⟨(R u57 Z2915 57),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z493,Z4133,(R Z7190 u16 16),Z493⟩,⟨Z1348,(R (R Z4854 u78 78) u103 103),Z1348,Z1348⟩,⟨(R Z2212 u47 47),(R (R (R Z5413 u90 90) u120 120) u126 126),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6256 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z717,(R (R Z4306 u90 90) u126 126),(R Z7356 u30 30),Z717⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z4958 u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z5546,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3493,(R Z6546 u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3739,(R Z6871 u47 47),(R u4 Z156 4)⟩,⟨(R u4 Z980 4),(R Z4619 u127 127),(R Z7502 u30 30),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),(R Z5158 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),(R Z5764 u120 120),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z333 u103 103),(R Z3994 u78 78),(R Z7069 u16 16),(R Z333 u103 103)⟩,⟨Z1153,(R (R Z4780 u78 78) u120 120),(R Z7733 u30 30),Z1153⟩,⟨(R u121 Z2112 121),(R (R Z5308 u120 120) u126 126),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2937 121),Z5978,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4174 u120 120),(R Z7223 u46 46),(R Z545 u91 91)⟩,⟨Z1459,(R (R Z4875 u78 78) u127 127),Z1459,Z1459⟩,⟨Z2235,(R (R Z5454 u91 91) u103 103),Z2235,Z2235⟩,⟨Z3319,(R (R Z6334 u16 16) u46 46),Z3319,Z3319⟩⟩,⟨⟨Z742,(R Z4350 u91 91),(R Z7402 u16 16),Z742⟩,⟨Z1729,(R (R Z5010 u103 103) u126 126),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5570 u112 112) u126 126),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,(R Z6642 u47 47),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,Z6735,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4418 u127 127),(R Z7432 u16 16),(R u65 Z840 65)⟩,⟨Z1782,(R Z5047 u120 120),Z1782,Z1782⟩,⟨Z2613,(R Z5673 u112 112),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z180 1),Z3800,(R Z6932 u16 16),(R u1 Z180 1)⟩,⟨(R u53 Z1032 53),(R Z4685 u126 126),(R Z7584 u46 46),(R u53 Z1032 53)⟩,⟨Z1965,(R (R Z5193 u90 90) u91 91),Z1965,Z1965⟩,⟨(R u53 Z2759 53),(R (R Z5801 u112 112) u127 127),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4046 u78 78) u127 127),(R Z7124 u46 46),(R u1 Z389 1)⟩,⟨Z1198,(R (R Z4805 u78 78) u91 91),Z7801,Z1198⟩,⟨(R Z2162 u46 46),(R (R Z5339 u90 90) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3010 57),Z6078,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z600,(R Z4240 u120 120),(R Z7269 u47 47),Z600⟩,⟨Z1553,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1553,Z1553⟩,⟨(R u124 Z2271 124),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3384,(R Z6438 u47 47),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R Z6782 u16 16),(R u65 Z33 65)⟩,⟨Z897,(R Z4532 u103 103),(R Z7453 u16 16),Z897⟩,⟨(R u4 Z1825 4),(R (R Z5084 u90 90) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,(R (R Z5715 u103 103) u126 126),Z2667,Z2667⟩⟩,⟨⟨Z242,Z3854,(R Z6968 u47 47),Z242⟩,⟨Z1082,(R (R Z4718 u120 120) u127 127),(R Z7643 u30 30),Z1082⟩,⟨Z2030,Z5229,Z2030,Z2030⟩,⟨(R u53 Z2819 53),(R Z5830 u126 126),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z452,(R Z4107 u120 120),(R Z7160 u47 47),Z452⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z4825 u78 78) u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2185,(R (R Z5388 u90 90) u126 126),Z2185,Z2185⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6193 u30 30),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4277 u90 90),(R Z7301 u16 16),(R Z646 u78 78)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z4940 u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2334,(R Z5528 u120 120),Z2334,Z2334⟩,⟨Z3451,Z6502,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3719,Z6830,(R u68 (R u65 Z116 65) 68)⟩,⟨Z947,(R Z4576 u120 120),(R Z7474 u16 16),Z947⟩,⟨(R u68 Z1862 68),(R Z5114 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),(R (R Z5739 u103 103) u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z302,Z3885,(R Z7023 u46 46),Z302⟩,⟨Z1125,(R (R Z4757 u78 78) u103 103),(R Z7691 u30 30),Z1125⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z5284 u127 127),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2920 57),(R (R Z5862 u126 126) u127 127),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z514,(R Z4146 u103 103),(R Z7194 u16 16),Z514⟩,⟨Z1363,(R Z4859 u78 78),Z1363,Z1363⟩,⟨Z2220,(R Z5423 u91 91),Z2220,Z2220⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6298 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4322 u91 91),(R Z7360 u30 30),(R (R Z728 u16 16) u47 47)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z4964 u91 91) u126 126),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z5552 u112 112),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3500,(R (R Z6557 u30 30) u47 47),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,Z6904,(R u68 Z161 68)⟩,⟨(R u4 Z987 4),(R Z4642 u126 126),(R Z7518 u46 46),(R u4 Z987 4)⟩,⟨Z1924,(R Z5165 u112 112),Z1924,Z1924⟩,⟨(R u117 Z2742 117),(R Z5769 u112 112),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4005 u78 78) u103 103),(R Z7073 u16 16),(R u4 Z341 4)⟩,⟨Z1163,(R (R Z4787 u78 78) u90 90),(R (R Z7738 u30 30) u47 47),Z1163⟩,⟨(R u121 Z2121 121),(R (R (R Z5316 u90 90) u91 91) u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2941 121),(R Z5990 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4185 u127 127),(R Z7235 u47 47),(R u4 Z555 4)⟩,⟨(R Z1471 u30 30),(R (R Z4879 u78 78) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2239,(R (R (R Z5460 u91 91) u103 103) u120 120),Z2239,Z2239⟩,⟨Z3327,Z6350,Z3327,Z3327⟩⟩,⟨⟨Z746,(R (R Z4361 u91 91) u126 126),(R Z7409 u16 16),Z746⟩,⟨Z1738,(R Z5017 u120 120),Z1738,Z1738⟩,⟨Z2576,(R Z5575 u126 126),Z2576,Z2576⟩,⟨Z3570,(R Z6658 u46 46),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z6740,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4493,(R Z7439 u16 16),(R u65 Z851 65)⟩,⟨Z1790,(R (R Z5053 u120 120) u127 127),Z1790,Z1790⟩,⟨Z2639,(R Z5683 u120 120),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z202 65),Z3808,(R (R Z6936 u16 16) u30 30),(R u65 Z202 65)⟩,⟨(R u117 Z1053 117),(R Z4693 u120 120),(R Z7592 u30 30),(R u117 Z1053 117)⟩,⟨Z1970,(R (R Z5206 u90 90) u126 126),Z1970,Z1970⟩,⟨(R u53 Z2763 53),(R Z5809 u126 126),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4061 u91 91),(R Z7132 u30 30),(R u65 Z415 65)⟩,⟨(R u96 Z1210 96),(R (R (R Z4809 u78 78) u91 91) u120 120),(R (R Z7827 u46 46) u47 47),(R u96 Z1210 96)⟩,⟨Z2169,(R (R Z5363 u90 90) u103 103),Z2169,Z2169⟩,⟨(R u57 Z3014 57),Z6122,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z605,(R Z4251 u127 127),(R Z7280 u47 47),Z605⟩,⟨Z1567,(R Z4919 u126 126),Z1567,Z1567⟩,⟨(R u124 Z2284 124),(R (R Z5495 u91 91) u120 120),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3413,(R Z6454 u30 30),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3680,(R Z6786 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z914 u90 90),(R (R Z4539 u103 103) u120 120),(R (R Z7457 u16 16) u46 46),(R Z914 u90 90)⟩,⟨(R u4 Z1833 4),(R (R Z5091 u91 91) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2678,(R Z5720 u103 103),Z2678,Z2678⟩⟩,⟨⟨Z250,Z3873,(R Z6978 u46 46),Z250⟩,⟨(R Z1100 u30 30),(R (R Z4730 u126 126) u127 127),(R Z7647 u30 30),(R Z1100 u30 30)⟩,⟨Z2036,(R Z5256 u126 126),Z2036,Z2036⟩,⟨(R u117 Z2845 117),(R (R Z5837 u126 126) u127 127),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z462,(R Z4115 u126 126),(R Z7178 u30 30),Z462⟩,⟨(R Z1309 u30 30),(R (R Z4845 u78 78) u120 120),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2189,(R (R Z5397 u90 90) u112 112),Z2189,Z2189⟩,⟨(R u124 Z3094 124),(R Z6218 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4290 u90 90),(R Z7305 u16 16),(R Z650 u78 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z4946 u90 90),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2345,(R Z5533 u103 103),Z2345,Z2345⟩,⟨Z3456,(R Z6533 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3727,(R Z6843 u30 30),(R u4 Z144 4)⟩,⟨Z966,(R Z4586 u127 127),(R (R Z7479 u16 16) u46 46),Z966⟩,⟨(R u53 Z1874 53),(R Z5137 u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),(R (R Z5745 u103 103) u126 126),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z309,(R Z3977 u78 78),(R Z7043 u30 30),Z309⟩,⟨Z1129,(R (R Z4761 u78 78) u112 112),(R Z7695 u30 30),Z1129⟩,⟨(R u57 Z2086 57),(R Z5292 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z519,(R Z4161 u112 112),(R (R Z7198 u16 16) u46 46),Z519⟩,⟨Z1397,(R (R Z4864 u78 78) u120 120),Z1397,Z1397⟩,⟨Z2224,(R (R Z5427 u91 91) u120 120),Z2224,Z2224⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z6310 u16 16) u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z732,(R Z4334 u91 91),(R Z7367 u47 47),Z732⟩,⟨(R u65 Z1689 65),(R Z4975 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z5559 u112 112),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3527,(R Z6562 u30 30),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,Z6911,(R u68 Z165 68)⟩,⟨(R u68 Z1002 68),(R Z4653 u112 112),(R (R Z7527 u30 30) u46 46),(R u68 Z1002 68)⟩,⟨Z1947,(R Z5173 u112 112),Z1947,Z1947⟩,⟨(R u117 Z2747 117),(R Z5777 u126 126),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4021 u78 78) u112 112),(R (R Z7078 u16 16) u46 46),(R u68 Z361 68)⟩,⟨Z1172,(R (R Z4791 u78 78) u90 90),(R (R Z7756 u30 30) u47 47),Z1172⟩,⟨(R u121 Z2128 121),(R (R Z5321 u90 90) u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2945 121),Z6006,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4194 u91 91),(R Z7245 u47 47),(R u68 Z574 68)⟩,⟨Z1478,(R (R Z4884 u78 78) u112 112),Z1478,Z1478⟩,⟨Z2243,(R (R Z5466 u91 91) u112 112),Z2243,Z2243⟩,⟨Z3341,(R Z6362 u30 30),Z3341,Z3341⟩⟩,⟨⟨Z750,Z4373,(R Z7414 u16 16),Z750⟩,⟨Z1749,(R Z5027 u126 126),Z1749,Z1749⟩,⟨Z2598,(R Z5580 u127 127),Z2598,Z2598⟩,⟨Z3581,(R Z6663 u47 47),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z6749 u16 16),(R u65 Z25 65)⟩,⟨Z869,(R Z4505 u126 126),(R (R Z7444 u16 16) u30 30),Z869⟩,⟨Z1805,(R Z5071 u126 126),Z1805,Z1805⟩,⟨Z2649,(R (R Z5691 u112 112) u126 126),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3829,(R Z6940 u16 16),(R u65 Z212 65)⟩,⟨(R u117 Z1062 117),(R Z4704 u126 126),Z7599,(R u117 Z1062 117)⟩,⟨Z1974,(R Z5212 u91 91),Z1974,Z1974⟩,⟨(R (R Z2805 u120 120) u126 126),(R (R Z5816 u126 126) u127 127),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4084,Z7137,(R u65 Z424 65)⟩,⟨(R u96 Z1222 96),(R (R Z4815 u78 78) u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2176,(R (R (R Z5371 u90 90) u103 103) u126 126),Z2176,Z2176⟩,⟨(R u121 Z3039 121),(R Z6156 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z624,(R (R Z4256 u90 90) u91 91),(R Z7293 u16 16),Z624⟩,⟨Z1571,Z4923,Z1571,Z1571⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5501 u91 91) u126 126),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3420,Z6466,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3686,(R (R Z6790 u16 16) u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z922,(R (R Z4549 u103 103) u127 127),(R Z7462 u16 16),Z922⟩,⟨(R u4 Z1838 4),(R (R Z5098 u91 91) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2691 u60 60),(R (R Z5728 u103 103) u120 120),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z275 u78 78),Z3877,(R Z6995 u30 30),(R Z275 u78 78)⟩,⟨Z1113,(R (R Z4736 u78 78) u91 91),Z7653,Z1113⟩,⟨Z2044,(R (R Z5266 u103 103) u126 126),Z2044,Z2044⟩,⟨(R Z2880 u64 64),(R (R Z5845 u112 112) u126 126),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4122,(R Z7185 u47 47),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1313 u30 30),(R (R Z4850 u78 78) u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2199,(R (R Z5404 u90 90) u120 120),Z2199,Z2199⟩,⟨(R u124 Z3098 124),(R Z6234 u16 16),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4297 u90 90) u120 120),Z7334,(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1644 96),(R (R Z4951 u90 90) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2396 u78 78) u112 112),(R (R Z5538 u103 103) u120 120),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3467,(R Z6538 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3733,Z6850,(R u4 Z152 4)⟩,⟨Z970,(R Z4615 u126 126),(R (R Z7484 u16 16) u46 46),Z970⟩,⟨(R u53 Z1883 53),(R (R Z5147 u103 103) u127 127),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2732 53),(R (R (R Z5752 u103 103) u126 126) u127 127),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z328,(R (R Z3986 u78 78) u90 90),(R Z7050 u47 47),Z328⟩,⟨Z1137,(R (R Z4767 u78 78) u127 127),(R Z7720 u47 47),Z1137⟩,⟨(R u57 Z2095 57),(R (R Z5297 u112 112) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),Z5962,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4168,(R Z7212 u47 47),(R Z540 u91 91)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z4869 u78 78) u112 112),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2230,(R (R Z5447 u91 91) u112 112),Z2230,Z2230⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6318 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z737,(R (R Z4343 u91 91) u112 112),(R Z7398 u16 16),Z737⟩,⟨(R u65 Z1700 65),(R Z4998 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5565 u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,Z6602,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3782,Z6915,(R u68 Z169 68)⟩,⟨(R u68 Z1010 68),(R (R Z4666 u112 112) u126 126),(R (R Z7561 u46 46) u47 47),(R u68 Z1010 68)⟩,⟨Z1952,(R Z5179 u120 120),Z1952,Z1952⟩,⟨(R u117 Z2751 117),(R (R Z5785 u120 120) u127 127),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4033 u78 78) u120 120),(R Z7085 u30 30),(R u68 Z371 68)⟩,⟨Z1178,(R (R (R Z4795 u78 78) u90 90) u120 120),(R (R Z7764 u30 30) u46 46),Z1178⟩,⟨Z2145,(R (R (R Z5326 u90 90) u91 91) u127 127),Z2145,Z2145⟩,⟨(R u57 Z2953 57),Z6022,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4206,(R (R Z7253 u30 30) u46 46),(R u68 Z583 68)⟩,⟨Z1490,(R Z4889 u78 78),Z1490,Z1490⟩,⟨Z2255,(R (R Z5477 u91 91) u120 120),Z2255,Z2255⟩,⟨Z3355,Z6394,Z3355,Z3355⟩⟩,⟨⟨Z754,(R Z4393 u112 112),(R Z7423 u16 16),Z754⟩,⟨Z1760,(R Z5034 u126 126),Z1760,Z1760⟩,⟨Z2602,(R Z5654 u103 103),Z2602,Z2602⟩,⟨Z3589,(R (R Z6689 u46 46) u47 47),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37137 ok37137)
