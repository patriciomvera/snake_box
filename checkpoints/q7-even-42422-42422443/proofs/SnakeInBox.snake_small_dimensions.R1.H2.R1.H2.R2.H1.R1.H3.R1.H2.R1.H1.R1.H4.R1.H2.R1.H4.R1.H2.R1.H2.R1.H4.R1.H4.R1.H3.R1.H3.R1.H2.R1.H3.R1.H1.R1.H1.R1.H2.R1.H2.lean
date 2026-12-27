import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s39503 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113643491687329514818043960) (lf 16845832248) (lf 90117)) (node (lf 56628540203047) (lf 2064389) (lf 11006345252) (lf 56628540203047)) (node (lf 17114325167) (lf 139653010145376) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 9150566947541339553850) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1384601) (lf 3178773) (lf 8191093036038052151308) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 1080963975053443126) (lf 108863999754296) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 8412724198492798189612) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 138553766740046) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 3490115) (lf 7969669061156398088212) (lf 1812111379)) (node (lf 3691405347) (lf 1080987064931844192) (lf 3691405347) (lf 3691405347)) (node (lf 62128917192721) (lf 1135032462100693038) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859787) (lf 1022401787203895308) (lf 1859787) (lf 1859787))) (node (node (lf 12550627467) (lf 3309929) (lf 122055857782806) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 131953475846196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631447) (lf 9372026952319524274228) (lf 122609976631447) (lf 122609976631447)) (node (lf 974947) (lf 1044959918455324698) (lf 974947) (lf 974947)))) (node (node (node (lf 1597575) (lf 1040507) (lf 16845881406) (lf 1597575)) (node (lf 2751782949) (lf 138550008913964) (lf 8560118003799113007142) (lf 2751782949)) (node (lf 1597507) (lf 7527055302971760164908) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 981896874993238092) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11476885643) (lf 3211553) (lf 972854491232043020) (lf 11476885643)) (node (lf 34637904994319) (lf 138550948454458) (lf 936857579513495612) (lf 34637904994319)) (node (lf 5167996939) (lf 1144052855360962604) (lf 5167996939) (lf 5167996939)) (node (lf 62129454227497) (lf 1135030265761759318) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3556941843) (lf 3440975) (lf 90169885884436) (lf 3556941843)) (node (lf 33538661834773) (lf 1144039658604183652) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 837768491972378676) (lf 1728595) (lf 1728595)) (node (lf 16175177901) (lf 1022399588314824718) (lf 16175177901) (lf 16175177901))) (node (node (lf 1318945) (lf 3539315) (lf 8191102054232423186464) (lf 1318945)) (node (lf 12416639157) (lf 112162668904506) (lf 12416639157) (lf 12416639157)) (node (lf 6510288969) (lf 9371864823832450269238) (lf 6510288969) (lf 6510288969)) (node (lf 2056419) (lf 10738229280) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1105927) (lf 140203773386943) (lf 1044959922079203408) (lf 1105927)) (node (lf 15637749925) (lf 138550143148078) (lf 122056931524646) (lf 15637749925)) (node (lf 112713432342723) (lf 8043600165833586163756) (lf 112713432342723) (lf 112713432342723)) (node (lf 827491) (lf 8855446073854818779212) (lf 827491) (lf 827491))) (node (node (lf 43433863553039) (lf 3457325) (lf 7305586271203111387150) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 1144026463994478599) (lf 118760007204926) (lf 8781505959783715651750)) (node (lf 12248998395249496195084) (lf 1135007173332877358) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132506789388489) (lf 8855464095949909688410) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7896026202252887867526) (lf 3473751) (lf 104463537258516) (lf 7896026202252887867526)) (node (lf 134702591025301) (lf 98967589650476) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852466197) (lf 9371864822732938641460) (lf 7852466197) (lf 7852466197)) (node (lf 8523735087) (lf 1022407285298987028) (lf 8523735087) (lf 8523735087))) (node (node (lf 87650737709102135901454371) (lf 3506559) (lf 7305793446681575456800) (lf 87650737709102135901454371)) (node (lf 34638710399027) (lf 126457528238156) (lf 34638710399027) (lf 34638710399027)) (node (lf 1117015867454455960) (lf 8855446061760190873654) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712114357) (lf 1022418281623388198) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 598033) (lf 3211529) (lf 6493920523659648335884) (lf 598033)) (node (lf 12550791339) (lf 1116991671687872519) (lf 108863462883376) (lf 12550791339)) (node (lf 127008023060679) (lf 9150503889449974857772) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497435301) (lf 981902372551442510) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5435957261) (lf 3424567) (lf 7969786151448175050766) (lf 5435957261)) (node (lf 16174686383) (lf 1117010364258517078) (lf 122059750096976) (lf 16174686383)) (node (lf 8707800064226900869260) (lf 1035923578652573742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007727) (lf 9372026976508780085344) (lf 1007727) (lf 1007727))) (node (node (lf 12416393367) (lf 3408225) (lf 91269531746326) (lf 12416393367)) (node (lf 65425170161703) (lf 119858445107246) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641372183) (lf 9371927873127721943092) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192074449) (lf 1022408384944848918) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 95119098552483) (lf 13691314252) (lf 8191147092427720228900) (lf 95119098552483)) (node (lf 1126002723126591642) (lf 125358687682646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1794253) (lf 1135019268766269498) (lf 1794253) (lf 1794253)) (node (lf 16712130791) (lf 1130525564072607792) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 155659) (lf 136905775325369) (lf 118753900298300) (lf 155659)) (node (lf 100616656707747) (lf 17046741118) (lf 8560172045895129923620) (lf 100616656707747)) (node (lf 140200551833775) (lf 16913301604) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862875) (lf 8486511182484352008250) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1138699) (lf 3293461) (lf 91268860657676) (lf 1138699)) (node (lf 97318390243469) (lf 138550680018998) (lf 122058139484216) (lf 97318390243469)) (node (lf 14564270279) (lf 9371954890327439704108) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394278) (lf 138554572144718) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3422773267) (lf 3342661) (lf 7305631310497920057364) (lf 3422773267)) (node (lf 12148170915) (lf 1144037459110920199) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461164236816) (lf 9372062977818008420398) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1663147) (lf 1022413881831981068) (lf 1663147) (lf 1663147))) (node (node (lf 981886983751221386) (lf 3506539) (lf 96767358402586) (lf 981886983751221386)) (node (lf 9076653868811560468630) (lf 102266795671606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 8264979114614571089974) (lf 135804116066455) (lf 135804116066455)) (node (lf 811059) (lf 1022413883174158368) (lf 811059) (lf 811059)))) (node (node (node (lf 1335443) (lf 2089211) (lf 15235317828) (lf 1335443)) (node (lf 3288670245) (lf 819750798618968110) (lf 999890383050080294) (lf 3288670245)) (node (lf 13624713411) (lf 1135002775152082988) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 1144026463994495052) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 42334217707533) (lf 3359011) (lf 8191210129628363997196) (lf 42334217707533)) (node (lf 91277957943849737030778894) (lf 963882479503720524) (lf 999917870841004092) (lf 91277957943849737030778894)) (node (lf 13758980291) (lf 8043591159733843034158) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 9371972927815693402198) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12147957909) (lf 3244369) (lf 7010591491709087449108) (lf 12147957909)) (node (lf 31339638464533) (lf 138553900974085) (lf 31339638464533) (lf 31339638464533)) (node (lf 679955) (lf 8412553066105004310580) (lf 679955) (lf 679955)) (node (lf 16980484301) (lf 1022413881966198798) (lf 16980484301) (lf 16980484301))) (node (node (lf 158336117121040) (lf 3424633) (lf 96767761055776) (lf 158336117121040)) (node (lf 12416639145) (lf 123157785346106) (lf 12416639145) (lf 12416639145)) (node (lf 103972048137830297584074776) (lf 1116992771199713334) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859763) (lf 1022418281489170468) (lf 1859763) (lf 1859763)))) (node (node (node (lf 581639) (lf 1148555359906676926) (lf 1044959922616074328) (lf 581639)) (node (lf 8560118009301034123428) (lf 918833289090400308) (lf 8560118009296671146032) (lf 8560118009301034123428)) (node (lf 918844288368394372) (lf 1135007173198659628) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876195) (lf 9150611993433217990732) (lf 1876195) (lf 1876195))) (node (node (lf 783705509597364358) (lf 3457327) (lf 6125039686479826386958) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 123151745400839) (lf 8560181070686570725444) (lf 8781505959233624260750)) (node (lf 14027432139) (lf 8264979110216524578862) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803241) (lf 9371981937213971415130) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1677910037) (lf 3227993) (lf 8191291198819703324692) (lf 1677910037)) (node (lf 1098979476296319124) (lf 119858310889516) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1531287650886631444) (lf 1116991671688085556) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16175194287) (lf 124804502355988) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476983971) (lf 100064618266629) (lf 7674737335355692335136) (lf 11476983971)) (node (lf 34638576115739) (lf 139651667968076) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844703002650) (lf 9150611981338590085174) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2023543) (lf 1022425978204897318) (lf 2023543) (lf 2023543)))) (node (node (node (lf 79791760605869320014184452) (lf 3326217) (lf 81373255860236) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 918834388467810358) (lf 8191327243009885143088) (lf 6862972516324592599178)) (node (lf 8486466154191170060422) (lf 1008900880974069804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 1144031961552699470) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9731956877) (lf 3277113) (lf 936826793187835918) (lf 9731956877)) (node (lf 11879686289) (lf 1080983764853276677) (lf 127558247841886) (lf 11879686289)) (node (lf 52232238784527) (lf 8265105211006091182126) (lf 52232238784527) (lf 52232238784527)) (node (lf 811051) (lf 9372026978707803340900) (lf 811051) (lf 811051))) (node (node (lf 14563877013) (lf 3514795) (lf 101165136543766) (lf 14563877013)) (node (lf 101717107957927) (lf 136351119769646) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 1135030263480057908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856689) (lf 1022435872735952918) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99517413531813) (lf 14630821978) (lf 7010591500505180471332) (lf 99517413531813)) (node (lf 173726931304500) (lf 123159932829786) (lf 173726931304500) (lf 173726931304500)) (node (lf 2072801) (lf 1026922976333381690) (lf 2072801) (lf 2072801)) (node (lf 17114783959) (lf 11812167728) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136904835801273) (lf 811068) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 819749699107340332) (lf 114360215797796) (lf 100617059360931)) (node (lf 12819243169) (lf 16913317990) (lf 12819243169) (lf 12819243169)) (node (lf 123160269373654) (lf 8855464078357723643962) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 2885902347) (lf 3277079) (lf 8191147079233580695564) (lf 2885902347)) (node (lf 1062946280693907620) (lf 963872583764852794) (lf 972881979022753852) (lf 1062946280693907620)) (node (lf 15638012101) (lf 8855473077860397006892) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 139654889193550) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 3293511) (lf 87970862596116) (lf 14161191059)) (node (lf 12282388627) (lf 1080989262411497479) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 8043600170231632674868) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194637) (lf 1022425976460066828) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403094669) (lf 3441009) (lf 8191291202118238208026) (lf 10403094669)) (node (lf 66524279136309) (lf 119858981978166) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 918834384776822838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056437) (lf 1022421579755667488) (lf 2056437) (lf 2056437)))) (node (node (node (lf 106501) (lf 2089087) (lf 1022439174492110918) (lf 106501)) (node (lf 7046832169) (lf 1026916381478387758) (lf 104464745218086) (lf 7046832169)) (node (lf 8338874188302428700867) (lf 7527082324569524437036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 1135024767532449868) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9887797121270329483268) (lf 3227941) (lf 8191291194421656813580) (lf 9887797121270329483268)) (node (lf 105015240155303) (lf 1026932871938015239) (lf 15570108476) (lf 105015240155303)) (node (lf 14698504331) (lf 9371756733043346669614) (lf 14698504331) (lf 14698504331)) (node (lf 136904835916005) (lf 9372026971011221946454) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10256777027746147745798) (lf 3375445) (lf 8191183112428646236180) (lf 10256777027746147745798)) (node (lf 93091568025198314593337364) (lf 138554572333168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 9371783757939645825076) (lf 14430134419) (lf 14430134419)) (node (lf 7584211047) (lf 1022435872199081998) (lf 7584211047) (lf 7584211047))) (node (node (lf 15100813465) (lf 3187075) (lf 8191183119025716002848) (lf 15100813465)) (node (lf 136901614297241) (lf 136351925076026) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043033) (lf 9150548930943806783542) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131109) (lf 1022425978070679588) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1630343) (lf 3227907) (lf 15235530846) (lf 1630343)) (node (lf 3959791659) (lf 1008905281503756340) (lf 999895880608219184) (lf 3959791659)) (node (lf 1026932878649892996) (lf 8855274919476792344620) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876069) (lf 9150621000632472748108) (lf 1876069) (lf 1876069))) (node (node (lf 95667109314694) (lf 3260721) (lf 7674566188674247294990) (lf 95667109314694)) (node (lf 11216124826914795094032) (lf 16912523342) (lf 118760409858116) (lf 11216124826914795094032)) (node (lf 14027432133) (lf 8043699246124900122670) (lf 14027432133) (lf 14027432133)) (node (lf 9150634525732254580904) (lf 1144052858447970394) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214797333) (lf 3391835) (lf 127553281785876) (lf 2214797333)) (node (lf 1499191) (lf 136350985551916) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 8412679166894570913844) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 1022435872601735188) (lf 1974385) (lf 1974385))) (node (node (lf 24741763391523) (lf 12080685108) (lf 118757993938976) (lf 24741763391523)) (node (lf 94905178115550791936065562) (lf 15301640270) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070923) (lf 1135039059707428918) (lf 14967070923) (lf 14967070923)) (node (lf 8121147447) (lf 1044959919260631078) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1646727) (lf 3260685) (lf 6051252709085342334988) (lf 1646727)) (node (lf 33538124898317) (lf 981884783251111990) (lf 855785088431390776) (lf 33538124898317)) (node (lf 4899528773) (lf 8265105209906579554348) (lf 4899528773) (lf 4899528773)) (node (lf 65427989127239) (lf 1117012562409111630) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10805715085) (lf 3440955) (lf 107761669537806) (lf 10805715085)) (node (lf 16174686353) (lf 138553095921754) (lf 16174686353) (lf 16174686353)) (node (lf 100949364644900102929465358) (lf 9150566940944269787182) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941731) (lf 1135039062928654438) (lf 1941731) (lf 1941731))) (node (node (lf 7969822190145161576596) (lf 3457381) (lf 7674701301061115166742) (lf 7969822190145161576596)) (node (lf 101717107859607) (lf 102266661453876) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 9150611980239078457396) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587504) (lf 15234940950) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6641602578041397330052) (lf 15033171975) (lf 8560118002699601379364) (lf 6641602578041397330052)) (node (lf 69823216705591) (lf 136354072559706) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 1144016568389845050) (lf 53332690034775) (lf 53332690034775)) (node (lf 16577650871) (lf 1022424879901212728) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1597573) (lf 9187586568371679461560) (lf 972881979761164350) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1008900883457245228) (lf 6789194543922755797030) (lf 8486285992611741450374)) (node (lf 12752191648) (lf 16913465464) (lf 12752191648) (lf 12752191648)) (node (lf 139652943790294) (lf 1135039059975864378) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 13624254603) (lf 3195163) (lf 7969822179145682452492) (lf 13624254603)) (node (lf 1062946280693858444) (lf 1035930177802911802) (lf 936856480001851452) (lf 1062946280693858444)) (node (lf 8560262142083443769540) (lf 1135039059036340268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642343) (lf 1135026967226826838) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013756563) (lf 3440973) (lf 7674584206371291693076) (lf 12013756563)) (node (lf 1482805) (lf 1117018060974129252) (lf 1482805) (lf 1482805)) (node (lf 1080978823225868432) (lf 8855256909476329340980) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7315497005) (lf 1130525561656688652) (lf 7315497005) (lf 7315497005))) (node (node (lf 1319061) (lf 3391859) (lf 127553684439066) (lf 1319061)) (node (lf 11511025036863824265240) (lf 131953610063926) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288983) (lf 8486421108292781178934) (lf 6510288983) (lf 6510288983)) (node (lf 2056439) (lf 1022435873407041568) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1155205) (lf 14093884496544902398014) (lf 15235334214) (lf 1155205)) (node (lf 12416524455) (lf 1116988374025961518) (lf 8191291208715307974694) (lf 12416524455)) (node (lf 6778560579) (lf 1135006073687015468) (lf 6778560579) (lf 6778560579)) (node (lf 15101272225) (lf 8855419052257054507084) (lf 15101272225) (lf 15101272225))) (node (node (lf 11611021453) (lf 3260711) (lf 127552744914956) (lf 11611021453)) (node (lf 131403519221903) (lf 138552156397644) (lf 8191291221909447508030) (lf 131403519221903)) (node (lf 42336231399437) (lf 8043600166933097791534) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404841) (lf 8855446081551400173658) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 118209782161559) (lf 3490133) (lf 999880487445430292) (lf 118209782161559)) (node (lf 101716973740181) (lf 139654889250942) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973368901) (lf 8412634130898297126964) (lf 5973368901) (lf 5973368901)) (node (lf 8523735143) (lf 16845488142) (lf 8523735143) (lf 8523735143))) (node (node (lf 15100813465) (lf 3383707) (lf 891800691847692320) (lf 15100813465)) (node (lf 16711622825) (lf 117661435084876) (lf 16711622825) (lf 16711622825)) (node (lf 1008925627905540248) (lf 8855419040162426601526) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852564533) (lf 1044959919126413348) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 598023) (lf 3514795) (lf 5903597691702104670220) (lf 598023)) (node (lf 11745468587) (lf 1035926879268028468) (lf 7674728336952530599984) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 918828887218683948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 1135039061183823948) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288473615) (lf 3473717) (lf 90169483231246) (lf 3288473615)) (node (lf 132503030849709) (lf 1026938369496236039) (lf 118760544075846) (lf 132503030849709)) (node (lf 130306155323533) (lf 9150503890549486485550) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 9371972933313251541088) (lf 893027) (lf 893027))) (node (node (lf 5972959257) (lf 3539291) (lf 8191075027137100775446) (lf 5972959257)) (node (lf 65425170178103) (lf 100067235512366) (lf 65425170178103) (lf 65425170178103)) (node (lf 52232775720983) (lf 8412697181293080428596) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992432) (lf 15234924564) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88255274378863047984037892) (lf 12482723845) (lf 7969741127546529169444) (lf 88255274378863047984037892)) (node (lf 105015911211163) (lf 2064462) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101288653) (lf 8265060181606887161914) (lf 15101288653) (lf 15101288653)) (node (lf 7986798679) (lf 124806381404208) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1646725) (lf 3211535) (lf 8191075021639542636556) (lf 1646725)) (node (lf 59927477755949) (lf 1008906381149601846) (lf 12348522552) (lf 59927477755949)) (node (lf 5436416069) (lf 8855419034664868462636) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 1080987063388209230) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027071633) (lf 3244349) (lf 122055320911886) (lf 14027071633)) (node (lf 3959857203) (lf 1026943867054456839) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434569) (lf 8855446057362144362542) (lf 62127843434569) (lf 62127843434569)) (node (lf 1958115) (lf 1144052859924365424) (lf 1958115) (lf 1958115))) (node (node (lf 1270046982567772170) (lf 3424615) (lf 108861718052886) (lf 1270046982567772170)) (node (lf 105015642742935) (lf 119858847760436) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 9150620987438333214772) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085497268139327664) (lf 124804905009178) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8412526040113757855876) (lf 16107217008) (lf 936838887815741476) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 126458870415456) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701911) (lf 9371909862027747311674) (lf 69825498701911) (lf 69825498701911)) (node (lf 66527500640313) (lf 1022439173552586808) (lf 66527500640313) (lf 66527500640313)))))) (node (node (node (node (node (lf 548869) (lf 13872496542763149099064) (lf 124807723647036) (lf 548869)) (node (lf 88858040197222780681601030) (lf 2064517) (lf 8191210142822503530532) (lf 88858040197222780681601030)) (node (lf 105015911309487) (lf 126459138850916) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364418639) (lf 1135026965347778618) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1646745) (lf 3195157) (lf 90169349013516) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 1116992772072472630) (lf 8191291218610912624696) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 8486511174787770613804) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 1144039658134208590) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3422724115) (lf 3195205) (lf 82473304375316) (lf 3422724115)) (node (lf 3959840787) (lf 138553498574944) (lf 3959840787) (lf 3959840787)) (node (lf 101553310987325458780586000) (lf 9150620984139798331438) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859755) (lf 1022405085738827788) (lf 1859755) (lf 1859755))) (node (node (lf 14698111115) (lf 3359083) (lf 127553416003606) (lf 14698111115)) (node (lf 9076653869361651925142) (lf 136351522422836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1144052855897833524) (lf 118211661586583) (lf 118211661586583)) (node (lf 974931) (lf 15234973722) (lf 974931) (lf 974931)))) (node (node (node (lf 1204363) (lf 1007707) (lf 1022425980218163268) (lf 1204363)) (node (lf 3288670247) (lf 138550008930348) (lf 101166210285606) (lf 3288670247)) (node (lf 4765294659) (lf 8043564137036567134252) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 1026932871938031692) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13624369291) (lf 3244321) (lf 999876089398919180) (lf 13624369291)) (node (lf 34637770711055) (lf 1144016568860000314) (lf 13288128572) (lf 34637770711055)) (node (lf 6107553867) (lf 6715425586424339398702) (lf 6107553867) (lf 6107553867)) (node (lf 66527500738633) (lf 9371954913417183887446) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3556974613) (lf 3457359) (lf 91269397528596) (lf 3556974613)) (node (lf 29140480991253) (lf 1080990363466727526) (lf 29140480991253) (lf 29140480991253)) (node (lf 712787) (lf 7896044232040197341236) (lf 712787) (lf 712787)) (node (lf 16980484325) (lf 1022405085873045518) (lf 16980484325) (lf 16980484325))) (node (node (lf 158331889188880) (lf 3252619) (lf 91270202834976) (lf 158331889188880)) (node (lf 101717107974313) (lf 12482887738) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120967257) (lf 1008906378532208694) (lf 8120967257) (lf 8120967257)) (node (lf 2056403) (lf 15235022880) (lf 2056403) (lf 2056403)))) (node (node (node (lf 122887) (lf 1148555360443678942) (lf 13959454800) (lf 122887)) (node (lf 12416589993) (lf 819754097153851444) (lf 127554489745446) (lf 12416589993)) (node (lf 125907571876035) (lf 8264961094718503436332) (lf 125907571876035) (lf 125907571876035)) (node (lf 843875) (lf 9371954907919625748556) (lf 843875) (lf 843875))) (node (node (lf 9961448974183116652550) (lf 3359023) (lf 7674521152677973508110) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 1144026464598868044) (lf 122058542137406) (lf 8781442908838841073806)) (node (lf 12249124497688531386380) (lf 9371765740242601426990) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 136904835899593) (lf 9150612001129799385178) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 963870386017198214) (lf 3490135) (lf 8191237155624174780436) (lf 963870386017198214)) (node (lf 134702322458773) (lf 100067101294636) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852302357) (lf 981883680853704756) (lf 7852302357) (lf 7852302357)) (node (lf 7449731119) (lf 1022408384810631188) (lf 7449731119) (lf 7449731119))) (node (node (lf 11208532131) (lf 3539327) (lf 7674728328156437577760) (lf 11208532131)) (node (lf 34638710399003) (lf 131955086458956) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 1135030263614275638) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 124805710315558) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 335897) (lf 3227913) (lf 666609714691473420) (lf 335897)) (node (lf 11745452171) (lf 138550545784884) (lf 8191291214212866113584) (lf 11745452171)) (node (lf 127008023044291) (lf 1135019267826745388) (lf 127008023044291) (lf 127008023044291)) (node (lf 134705543946405) (lf 1008923970718318670) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 3288604689) (lf 3473719) (lf 96766553096206) (lf 3288604689)) (node (lf 132503030849681) (lf 138552827502678) (lf 127557308317776) (lf 132503030849681)) (node (lf 52232238784583) (lf 1080959575597367342) (lf 52232238784583) (lf 52232238784583)) (node (lf 909387) (lf 1144052858850623584) (lf 909387) (lf 909387))) (node (node (lf 14563877015) (lf 3440993) (lf 7674638250666331865110) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 123156980039726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907479) (lf 8412724202890844700724) (lf 65427317907479) (lf 65427317907479)) (node (lf 132507192074417) (lf 1022418280549646358) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99517413499043) (lf 1089614) (lf 8560081973902582349860) (lf 99517413499043)) (node (lf 9224227823600260169882) (lf 136353804124246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2072795) (lf 9371864826031473524794) (lf 2072795) (lf 2072795)) (node (lf 16712130775) (lf 1044959919931719728) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 286731) (lf 136905641238745) (lf 124809065988156) (lf 286731)) (node (lf 100617059377319) (lf 17046757502) (lf 107763145932836) (lf 100617059377319)) (node (lf 1144019321196298414) (lf 139653278580836) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202833862871) (lf 8855446063959214129210) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1006739467) (lf 3162391) (lf 6789194529629104635916) (lf 1006739467)) (node (lf 130304007577765) (lf 1144014369836744758) (lf 127555697705016) (lf 130304007577765)) (node (lf 15638012103) (lf 8855464070661142249516) (lf 15638012103) (lf 15638012103)) (node (lf 8781695141208057757862) (lf 1144046255204073550) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10134659219) (lf 3162439) (lf 7674566191972782178324) (lf 10134659219)) (node (lf 12148170899) (lf 1035953267547095140) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 1144052855495180334) (lf 132505178579145) (lf 132505178579145)) (node (lf 9224444023323630321834) (lf 1022418279878557708) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805797013) (lf 3285391) (lf 101165404979226) (lf 10805797013)) (node (lf 1515577) (lf 112162400469046) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 8412553067204515938358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 1022418281220735008) (lf 679987) (lf 679987)))) (node (node (node (lf 1597587) (lf 2056411) (lf 16845930564) (lf 1597587)) (node (lf 3825541157) (lf 837765197128482862) (lf 11140562982) (lf 3825541157)) (node (lf 14161584323) (lf 9371729710346070769708) (lf 14161584323) (lf 14161584323)) (node (lf 15101321433) (lf 8043744298613848326220) (lf 15101321433) (lf 15101321433))) (node (node (lf 9887652990688889487364) (lf 3391779) (lf 104463000387596) (lf 9887652990688889487364)) (node (lf 97318524510375) (lf 1008918475643289676) (lf 14496235580) (lf 97318524510375)) (node (lf 14698520779) (lf 8264952088618760306734) (lf 14698520779) (lf 14698520779)) (node (lf 108807751488355205487591464) (lf 9150621006130030886998) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 810731505810817156) (lf 3260753) (lf 7231952420594004721684) (lf 810731505810817156)) (node (lf 33538661720085) (lf 138553901228134) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 8855274923874838855732) (lf 6107619411) (lf 6107619411)) (node (lf 16980484269) (lf 1022418280012775438) (lf 16980484269) (lf 16980484269))) (node (node (lf 1297089471455625232) (lf 3449251) (lf 7305739403486046912544) (lf 1297089471455625232)) (node (lf 12416639129) (lf 125356808634426) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509769) (lf 138550679552054) (lf 123709622509769) (lf 123709622509769)) (node (lf 1728691) (lf 124805576097828) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1171591) (lf 9408965512754617893054) (lf 14496325720) (lf 1171591)) (node (lf 1400875) (lf 98965106835508) (lf 101166881374256) (lf 1400875)) (node (lf 8412634141899923931268) (lf 9371765739143089799212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 1135032464113958988) (lf 1892579) (lf 1892579))) (node (node (lf 79174434898054) (lf 3522863) (lf 6493974567954688507918) (lf 79174434898054)) (node (lf 1450033) (lf 126452897726542) (lf 108864805060676) (lf 1450033)) (node (lf 114912724082829) (lf 8412553062806469427246) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 1135039062123348058) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2214797335) (lf 3277145) (lf 114359142055956) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 123156845821996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063285182484) (lf 138550545334324) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 17114718439) (lf 1022421578950361108) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013854883) (lf 136348368306183) (lf 108862389141536) (lf 12013854883)) (node (lf 34638576050203) (lf 14362001486) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 9371972910223507357750) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523817079) (lf 1022431475763118118) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1187975) (lf 3178765) (lf 7969669056758351577100) (lf 1187975)) (node (lf 1417261) (lf 100064484245558) (lf 118759067680816) (lf 1417261)) (node (lf 1035945575462789254) (lf 1116987273641574444) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9003056068993060733092) (lf 1008926169741606990) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10805715087) (lf 3309881) (lf 999877188910546958) (lf 10805715087)) (node (lf 16174686381) (lf 1080983766262743130) (lf 16174686381) (lf 16174686381)) (node (lf 43435743043599) (lf 1135024765519183918) (lf 43435743043599) (lf 43435743043599)) (node (lf 614443) (lf 1135043460841013348) (lf 614443) (lf 614443))) (node (node (lf 12416458905) (lf 3375461) (lf 936831191234347030) (lf 12416458905)) (node (lf 101717107957911) (lf 16912859182) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 9371954894725486215220) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057660081) (lf 1022439171270885398) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 125905692598437) (lf 14630838362) (lf 7231952429390097743908) (lf 125905692598437)) (node (lf 173726931255340) (lf 125358956118106) (lf 173726931255340) (lf 173726931255340)) (node (lf 2072781) (lf 1080966172667134010) (lf 2072781) (lf 2072781)) (node (lf 17114783927) (lf 16845766704) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1138821) (lf 1121531563521933528) (lf 1859644) (lf 1138821)) (node (lf 127005338427555) (lf 837764097616855084) (lf 118758262374436) (lf 127005338427555)) (node (lf 12416589985) (lf 136355548954736) (lf 12416589985) (lf 12416589985)) (node (lf 1144037465621479638) (lf 9150611983537613340730) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 9597722763) (lf 3293463) (lf 8560081960708442816524) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 981886982274367546) (lf 999903577189630012) (lf 8707655931444491223180)) (node (lf 14564335817) (lf 9150620983040286703660) (lf 14564335817) (lf 14564335817)) (node (lf 62129454243941) (lf 8265123247394833252438) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111059) (lf 3342663) (lf 738671706776043540) (lf 10403111059)) (node (lf 12550824099) (lf 1080989263955099748) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 8264961099116549947444) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194605) (lf 1022431474018287628) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269909) (lf 3457393) (lf 114359544709146) (lf 1269909)) (node (lf 66524279136297) (lf 123157516910646) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061472918) (lf 8043699250522946633782) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007267) (lf 1022424878290599968) (lf 2007267) (lf 2007267)))) (node (node (node (lf 172037) (lf 69826438225983) (lf 1130525565549002822) (lf 172037)) (node (lf 7046897705) (lf 1035923580867362862) (lf 7969876236634862157862) (lf 7046897705)) (node (lf 1613893) (lf 8043591158634331406380) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 9371909871923351961676) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11610988683) (lf 3260709) (lf 114358605185036) (lf 11610988683)) (node (lf 97318524477583) (lf 1080976069681348684) (lf 107764890763326) (lf 97318524477583)) (node (lf 981896882577490058) (lf 6863008546213539004462) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 128108608659657) (lf 1144052858179534934) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 84023517546404981246148614) (lf 3391829) (lf 101165002326036) (lf 84023517546404981246148614)) (node (lf 93091568007182266614972436) (lf 1144046255204073479) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569923) (lf 918833285265195060) (lf 14698569923) (lf 14698569923)) (node (lf 8523751535) (lf 1022439170734014478) (lf 8523751535) (lf 8523751535))) (node (node (lf 1319057) (lf 3219847) (lf 101165807632416) (lf 1319057)) (node (lf 12416622761) (lf 16912957498) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930377) (lf 9371909859828724056118) (lf 136904298930377) (lf 136904298930377)) (node (lf 991349) (lf 1022431475628900388) (lf 991349) (lf 991349)))) (node (node (node (lf 139271) (lf 3260675) (lf 16846143582) (lf 139271)) (node (lf 3959808043) (lf 1008905281637974068) (lf 1044931877553012784) (lf 3959808043)) (node (lf 1630279) (lf 9150422824656682041388) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 1135033563625603148) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187857) (lf 3309873) (lf 7969714093854136991758) (lf 1187857)) (node (lf 11216124826914660876304) (lf 16912539726) (lf 122058944790596) (lf 11216124826914660876304)) (node (lf 114912724033677) (lf 8265060175009817395246) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 8486529217773582450784) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3825410069) (lf 3440987) (lf 6789122477532624715798) (lf 3825410069)) (node (lf 34638441930803) (lf 16912842796) (lf 34638441930803) (lf 34638441930803)) (node (lf 48934106587159) (lf 8855401024664405458996) (lf 48934106587159) (lf 48934106587159)) (node (lf 62129856913489) (lf 1022439171136667668) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 55528894308389) (lf 12080701492) (lf 122056528871456) (lf 55528894308389)) (node (lf 94905178124557991190806554) (lf 15435874382) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967070875) (lf 9372026953419035902006) (lf 14967070875) (lf 14967070875)) (node (lf 8523800679) (lf 15235072038) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1187973) (lf 3293453) (lf 6493974566855176880140) (lf 1187973)) (node (lf 33538393350181) (lf 1008906378532012037) (lf 882806686598266936) (lf 33538393350181)) (node (lf 5436416071) (lf 9150548925446248644652) (lf 5436416071) (lf 5436416071)) (node (lf 65427989127207) (lf 138553095569486) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11879456909) (lf 3473723) (lf 108861181181966) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 138553095938138) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1712209) (lf 1135026964542472238) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 1135043460975231078) (lf 2056429) (lf 2056429))) (node (node (lf 1269787) (lf 3506533) (lf 8191210135125922136086) (lf 1269787)) (node (lf 135802102669463) (lf 112162266251316) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 1135032462503346228) (lf 119311441748119) (lf 119311441748119)) (node (lf 8892402629997261095088) (lf 1022405086678351898) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8412490009117514285188) (lf 15301910628) (lf 101166076067876) (lf 8412490009117514285188)) (node (lf 69823216705583) (lf 16913219674) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034767) (lf 8043744288718243676218) (lf 53332690034767) (lf 53332690034767)) (node (lf 9372063017957162926262) (lf 1022425979412856888) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1138823) (lf 1121531562716496056) (lf 1022435875420307518) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1026915281966759980) (lf 8560081975002093977638) (lf 8486322021408760414342)) (node (lf 12752126112) (lf 139654620758136) (lf 12752126112) (lf 12752126112)) (node (lf 1843297) (lf 9372026955618059157562) (lf 1843297) (lf 1843297))) (node (node (lf 10403045515) (lf 3244315) (lf 101164465455116) (lf 10403045515)) (node (lf 1433647) (lf 1080966174076698682) (lf 999906875724562492) (lf 1433647)) (node (lf 1663051) (lf 9372026947921477763116) (lf 1663051) (lf 1663051)) (node (lf 62129454243881) (lf 9371927891819419615318) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161240211) (lf 3457357) (lf 7969732111551181389844) (lf 14161240211)) (node (lf 31339638579237) (lf 138553766739973) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898653840) (lf 1135007173735530548) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175177957) (lf 1044959917515800588) (lf 16175177957) (lf 16175177957))) (node (node (lf 1319053) (lf 3424627) (lf 8191093047033168429088) (lf 1319053)) (node (lf 94300641405253634983526424) (lf 136351656640566) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5973401673) (lf 8855355989767643299894) (lf 5973401673) (lf 5973401673)) (node (lf 2023651) (lf 1022439171941974048) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1220741) (lf 14093884496544365527102) (lf 16845946950) (lf 1220741)) (node (lf 15637749927) (lf 1116988373152940039) (lf 114360350015526) (lf 15637749927)) (node (lf 6778593349) (lf 9371756731943835041836) (lf 6778593349) (lf 6778593349)) (node (lf 15101206689) (lf 9150566957436944203852) (lf 15101206689) (lf 15101206689))) (node (node (lf 13758734477) (lf 3309863) (lf 5903624714399380570126) (lf 13758734477)) (node (lf 105015105904783) (lf 138552156414028) (lf 114361960628286) (lf 105015105904783)) (node (lf 44535388872717) (lf 8264961095818015064110) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 1135030266030194778) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 118209782145171) (lf 3359063) (lf 1044916484390223892) (lf 118209782145171)) (node (lf 99517816152213) (lf 139654889193479) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973368853) (lf 8855355988668131672116) (lf 5973368853) (lf 5973368853)) (node (lf 7449927759) (lf 1022399588717477908) (lf 7449927759) (lf 7449927759))) (node (node (lf 15100813457) (lf 3408255) (lf 936836688792485920) (lf 15100813457)) (node (lf 16711622809) (lf 119860458373196) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570648) (lf 1135026965079343158) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 958517) (lf 15235055652) (lf 958517) (lf 958517)))) (node (node (node (lf 335877) (lf 3547567) (lf 6124958620587021942796) (lf 335877)) (node (lf 11611234467) (lf 1035926879402246196) (lf 8560172052492199690288) (lf 11611234467)) (node (lf 98531217821732469624815622) (lf 8043699245025388494892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644037) (lf 9372026965513663807564) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 5435957263) (lf 3522869) (lf 7674593210272011567118) (lf 5435957263)) (node (lf 11879702697) (lf 1026938371845161046) (lf 122059079008326) (lf 11879702697)) (node (lf 15906480325) (lf 1135019267960963118) (lf 15906480325) (lf 15906480325)) (node (lf 893003) (lf 8855473106447699329120) (lf 893003) (lf 893003))) (node (node (lf 5973155865) (lf 3162463) (lf 87970996813846) (lf 5973155865)) (node (lf 31339772698647) (lf 102266258800686) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 8486484157588052852788) (lf 48934106488855) (lf 48934106488855)) (node (lf 111225344864161882050265136) (lf 16845537300) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 88255274414891845003001860) (lf 12482723847) (lf 91270471270436) (lf 88255274414891845003001860)) (node (lf 1126004372998078634) (lf 17046683726) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980386011) (lf 8412634134196832010298) (lf 16980386011) (lf 16980386011)) (node (lf 7986798647) (lf 138000520937520) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1253521) (lf 3244303) (lf 87970325725196) (lf 1253521)) (node (lf 59926672416781) (lf 1026920779524898870) (lf 7674701319752812838968) (lf 59926672416781)) (node (lf 5973286981) (lf 9150566939844758159404) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 138553498271822) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14027202705) (lf 3309885) (lf 127552879132686) (lf 14027202705)) (node (lf 3557187619) (lf 1026943869403299936) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192783) (lf 1135030263077404718) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056431) (lf 1022395190134030348) (lf 2056431) (lf 2056431))) (node (node (lf 1270064574753816586) (lf 3457383) (lf 8191291199919214952470) (lf 1270064574753816586)) (node (lf 135802505322647) (lf 123157382692916) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 1135033562014990388) (lf 135804250415303) (lf 135804250415303)) (node (lf 974965) (lf 1022425977399590938) (lf 974965) (lf 974965))) (node (node (lf 1368103) (lf 16107233392) (lf 972867685371576356) (lf 1368103)) (node (lf 17114325179) (lf 131956428636256) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701903) (lf 8265123232001670463546) (lf 69825498701903) (lf 69825498701903)) (node (lf 13872496543863466164312) (lf 1130525564609478712) (lf 13872496543863466164312) (lf 13872496543863466164312)))))) (node (node (node (node (node (lf 90119) (lf 136905775456473) (lf 114355853721660) (lf 90119)) (node (lf 88859811120682653817520134) (lf 2064391) (lf 104464611000356) (lf 88859811120682653817520134)) (node (lf 140200551866551) (lf 131956697071716) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913288357932668993614) (lf 9371927876426256826426) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 1646761) (lf 3227925) (lf 747674507984289804) (lf 1646761)) (node (lf 97318390292645) (lf 1116992771199516679) (lf 114361557975096) (lf 97318390292645)) (node (lf 13490512069) (lf 8855446056262632734764) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 1080990361923141710) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5570207763) (lf 3227973) (lf 84672327663636) (lf 5570207763)) (node (lf 12282405043) (lf 138553498591328) (lf 12282405043) (lf 12282405043)) (node (lf 101553901283135817486237712) (lf 1135033561612337198) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056395) (lf 1022407284762116108) (lf 2056395) (lf 2056395))) (node (node (lf 14698373275) (lf 3391851) (lf 87971265249306) (lf 14698373275)) (node (lf 9076626847213796245654) (lf 16912908340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 7527109351664846848054) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 1022407286104293408) (lf 974899) (lf 974899)))) (node (node (node (lf 1335435) (lf 1007675) (lf 1022431477776384068) (lf 1335435)) (node (lf 3825541159) (lf 1144008872278605868) (lf 855775192826740774) (lf 3825541159)) (node (lf 97322144410151951708749891) (lf 8264925065921484406828) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457315920) (lf 1117004865827618892) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7453250302387237781643) (lf 3277089) (lf 1044912086343712780) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 112155421147143) (lf 999913472794427452) (lf 91277957943850287122169894)) (node (lf 6107521091) (lf 6862999539014284247086) (lf 6107521091) (lf 6107521091)) (node (lf 66527500738601) (lf 8486529212276024311894) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10182836929063844724740) (lf 3490127) (lf 7674638249566820237332) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 1117019160351539302) (lf 33538930286629) (lf 33538930286629)) (node (lf 745555) (lf 8043618184630142189620) (lf 745555) (lf 745555)) (node (lf 15906676941) (lf 1022407284896333838) (lf 15906676941) (lf 15906676941))) (node (node (lf 1297089471455625232) (lf 3375481) (lf 7674638256163890004000) (lf 1297089471455625232)) (node (lf 101717107974297) (lf 117660227125306) (lf 101717107974297) (lf 101717107974297)) (node (lf 8120901705) (lf 1026920777310126134) (lf 8120901705) (lf 8120901705)) (node (lf 2056371) (lf 1022408385884373028) (lf 2056371) (lf 2056371)))) (node (node (node (lf 188423) (lf 1148555360443678910) (lf 15235416144) (lf 188423)) (node (lf 15637815465) (lf 837768495663366196) (lf 828759092486406192) (lf 15637815465)) (node (lf 125907840311491) (lf 8855256905078282829868) (lf 125907840311491) (lf 125907840311491)) (node (lf 811075) (lf 8486529206778466173004) (lf 811075) (lf 811075))) (node (node (lf 9961593089371192508422) (lf 3408175) (lf 82472901722126) (lf 9961593089371192508422)) (node (lf 8781505959783715651726) (lf 119855827861582) (lf 127556100358206) (lf 8781505959783715651726)) (node (lf 12249124496039062568972) (lf 7527109347266800336942) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835899561) (lf 1135032465053483098) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 963870385950048390) (lf 3178841) (lf 107762072190996) (lf 963870385950048390)) (node (lf 828761849185206420) (lf 102266124582956) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1531287650886631492) (lf 1008905279020580916) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 16175194343) (lf 1022413882368851988) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476967587) (lf 1105925) (lf 8191237162221244547104) (lf 11476967587)) (node (lf 33539064487963) (lf 136353133035596) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232909840411) (lf 9371954895824997842998) (lf 52232909840411) (lf 52232909840411)) (node (lf 16980549813) (lf 1130507971215212582) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 598041) (lf 3260681) (lf 7231790286609372577804) (lf 598041)) (node (lf 12550758563) (lf 138550545801268) (lf 8560226095687728234544) (lf 12550758563)) (node (lf 963880284776317062) (lf 9371864818334892130348) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041039229124) (lf 1117010363385823310) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5436088337) (lf 3522871) (lf 7674674275065304383502) (lf 5436088337)) (node (lf 11879686313) (lf 1026940570734198874) (lf 8560289168072744091736) (lf 11879686313)) (node (lf 44535523106831) (lf 1116988373153202222) (lf 44535523106831) (lf 44535523106831)) (node (lf 909355) (lf 1135033565236215908) (lf 909355) (lf 909355))) (node (node (lf 10805780629) (lf 3473761) (lf 96767089967126) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 125356003328046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 8486511179185817124916) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507191877809) (lf 1022425977131155478) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 125905692565667) (lf 1105998) (lf 96768029491236) (lf 125905692565667)) (node (lf 33539064504365) (lf 16913186902) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980385997) (lf 981886979388588090) (lf 16980385997) (lf 16980385997)) (node (lf 16712130743) (lf 11811971120) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 548875) (lf 136905641238713) (lf 124809468690492) (lf 548875)) (node (lf 127005338443943) (lf 783720902088310828) (lf 108862657576996) (lf 127005338443943)) (node (lf 12819308721) (lf 131956831289446) (lf 12819308721) (lf 12819308721)) (node (lf 140202699612375) (lf 1135030263882711098) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1812045835) (lf 3211543) (lf 7674638245168773726220) (lf 1812045835)) (node (lf 130304007577741) (lf 918836587491065914) (lf 882809985133166652) (lf 130304007577741)) (node (lf 14027399365) (lf 1135032461966475308) (lf 14027399365) (lf 14027399365)) (node (lf 9076843046387410583718) (lf 138555109081166) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403094675) (lf 3227975) (lf 7969714097152671875092) (lf 10403094675)) (node (lf 12550856883) (lf 1035953267681312868) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353741) (lf 6863008549512073887796) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941613) (lf 124803965485068) (lf 1941613) (lf 1941613))) (node (node (lf 10805797005) (lf 3375473) (lf 10335256602) (lf 10805797005)) (node (lf 31339772813353) (lf 12214452278) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191327264458147414166) (lf 8855274924974350483510) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395718072385586) (lf 87967574491168) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597603) (lf 2056379) (lf 1022431477910601798) (lf 1597603)) (node (lf 7046766629) (lf 918829990421299246) (lf 7674701309857208188966) (lf 7046766629)) (node (lf 13624729795) (lf 6715425585324827770924) (lf 13624729795) (lf 13624729795)) (node (lf 15101321425) (lf 8265105227498765598796) (lf 15101321425) (lf 15101321425))) (node (node (lf 9887797105876965343236) (lf 3506467) (lf 7674728317161321299980) (lf 9887797105876965343236)) (node (lf 105015240155307) (lf 1008918475777507404) (lf 1044957166320730172) (lf 105015240155307)) (node (lf 13758980235) (lf 8855247898978539700270) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205353373736) (lf 1135033564296691798) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1237015) (lf 3293521) (lf 7674674278363839266836) (lf 1237015)) (node (lf 64325524299797) (lf 138553901244518) (lf 64325524299797) (lf 64325524299797)) (node (lf 14698602707) (lf 9150422829054728552500) (lf 14698602707) (lf 14698602707)) (node (lf 15906480301) (lf 1022425976594284558) (lf 15906480301) (lf 15906480301))) (node (node (lf 1297089471455625232) (lf 3473785) (lf 7674674284960909033504) (lf 1297089471455625232)) (node (lf 16711622839) (lf 126456320278586) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 1144014369366589494) (lf 136904298930391) (lf 136904298930391)) (node (lf 9224480056518695862450) (lf 137999715631140) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1237127) (lf 3162371) (lf 15235481688) (lf 1237127)) (node (lf 3154485291) (lf 963869285364187188) (lf 882802288551755824) (lf 3154485291)) (node (lf 1026930679425286276) (lf 7527109346167288709164) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859779) (lf 9371972922318135263308) (lf 1859779) (lf 1859779))) (node (node (lf 783705509597364358) (lf 3211569) (lf 6789122473134578204686) (lf 783705509597364358)) (node (lf 62125695688749) (lf 136348368306254) (lf 8560226106682844512324) (lf 62125695688749)) (node (lf 13758980293) (lf 1135009372356165678) (lf 13758980293) (lf 13758980293)) (node (lf 9150666052579048063144) (lf 9372026973210245202010) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3825410071) (lf 3342681) (lf 8560289130689348747284) (lf 3825410071)) (node (lf 1098977826827436180) (lf 125355869110316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1531287650483863572) (lf 1144013269854961716) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 16040911023) (lf 1022425976996937748) (lf 16040911023) (lf 16040911023))) (node (node (lf 8338730055520019054755) (lf 11543814188) (lf 8191291205416773091360) (lf 8338730055520019054755)) (node (lf 94905178124558541550665770) (lf 14630469710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825607806998102042) (lf 9150620988537844842550) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147495) (lf 1022435873809694758) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1253511) (lf 3195149) (lf 82472767504396) (lf 1253511)) (node (lf 33538124898341) (lf 100064618463286) (lf 122057602613296) (lf 33538124898341)) (node (lf 1035945575395639430) (lf 138550008463404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074083391570215076) (lf 1026940568519524430) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879456911) (lf 3359035) (lf 9529950222) (lf 11879456911)) (node (lf 132503030833297) (lf 1080983764853276679) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232104501263) (lf 8265123225404600696878) (lf 52232104501263) (lf 52232104501263)) (node (lf 109412288176133264657432618) (lf 9372063007504822370404) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563942553) (lf 3391845) (lf 972859988790181910) (lf 14563942553)) (node (lf 105015777091751) (lf 139649654702126) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 8486529193584326639668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132506789224625) (lf 1130525562327777302) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 125906229469349) (lf 15033171973) (lf 7674674287159932289060) (lf 125906229469349)) (node (lf 1564735) (lf 126458467762266) (lf 1564735) (lf 1564735)) (node (lf 138553499271372) (lf 1116994970222968890) (lf 138553499271372) (lf 138553499271372)) (node (lf 16577781975) (lf 124806918275128) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1204357) (lf 1121531563521933496) (lf 1007676) (lf 1204357)) (node (lf 127005875364007) (lf 918828890909671468) (lf 122056797306916) (lf 127005875364007)) (node (lf 104465954111648) (lf 16913399920) (lf 104465954111648) (lf 104465954111648)) (node (lf 139653010940122) (lf 1135032462905999418) (lf 139653010940122) (lf 139653010940122))) (node (node (lf 10403029131) (lf 3326231) (lf 96766418878476) (lf 10403029131)) (node (lf 1062946280693907596) (lf 1026922978548154426) (lf 1044939574134423612) (lf 1062946280693907596)) (node (lf 15638077641) (lf 1135033561478119468) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 8412697199984778100822) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013723795) (lf 3375437) (lf 7010501419716539875348) (lf 12013723795)) (node (lf 12550824083) (lf 1117018060839911524) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898653896) (lf 8412535051706494795828) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7315693645) (lf 1022435872064864268) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269901) (lf 3482023) (lf 118757591285786) (lf 1269901)) (node (lf 66524279136281) (lf 125356540198966) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 8265060179407863906358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 1022425977802244128) (lf 2007251) (lf 2007251)))) (node (node (node (lf 303109) (lf 14093884496544902529118) (lf 1044959921408114758) (lf 303109)) (node (lf 11342766245) (lf 1080959577006932014) (lf 7969885243834116915238) (lf 11342766245)) (node (lf 5167947843) (lf 8264952087519248678956) (lf 5167947843) (lf 5167947843)) (node (lf 123710025113761) (lf 8265123241897275113548) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13758472331) (lf 3309861) (lf 118756651761676) (lf 13758472331)) (node (lf 131403519221927) (lf 1080976069815566412) (lf 7969885257028256448574) (lf 131403519221927)) (node (lf 1679437) (lf 7527091332868290822190) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 8412724223781565628506) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10256777044238889312262) (lf 3424597) (lf 855765297222090772) (lf 10256777044238889312262)) (node (lf 93091568025196665124454420) (lf 138555109204088) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569875) (lf 8043699249423435006004) (lf 14698569875) (lf 14698569875)) (node (lf 7584211023) (lf 1044959917650018318) (lf 7584211023) (lf 7584211023))) (node (node (lf 15100813457) (lf 3416479) (lf 855771894291857440) (lf 15100813457)) (node (lf 12416622745) (lf 139650460008506) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930329) (lf 8265123229802647207990) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131061) (lf 1022435873675477028) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 204807) (lf 3293443) (lf 15571116136) (lf 204807)) (node (lf 3959775267) (lf 1026919680013271092) (lf 11811651632) (lf 3959775267)) (node (lf 56630687948871) (lf 1135009372221947948) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 9371981929517390020684) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1140973581) (lf 3375413) (lf 8191075022739054264334) (lf 1140973581)) (node (lf 11879702701) (lf 139646903238734) (lf 8560226107782356140102) (lf 11879702701)) (node (lf 15906513101) (lf 8412634127599762243630) (lf 15906513101) (lf 15906513101)) (node (lf 9150666052578913616040) (lf 8855464099248444571744) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5972893717) (lf 3473755) (lf 7674566193072293806102) (lf 5972893717)) (node (lf 34638441930791) (lf 139649520484396) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 1135024765921837108) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129454063665) (lf 1130525562193559572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 55528894341157) (lf 12214902838) (lf 127554087092256) (lf 55528894341157)) (node (lf 105015911276715) (lf 16107044942) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569883) (lf 9372062982216054931510) (lf 14698569883) (lf 14698569883)) (node (lf 8523800663) (lf 16845684774) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1253509) (lf 3326221) (lf 720652910220017676) (lf 1253509)) (node (lf 26941055082509) (lf 1008906381015384118) (lf 936849882932019256) (lf 26941055082509)) (node (lf 5973286983) (lf 1135024765384966188) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 1144034160575987790) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940557) (lf 3506491) (lf 114358739402766) (lf 14026940557)) (node (lf 1466419) (lf 1144034161046044762) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 9371927869829187059758) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941707) (lf 1144052859253276774) (lf 1941707) (lf 1941707))) (node (node (lf 50031738707987) (lf 3359079) (lf 104463671476246) (lf 50031738707987)) (node (lf 105015642841239) (lf 12080234548) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881991) (lf 9371972909123995729972) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919390896) (lf 1022407285701640218) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8412526037914533249156) (lf 15301927012) (lf 855774093315112996) (lf 8412526037914533249156)) (node (lf 69823216672815) (lf 139652607492186) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 8855401027962940342330) (lf 69825498701915) (lf 69825498701915)) (node (lf 2039929) (lf 1022431476971077688) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1204359) (lf 1121530463204868280) (lf 999903577525436478) (lf 1204359)) (node (lf 8486322024707362447494) (lf 1080958477495304236) (lf 96768163708966) (lf 8486322024707362447494)) (node (lf 104465954111648) (lf 17047715966) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690018385) (lf 1135043458022441018) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11476787339) (lf 3277083) (lf 855760899175579660) (lf 11476787339)) (node (lf 34637904994343) (lf 1116994971095728186) (lf 1044942872669356092) (lf 34637904994343)) (node (lf 5302231115) (lf 1135043457082916908) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 8412724221582542372950) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 3490125) (lf 8191093040436098662420) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 138553767010404) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069898621072) (lf 9371765743541136310324) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16980517101) (lf 15234859020) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220749) (lf 3473779) (lf 90170691190816) (lf 1220749)) (node (lf 11511308765289750265880) (lf 16912924726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120901719) (lf 9150503894947532996662) (lf 8120901719) (lf 8120901719)) (node (lf 2023635) (lf 1130525562998865952) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1351813) (lf 115457101795695841518534718) (lf 1022435876628267088) (lf 1351813)) (node (lf 11879653541) (lf 1116988374160179246) (lf 8560262118987189125158) (lf 11879653541)) (node (lf 6778626117) (lf 6863008545114027376684) (lf 6778626117) (lf 6778626117)) (node (lf 123709622460577) (lf 9371927886321861476428) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7527046280383705464964) (lf 3375405) (lf 81373390077966) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 1144026463994478597) (lf 8191327250706466537534) (lf 105015105872015)) (node (lf 59928820162573) (lf 8412535048407959912494) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915945) (lf 9371954915616207143002) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 819738705199775878) (lf 3408215) (lf 9932603412) (lf 819738705199775878)) (node (lf 101716973625493) (lf 139654889267326) (lf 101716973625493) (lf 101716973625493)) (node (lf 5570600981) (lf 9150503893848021368884) (lf 5570600981) (lf 5570600981)) (node (lf 7449927727) (lf 1022401787740766228) (lf 7449927727) (lf 7449927727))) (node (node (lf 1335331) (lf 3441023) (lf 10737909792) (lf 1335331)) (node (lf 9150418326558640242840) (lf 123158993305676) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1117012018962432152) (lf 9371927874227233570870) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980582645) (lf 16845668388) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 204817) (lf 3383707) (lf 7674485122781442850828) (lf 204817)) (node (lf 12550774955) (lf 1080962875541815348) (lf 107763951239216) (lf 12550774955)) (node (lf 98531217821735768226848774) (lf 8265060173910305767468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705812644005) (lf 9372062994310682837068) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2214731789) (lf 3359031) (lf 91268994875406) (lf 2214731789)) (node (lf 132503030849705) (lf 1035945571099918422) (lf 127556637229126) (lf 132503030849705)) (node (lf 13758931085) (lf 9371864819434403758126) (lf 13758931085) (lf 13758931085)) (node (lf 892971) (lf 1135033564967780448) (lf 892971) (lf 892971))) (node (node (lf 10268893333) (lf 3318163) (lf 90170020102166) (lf 10268893333)) (node (lf 65424767508503) (lf 112161863598126) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232641470487) (lf 8855419039062914973748) (lf 52232641470487) (lf 52232641470487)) (node (lf 13577312605488510795824) (lf 1022405086409916438) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88255274414894044026257412) (lf 12483354682) (lf 6789194542823244169252) (lf 88255274414894044026257412)) (node (lf 1126004372998078618) (lf 119861129461846) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843419) (lf 8855355991966666555450) (lf 1843419) (lf 1843419)) (node (lf 7986667575) (lf 1022424879364341808) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1384593) (lf 3260687) (lf 6789140486433576091660) (lf 1384593)) (node (lf 33538124849165) (lf 1035927978779656246) (lf 104465953177656) (lf 33538124849165)) (node (lf 7047028805) (lf 1135026964408254508) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 1144037459110920270) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7674638256168252850316) (lf 3350935) (lf 5903633724897170210836) (lf 7674638256168252850316)) (node (lf 3557187603) (lf 1080987063388209157) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412305) (lf 9371954891426951331886) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958091) (lf 1022398488668962828) (lf 1958091) (lf 1958091))) (node (node (lf 12550627475) (lf 3539303) (lf 114359276273686) (lf 12550627475)) (node (lf 135801968320663) (lf 125356405981236) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 9150666023434607001652) (lf 119311441649815) (lf 119311441649815)) (node (lf 958563) (lf 1022431474957811738) (lf 958563) (lf 958563))) (node (node (lf 30239321546787) (lf 16644087928) (lf 999889283538452516) (lf 30239321546787)) (node (lf 12819292335) (lf 136354475212896) (lf 12819292335) (lf 12819292335)) (node (lf 52232909938767) (lf 8412697184591615311930) (lf 52232909938767) (lf 52232909938767)) (node (lf 13872496543863466164280) (lf 1044959920468590648) (lf 13872496543863466164280) (lf 13872496543863466164280)))))) (node (node (node (node (node (lf 155655) (lf 136905775456441) (lf 124808529051708) (lf 155655)) (node (lf 88859811120685952419553286) (lf 2064519) (lf 7674728330355460833316) (lf 88859811120685952419553286)) (node (lf 140200551866543) (lf 136354743648356) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195735) (lf 8412724206189379584058) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 7379454317793767374980) (lf 3277077) (lf 7969741114352389636108) (lf 7379454317793767374980)) (node (lf 97318390292621) (lf 138550680002614) (lf 118759604551736) (lf 97318390292621)) (node (lf 14027399367) (lf 1135030262943186988) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394310) (lf 138553900974158) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812127763) (lf 3260741) (lf 6789122476433113088020) (lf 1812127763)) (node (lf 12550840499) (lf 1144037459580928096) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298454544) (lf 9372026949020989390894) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056363) (lf 1022408384273760268) (lf 2056363) (lf 2056363))) (node (node (lf 120409073868947) (lf 3457387) (lf 90170288537626) (lf 120409073868947)) (node (lf 9076653869361651826838) (lf 139650057355316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068439) (lf 8043618185729653817398) (lf 135804653068439) (lf 135804653068439)) (node (lf 811091) (lf 1022408385615937568) (lf 811091) (lf 811091)))) (node (node (node (lf 1597579) (lf 2072827) (lf 1044959921273897028) (lf 1597579)) (node (lf 7046766631) (lf 810743599364210734) (lf 972868784883204134) (lf 7046766631)) (node (lf 13356277955) (lf 8855220876281263800364) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 138552155947084) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1155085) (lf 3326241) (lf 9395732492) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 112159246368844) (lf 13959299132) (lf 91277957943850287122169870)) (node (lf 6107521035) (lf 7527082325669036064814) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642281) (lf 1135032464785047638) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12147925139) (lf 3211601) (lf 96766955749396) (lf 12147925139)) (node (lf 33538930286613) (lf 1117019160485757030) (lf 33538930286613) (lf 33538930286613)) (node (lf 680003) (lf 8264979113515059462196) (lf 680003) (lf 680003)) (node (lf 15906676909) (lf 1022408384407977998) (lf 15906676909) (lf 15906676909))) (node (node (lf 158336117121048) (lf 3408249) (lf 7969786161343779700768) (lf 158336117121048)) (node (lf 136901614297269) (lf 119859250413626) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901657) (lf 1080963973643878454) (lf 8120901657) (lf 8120901657)) (node (lf 1859795) (lf 1022413883442593828) (lf 1859795) (lf 1859795)))) (node (node (node (lf 319495) (lf 1148555360443547838) (lf 1022439175700070488) (lf 319495)) (node (lf 15637881001) (lf 918833288956182580) (lf 7231952435987167510576) (lf 15637881001)) (node (lf 125907840344261) (lf 9150404810258172526636) (lf 125907840344261) (lf 125907840344261)) (node (lf 811043) (lf 8855464088253328293964) (lf 811043) (lf 811043))) (node (node (lf 96216999387275) (lf 3440943) (lf 84671925010446) (lf 96216999387275)) (node (lf 8781505959783715618958) (lf 123151745400837) (lf 7674737355146901635140) (lf 8781505959783715618958)) (node (lf 12249124497688531337228) (lf 837765193437495342) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136905372803273) (lf 9371972930014716657754) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1253401) (lf 3211609) (lf 108861583835156) (lf 1253401)) (node (lf 1098979476296319140) (lf 112161729380396) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531272257321074708) (lf 1080962874132250676) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17114734831) (lf 1022418280415428628) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013838499) (lf 98965106622469) (lf 107762877497376) (lf 12013838499)) (node (lf 34638576115755) (lf 16913104972) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844703002698) (lf 8486529194683838267446) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16443547829) (lf 1022424878693253158) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 598057) (lf 3293449) (lf 8191020978444014092300) (lf 598057)) (node (lf 12550758539) (lf 1144013270325116980) (lf 114361021104176) (lf 12550758539)) (node (lf 1035937878814244998) (lf 981879282807193644) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041039229092) (lf 138552827101262) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5436219409) (lf 3227961) (lf 101164599672846) (lf 5436219409)) (node (lf 132503030833321) (lf 1026940570868416602) (lf 122060286967896) (lf 132503030833321)) (node (lf 61029271347279) (lf 138550142681134) (lf 61029271347279) (lf 61029271347279)) (node (lf 811083) (lf 1135039062794436708) (lf 811083) (lf 811083))) (node (node (lf 12416393365) (lf 3490145) (lf 7674674279463350894614) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 131953073193006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 8855446060660679245876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856721) (lf 1022431474689376278) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 125906229436579) (lf 14362402902) (lf 828752495416639524) (lf 125906229436579)) (node (lf 1423171021246464044) (lf 139652339056726) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1843405) (lf 1008908577555464250) (lf 1843405) (lf 1843405)) (node (lf 17114783975) (lf 15235153968) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 286739) (lf 136905641107641) (lf 127558583386172) (lf 286739)) (node (lf 127005875314855) (lf 810742499852582956) (lf 8191291207615796346916) (lf 127005875314855)) (node (lf 12819308705) (lf 136354877866086) (lf 12819308705) (lf 12819308705)) (node (lf 1144037465621479638) (lf 9371954898024021098554) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1812062219) (lf 3227927) (lf 7969786150348663422988) (lf 1812062219)) (node (lf 792728653582860428) (lf 102263507501114) (lf 936853181466918972) (lf 792728653582860428)) (node (lf 14564270277) (lf 9371972904725949218860) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 1144050653250650190) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 3260743) (lf 8191075026037589147668) (lf 12013707411)) (node (lf 12282388643) (lf 1080989263820882020) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579089) (lf 7527091336166825705524) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194661) (lf 1022421578413490188) (lf 7584194661) (lf 7584194661))) (node (node (lf 1319067) (lf 3408241) (lf 104463939911706) (lf 1319067)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 1135009372893036598) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 124805307662368) (lf 2023669) (lf 2023669)))) (node (node (node (lf 7158066364012550996100) (lf 139105000128748) (lf 1022435875957178438) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 95666571952174) (lf 8191210143922015158310) (lf 3825606697)) (node (lf 14161600707) (lf 6862999537914772619308) (lf 14161600707) (lf 14161600707)) (node (lf 15101321377) (lf 8855401037858544992332) (lf 15101321377) (lf 15101321377))) (node (node (lf 81000834017446539126980612) (lf 3195173) (lf 8560172032700990390284) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 1026932874152804428) (lf 14898937916) (lf 97318524510351)) (node (lf 14698504387) (lf 1135006073821233198) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404901) (lf 1135039061854912598) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10256632912558071889926) (lf 3342673) (lf 7969822183543728963604) (lf 10256632912558071889926)) (node (lf 93091568025198314593337380) (lf 138554572316784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 1135009372758818868) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 1022431474152505358) (lf 1957999) (lf 1957999))) (node (node (lf 1319065) (lf 3506553) (lf 7969822190140798730272) (lf 1319065)) (node (lf 136901614297257) (lf 131953878499386) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043081) (lf 8486466144289054965814) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007157) (lf 1022424878559035428) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1368199) (lf 3195139) (lf 1044959923018727518) (lf 1368199)) (node (lf 3020251171) (lf 981883683739484212) (lf 972874282441343024) (lf 3020251171)) (node (lf 1026932878448541828) (lf 8043618180232095678508) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859747) (lf 8855473095452583051340) (lf 1859747) (lf 1859747))) (node (node (lf 95667176464518) (lf 3244337) (lf 720654009731645454) (lf 95667176464518)) (node (lf 11215841098488869093392) (lf 136348502523982) (lf 114362363281476) (lf 11215841098488869093392)) (node (lf 13758980237) (lf 7896125293534955274286) (lf 13758980237) (lf 13758980237)) (node (lf 8855486620552901755048) (lf 9372063002007264231514) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5972893719) (lf 3359067) (lf 122055723565076) (lf 5972893719)) (node (lf 1098979476296204436) (lf 131952938975276) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1531287650886516756) (lf 8265105214304626065460) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 17114718383) (lf 1022431474555158548) (lf 17114718383) (lf 17114718383))) (node (node (lf 1351717) (lf 11678048302) (lf 114359947362336) (lf 1351717)) (node (lf 94905178124558541550600218) (lf 15033172046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070931) (lf 9371981917422762115126) (lf 14967070931) (lf 14967070931)) (node (lf 8121147479) (lf 1130525563401519142) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1384583) (lf 3244301) (lf 84671790792716) (lf 1384583)) (node (lf 24741897609229) (lf 963870384875814966) (lf 127555160834096) (lf 24741897609229)) (node (lf 1646665) (lf 1144008871808450604) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1080983764853276750) (lf 1892455) (lf 1892455))) (node (node (lf 14026940559) (lf 3391803) (lf 104463134605326) (lf 14026940559)) (node (lf 16174686377) (lf 1117012563281772634) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465414) (lf 8855419035764380090414) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958125) (lf 1144052859119059044) (lf 1958125) (lf 1958125))) (node (node (lf 14564139161) (lf 3424613) (lf 10066821142) (lf 14564139161)) (node (lf 105015777091735) (lf 100067638165556) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110882003) (lf 8855464075059188760628) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919587536) (lf 1044959918186889238) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 125906229502117) (lf 15033475168) (lf 7969822192339821985828) (lf 125906229502117)) (node (lf 34638576148527) (lf 131956025983066) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 138550947987514) (lf 1826911) (lf 1826911)) (node (lf 16577781943) (lf 1022421581366280248) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1335429) (lf 1121531563521802424) (lf 2056252) (lf 1335429)) (node (lf 6715398561535624495238) (lf 981879285692973100) (lf 127554355527716) (lf 6715398561535624495238)) (node (lf 12752191664) (lf 139654083887216) (lf 12752191664) (lf 12752191664)) (node (lf 139653010940118) (lf 9371972912422530613306) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 11476770955) (lf 3162395) (lf 7231952416195958210572) (lf 11476770955)) (node (lf 1062944631225090188) (lf 1026922978682372154) (lf 12751192124) (lf 1062944631225090188)) (node (lf 15638143177) (lf 9371981911925203976236) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498697) (lf 8855419057754612645974) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161207443) (lf 3391821) (lf 7231862348601457147924) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 1117018059967332359) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229187940496) (lf 8486322028001467220020) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7315693613) (lf 1022439170599796748) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805747853) (lf 3359091) (lf 122056126218266) (lf 10805747853)) (node (lf 66524279119897) (lf 126456051843126) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777753) (lf 8412634131997808754742) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 1022431475360464928) (lf 2007219) (lf 2007219)))) (node (node (node (lf 565253) (lf 14093884496544902529086) (lf 13288366150) (lf 565253)) (node (lf 11879653543) (lf 1080959577141149742) (lf 108862791794726) (lf 11879653543)) (node (lf 55530505150531) (lf 9150395803058917769260) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101272273) (lf 8412697194487219961932) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552835723) (lf 3227943) (lf 122055186694156) (lf 112711552835723)) (node (lf 105015240155279) (lf 1117004866700378188) (lf 108864402407486) (lf 105015240155279)) (node (lf 44535388921869) (lf 819750794927980590) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404873) (lf 8486511200076538052698) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118207768879251) (lf 3473749) (lf 936830091722719252) (lf 118207768879251)) (node (lf 101716973740197) (lf 1144050653720461432) (lf 101716973740197) (lf 101716973740197)) (node (lf 981902380672499858) (lf 8265060178308352278580) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584210991) (lf 15234875406) (lf 7584210991) (lf 7584210991))) (node (node (lf 1843361) (lf 3359103) (lf 882793492458733600) (lf 1843361)) (node (lf 16711622837) (lf 13690847308) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454570696) (lf 8412697182392592056374) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 958565) (lf 1022439172210409508) (lf 958565) (lf 958565)))) (node (node (node (lf 335879) (lf 3416479) (lf 16846225512) (lf 335879)) (node (lf 3959775243) (lf 1026919677798285319) (lf 104465416306736) (lf 3959775243)) (node (lf 98530627489893313900199942) (lf 9371783753541599313964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 9150666036628746534988) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214731791) (lf 3424565) (lf 87970459942926) (lf 2214731791)) (node (lf 97318524526737) (lf 139647037456462) (lf 114362497499206) (lf 97318524526737)) (node (lf 14027432077) (lf 8486421103894734667822) (lf 14027432077) (lf 14027432077)) (node (lf 909421) (lf 1135032465456136288) (lf 909421) (lf 909421))) (node (node (lf 3825475609) (lf 3490139) (lf 7969714098252183502870) (lf 3825475609)) (node (lf 34638441930775) (lf 98967723868206) (lf 34638441930775) (lf 34638441930775)) (node (lf 65427317923927) (lf 8265123228703135580212) (lf 65427317923927) (lf 65427317923927)) (node (lf 13577312605488510992464) (lf 1044959918052671508) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88253503491431971867082756) (lf 12214919222) (lf 7674593222366639472676) (lf 88253503491431971867082756)) (node (lf 105015911276699) (lf 16643981390) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 1144052856032051254) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800631) (lf 1022418282294476848) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1384581) (lf 3162383) (lf 7674566187574735667212) (lf 1384581)) (node (lf 33538393350157) (lf 1008906378532012039) (lf 972878680487854136) (lf 33538393350157)) (node (lf 7047028807) (lf 8265123224305089069100) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 1026943867054456910) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879587985) (lf 3522875) (lf 118756785979406) (lf 11879587985)) (node (lf 3691421747) (lf 1026943869269082208) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 8412724199592309817390) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941675) (lf 1135043461646319728) (lf 1941675) (lf 1941675))) (node (node (lf 50031738707979) (lf 3408231) (lf 7969885235038023893014) (lf 50031738707979)) (node (lf 100617327796375) (lf 117659824472116) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653084887) (lf 8855473082258443518004) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367650955440) (lf 1022408385213284378) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8412526040113556504708) (lf 15436144742) (lf 882795691481989156) (lf 8412526040113556504708)) (node (lf 12819325111) (lf 125359358771296) (lf 12819325111) (lf 12819325111)) (node (lf 53332690001999) (lf 9150548933142830039098) (lf 53332690001999) (lf 53332690001999)) (node (lf 66528440295481) (lf 1022435875017654328) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1335431) (lf 2056315) (lf 15235268670) (lf 1335431)) (node (lf 1384489) (lf 1116987274514333740) (lf 7674674288259443916838) (lf 1384489)) (node (lf 12349472928) (lf 6715398563727063498796) (lf 12349472928) (lf 12349472928)) (node (lf 53332690018337) (lf 1144052856300486714) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13624270987) (lf 3178785) (lf 882782497342455820) (lf 13624270987)) (node (lf 26941189316623) (lf 138550948438074) (lf 13153894460) (lf 26941189316623)) (node (lf 6107537483) (lf 9372062976718496792620) (lf 6107537483) (lf 6107537483)) (node (lf 62129454227529) (lf 8855446079352376918102) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1220629) (lf 3408207) (lf 8560027921910960783380) (lf 1220629)) (node (lf 33538661834789) (lf 138553767026788) (lf 33538661834789) (lf 33538661834789)) (node (lf 8855446076609772716176) (lf 7527109350565335220276) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177933) (lf 1022398488803180558) (lf 16175177933) (lf 16175177933))) (node (node (lf 87971266199692) (lf 3506547) (lf 7674593220167616217120) (lf 87971266199692)) (node (lf 11511308765289616048152) (lf 139650191573046) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769431) (lf 1135019268497834038) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023603) (lf 1044959918857977888) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1613957) (lf 140204310257855) (lf 1022439175163199568) (lf 1613957)) (node (lf 12416524453) (lf 138550143131694) (lf 118758396592166) (lf 12416524453)) (node (lf 97926681079912863791333380) (lf 7527091331768779194412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 8486511192379956658252) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1171471) (lf 3440941) (lf 6124994650483552600078) (lf 1171471)) (node (lf 7010555477762724118670) (lf 1144026464464650316) (lf 8560262132181328658494) (lf 7010555477762724118670)) (node (lf 12249124497688531386436) (lf 9150404811357684154414) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905372803301) (lf 8486529214475047567450) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 963853893275631750) (lf 3424599) (lf 8191210134026410508308) (lf 963853893275631750)) (node (lf 134702591025317) (lf 95669054717996) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973254165) (lf 1135019268363616308) (lf 5973254165) (lf 5973254165)) (node (lf 8523735119) (lf 1022405086275698708) (lf 8523735119) (lf 8523735119))) (node (node (lf 2617548835) (lf 3473791) (lf 104464342564896) (lf 2617548835)) (node (lf 1531963) (lf 125358016593996) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843141784) (lf 8412724203990356328502) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114405) (lf 1022413883576811558) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 335889) (lf 3178761) (lf 78074720927756) (lf 335889)) (node (lf 11611234443) (lf 1116991672560844852) (lf 7674737344151785357360) (lf 11611234443)) (node (lf 118210990497987) (lf 8855355984270085161004) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108474179749) (lf 1144052857508446284) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288473613) (lf 3408183) (lf 7674638246268285353998) (lf 3288473613)) (node (lf 11879702673) (lf 1080981567373705302) (lf 118761215164496) (lf 11879702673)) (node (lf 15906480269) (lf 1008901980485697582) (lf 15906480269) (lf 15906480269)) (node (lf 909411) (lf 9371981940512506298464) (lf 909411) (lf 909411))) (node (node (lf 10805780631) (lf 3375457) (lf 7674593214670058078230) (lf 10805780631)) (node (lf 34638307581975) (lf 11677581358) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 1135026964945125428) (lf 47834326425623) (lf 47834326425623)) (node (lf 13577312604388730732592) (lf 1022407285433204758) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88255274414894044227608580) (lf 13691297868) (lf 7969786163542802956324) (lf 88255274414894044227608580)) (node (lf 1126004372998013082) (lf 123159664394326) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980336845) (lf 9150503897146556252218) (lf 16980336845) (lf 16980336845)) (node (lf 17114800375) (lf 1022435874480783408) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1646737) (lf 3326223) (lf 7969732107153134878732) (lf 1646737)) (node (lf 59927477723149) (lf 1035927978913873974) (lf 107764488110136) (lf 59927477723149)) (node (lf 5973352521) (lf 9371927868729675431980) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288167) (lf 1117018059967332430) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1543675923) (lf 3547567) (lf 6789077440436839301140) (lf 1543675923)) (node (lf 3959873587) (lf 1080987063388209159) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 9150611976940543574062) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958059) (lf 1022399588180606988) (lf 1958059) (lf 1958059))) (node (node (lf 14698111123) (lf 3228009) (lf 118757322850326) (lf 14698111123)) (node (lf 7010591510958326464662) (lf 126455917625396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1135039059573211188) (lf 135804250415255) (lf 135804250415255)) (node (lf 958547) (lf 1022435873004388378) (lf 958547) (lf 958547))) (node (node (lf 56628540137507) (lf 16644104312) (lf 1044925280483246116) (lf 56628540137507)) (node (lf 17114325175) (lf 16913268832) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451415) (lf 8855419042361449857082) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466033208) (lf 15235219512) (lf 13872496543863466033208) (lf 13872496543863466033208)))))))
set_option maxRecDepth 524288 in
private def p39503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40aa7e2d0571faa19d481d4e1584023f1254bced70f421e6437d879128622a5c35f87710ede199440a8667048603ec01f8087003e090c1db82eb03e12a5e76b86fb152e385412186c90ee13b5e3cc86fb0f221b1c3b78ec58926204a70ad43120022a5ca1886fb0eea1dc435a84f3105620a440f8707105a3bbc7628e15163a2c7c7728087076e1ce407a85130a1e35cc14a8ed71d02392c64681f90bea128c38c825107ca3eb49c082751fb5508e07c8086952f50c43cc8791102a1b243638a96a0032c7458f940e9eb7068420f4a97a002405c54b943907ca0c9c64694331eb52a5e37d882d152e2a54a119437010d50e63d286fb0f2235cc1a4803b163e021ca0794378eea03e420f54358366107aa19c70705d6107c0cb8294a8631e943cc8791285e1afc80b83bb102e40040b483491eb60c9c6b9542f8f321e44409942d82de2052a15c86d13662232a14c4330a89509e307905295cf2b9c5728086a84b24c42a45423952e2a54a075421915e2182a0ed41d10c5507e4a4941d934624a2a0dc2ed010d506638386fb26a2021c02582c89163268c458541781de021aa0ac9bf12f64fdaa09c16f010d50463008e66a81f0bc41778086a81b0b643a482c4a8170c5418993b291ef23dc47f8958a81320a43f3874b10894f9641283f112cd215e42b894ea7474f94422493f935624fa28dc51b1309260e37687572746260aa03c16f0486501607d8086a80723fc47b538591c625ee4ca897a906f20941f893848f0b208441b87850799500629585f10b8d4ffe13b875ca7fb115481c43db905a20bc3cb83daa7f706149ea538d8c864e329fcc7d30e7220d29fbc4550ced4fd607680caa7e71c7441753bb8922021a4c2c951130a4eea9f8c17927df227c44bc9b1112d4fb6452886590ca01a29f5c8a311cf268c47348eb92ba23aa9f4c52b0ad14f9e34086d0a7cb1e7c1ed53e38e6620d29f0c7490ee94f7e4c386eca7bb1d1c42153db8e920b029ecc7e9108512be41687ab06260c5425785d6a7af13dc3ae53d5905a09841fc83dea7a7098438553cf8e5a4f3a9e8c25d279f02ec14a53cd9372253a41dc82110754f2e39f883aa7931d1c42449678fae20e242cc85912cd4f1e08981448b771ccc3eb88348b6f49041ad91808b2716dc04185ba8b1b164c3ce858ca78b1d0441087d707ea20da9e1c8210fa61ce441b467b8c8619ea9e0c40910894efe11d82350ccd4ef6325864f04314eee2e387870dd94e062619381122a1e1c42ec85d13061bb29dcc6ed054a26144da88c492af21644ab53b7936a25429dac4b1095f12bc01753b3895a12a401753b1906a4ebe28d8950a75b1cac14853aba72626f29d4c64d0c9e00ba9d3c7d50c0620d248dc99512354e964db898c91871c4c9c8875911864e8e4dc898ca6a71cb49a953a18a4a171a9cfc733273b208441b539b8c921f0c3918666a733098416253978c921c9c9a948cb859a1d7242dc85b11954e564639393935625e29c8c24d059a0a929c7c6ff0df60f6a979d2f30dd94e3622a867aa71725ec4ca8940a6fb20f49be82a4a7131bb44aa8995130d4e1e05d8296a70b0bfc1e6538384a60bfc1e94835904220d29c0c5c709864dfe4a789b9122923264ca88c8a6fb23244ca89bea6f7085c3a6821aa6f3042c0955377809e085c3a6933ea6eb0e7403488e910cb262c432537386221eb408b8382a6e3109c233467d809e19f415a8218869f00f411a81c303e90d161a28797069d4dbe02782370562085a9b6c151020204940d3888326d726cc450536981ba068a9b3c111021e1eb202dc05f00b602340555365860e0f6a9b1c13d0fe204fa9b0c30507054bb63f792ec8aef15bc2bb87aca6bf00ec0b38086a6931a042459348a6bb192c341870aa6b7070c0f9535580a24d529acc04f04b2096c10c5357a6a61c2c4158188a38708dc11a8290a38347042398471238547068e4847923814d562168464a6a720b412e870aa693013c9a45351809e08e4043534f845e0e62255c2590e5a12ac385534d936623329a5c07f00fa01ac9a4c21b005a11a29a3c4870a394d16028848b010d47568ea8755239d4d0e20691a8a683103c2099256915f26cc457533b809e4cea99fc235009e070c10d533d85624ce299dc21b002e021a99cc04f046e0872000c00d000a0004034845710be242e4d8890aa66f20a43ef93358e9e10044225333904e1c8c3e1882ea6630ee41dd8086a65f1254043532d8f1a0f34995c99b135623c2994c07b0b714c9e48e86ed10b22622992c5230b32159a991c7e30b5e162a476c9b911d94c8641082ff0fae0f4c9828836a63f4c2431248579372257a28dc8571375145628a807f0a3514ce29985d6a13b4a3484e84bb251d4c76416825d07bd4c6e3958294a5ff19043dc871725fd4c66183834ca62f190438a843d0a9e0ca432c53158b321892989c6490cc94c4644789a310f54c3e3f887aca61b0edc1a4530b891e204a984c9b712bd4c1e0d781e9010d4c164dd9303936a23ba980c2f907994bfe0ea8658a5fb13d431252fb905a0f6a97cc5a307221ffa97bc8210e82093441b92f58dda26ec979c9b513094bc6186831304354bbe21384850f7e11324dbc9b9136d14d642c89c08a6714cc29a802ea5db192c3a682150d1d4bae3f5884a8d9b17dc24e845509dd1b2e36580850d99) (ReplayFast.packedGroup 6 0x94c1f783cca0570bac14c4ffb807600f47ed4fe1807600f498c497192e2265446c4fdb876e0d127eac96f135622fa7e7c8d5065d3ef646488f299f74cac3c64b2b8ca64152581c2211fa12bc667d806895a301a467d80b0952f00f401f920a930f0eb41fb8380930b10f490549798e8e21124a7c7450d1124864a789b912be189248fd37f097d207e3f185ad10251e863a482e10ee11c1e1d687e510291bee32486fa8e0b25e44d589208df71efc35f8664819b033401c803d0f421ad43488a97105620a440f87070df620b438284f30eda0a4c4c3850d0c822bc459c8a9f165628845818ad104a21f4c39c87170bea128c4c289b5123e25dc4dd84f10cf220f405f82a303f60b0c51f49878d6a19044158829103e20b455c871515e22ce454f8b2b1442127c12887390dda261c4ca895515a218049d04fad932a25c2382c0cd007200fc3d086b5152e20ac414881f0e0a1bec416877509c219045788b39153e2cac55c87d30e720bac1708715093e288451f825107e61bb44c38995137e20f43008ad09f3b22940d54f6d8e7219da431c9a310c601a2453c92f034a23f44534f558a0e3c66a0e80689daf01a4a1081d69d4705840434e7d85620862734c1ab282216a2730d03b1b76205a70ac945111726c44454dc38b6a021a6ddc16b205526664da89990f19367e0d28d7ba0ae223a441c9b3110521b6436934d05a533ee76e88609543228c0d64a4181fe04c2477c8ef0be217cc2fa8e6891df233c73e85fd1d45233e2ff86011cc51e8e73586031d251e6674d85f71ce9146e2fc85fb1cc103363d086b50d921a4454b8ed70df6370c3ba851b0f321e4440b86fb0e0e1e9440f8829105623bc5208c7d15421e8c06683fd119e0b0c10d802d0052119c30a8d7b12a3058c09e48cf85361e643c8881718fa20ac41487510fea03bc15e8087028e16c40b681630c2638547fd8fe11eda3e747e7822f01c60d6c168839d11ce233a066c7990f22205c37d87070f4a207c414882b11de290463e89511b3e03bc04381470b6205b40b48e1501de20ac41480cd0a2e183c0448093096a3f847ce8f551e32038c01980ad034633ce9b5886c92a331f46858cf319f634142fa87390fa620f44dd89b512a214942e384a319cd367e3cc8791102e2a8437d87070f4a207c414882b11de29046cf8fd51e720a7c7f54d9f98fa20ac41487a30f3208741bc8219005a18542338d7b9af6165470a4d7b905620a43d187990c2a119c2ca903317ca304422a8bd898fb16d4544c513010d2906320804d0096013c5798b3d165a0b0c1c286370e721f4c5208a89160a08042fa90530cf12a863cc8791102e4084477c3ed11de2a84043816d08392a861f680f90839146e37d8dc30eea3b5c28d83ad11de0fb438386fb15420b140779330954320a44168aa118fa387c6afc3f5199931f61f883ef1a152a86414882d1447363c7ed8dd691df0fb441487a50f3220b4026804f167a2a841c483f11511146e3d088110df6370c3ba86b50d921a4454b86511dae1c1c1db83bb075a146c4779331003e07d414848ef8df61dd438380f50529146e32881f90a3620b45508a231b3e299228dc65103f21904414881f0f461e6404385130a1e36ec2358c7d0a3604b46af88ef1b063f146bd4d5f992a3f146504c7d905620a46af88ef18fa32843008c6c91df367c4774d5f905620a46c18d5f0c02352a6ddc7a30f32509c096851b0bde162c70a451b871620a440f882d28621c5c4778d9f1b0635ec3e9851a9b3f0f940ea8fac91df20b469781d51f79146ea1982511052207c28d836511be23944da88ff11de270c1e683e51b061ce441e451b905620a440f8dbb1bae367c39c883d093e146aa1bc9b5130950ce17c82ff1a3550c662a8c95189232843eb82ff0e7220f41b289bd11c326ac4705427905620a43d18799284d50be3dc899b9356266c3c654278b223854a13494993462522a0cc89f10ef26c443b5415834a50464a490579346228a70ac82b10523a847688e910bfa3aca6e1c7a1152e3b5c3cc87911b86205c1dd8e149f8b1f4c39c85911f8a163a829d3ab10793f162f78453107a4eac33b4e158d921ad43cc8791102e3f1434886411056207c3d18e1505c65064043934507da013459685910e721f4c750905715c5385635a87990f22205c7e2882d075a1034a07933915422cb45208a8907e638527e2c829167a0eeca074dc38f421b246e18ed710522cf47e28ee320a620ac17880870b62183a9c5c7d90ace4e2c33b5053905220ac76890530be63a427e2c8291b8620ac76885ad1d6618ac82985fd1d21370e4158dc30b5a3a847e25057907a50545694fc58c56414a493c9271dbb26cc4364ea19d4217fca084ea19d32180c7394dc39056370c75d8af320ae17ec7394dc38f42204435a8ed71f8a3b74a1785b102c63a842ff87d30e7220b470682cb103e1e943cc82eb05c2321c67d825107e64df40fd8201070a370aa17cb05281d3f163d086b5105a17d43cc87a5103e20447e290579dae414c41588290c1e16c4a07503b82da40ae07b8086a0030fc47edc3f319813f162fa804d009e2a8459683850e721f4c5448ad307e2128c41e89bb136a25449d047a1952e3b5c3d087990df61e443b8876f102a50bc12180fb1fb6021c9a880510d123f145964fdb807a00fc82b8fbd0ca6)) (q (ReplayFast.packedGroup 6 0x254a9e0c02b02794e8e089813ca7431ecc9c8c5a30ff50b4e43088d305a54e2e2c6858b0a6204f29c3c7bf0d9d4e0e21e8654a70303b4067537d849a26029a1d2890ff24b9a990c42708d14c5e2ce87fa92ff127c4bf53018f7250ea7e2c8211f8940ae41193809edb0124a384ad180622b4273ec82126f936ee3dc9316813f012c04f42d785ae517a63ec643271529062888c7c91870b344614533905614ca332c6490cc926e63ec93f6936b20a49d149b387e24c82366c73b0d9924963218924826f04dca2549b18f3a50fa4d5c829278126a641293009347011452049a18c863db24cfc721205526760278e7c932f090c6dd4987861a261a4cac8232801264e39b939093171cb49c3498987de4e0a4b3c82112cd25fe41193a092eb103c9a143cf904a0f3a32ac6410ca9049601981248cef190c33b41dd806a07720ecc03503b1076e01a81da83af00d40eb443f806e10fa057c031015d02ae01880aa815b00c405640b1806202c2099c045026504c60228130826b011409a412f808a04ba061c0430185031602180c4840b011c1024203808e080a0efc03503bd081e023820688b3012422c445b8092116a22bc04908ad1176024845c9073208441c46798c8619e20e0c9b50381245e4da8916926726d4499496d936a25b2454c9b91151219e4dc886692d326e44ba493b937224ea46ec9b911b900464c58010920f262c48348b9931622e2459c98b116521c64c5887091a3262c468487d931621f2495c98b1255243e4c5890e90a3268c428490d934625fa482c9a3120922de4d188b6911f268c44748859346221247fc9a31219239647f88e491b723fc46d442592d210924a1c969128524e64b48938923b25a448e4981932a4f7a4b7c995132525764d589a891af26ac46b4935935624d2484c9ab12dd23f647e8908929b23f44a6492f91fa24ba489c8fd1225256e4ae898091f7257447d48d392ba234a45dc95d117522d64ae88b4909f26cc42749039366240a44cc9b3113121364d8884c920326c44ad478d93421e32456c99f0f1922ae4ce878c9153265c3c646ed93121bb2212c9010849070645581c090d322b40e0486791520702034c86900d12186433806890bf2184034485390be01a2008c8530021215642a801090a32144008484f909e0042a3bc43d0e2a1edc26280a7052e073c32c53cb90424f2a1e6c82507990f4e41283d287a320941e8483d904220f22e6c8230b99171e41185c68b93208c2e445cb9046172a32bc6410cad19663208658a8bb0144a2e545980965162a27c64d289d25460268950a86720a4a194979905225e29fac04b27e9253e325894ea7a31cb49e840cd904e0332a06c25928194f2641493c8a7e7209c9f953dd90524f729ecc82927b14d8e02693628cfb08dc33e5377846a4dda9bdc04f26f54efe32493bea6f300ec9bc537180a24dc29d6c25d27594f1e02693c6a74f1cfc9d35365905a4d929adc23526b54d2611d9348a66b20a499a4217809e085a10cc04f0431086e027821a88d30144234446d80a211b2233c05108cd1196028846488d7014423548479052211a422c829108921264148848908720a4421484b9052212a975c82925d50876027821c83e700f40f952f1809e4bc21f1c82d07c5175e41585d6839b193c0e644318c9a10c2068c04b01a11a3e325868e827f013409f4141809a05020a2c04d0289050e0268142819f012c06740c980960322065c04b019502f601c80bc825700ec095413d809a04f2333c6490ccd19ae324866a8d1b192c346468b8c961a2a344c64b0d111a1e325868683e300f40f841f9807a07e20fac03d03e907de01e81f6889700fc2254449807e1122227c03f089d113601f844c88a300fc22843dd905a0f721efc82d07bd0f8641683e08cd31924334466d8c9219b2417c827105d51860259460a88f00f4a2346fb8e361bea9dec04f27794bbe01f92eea8eb09dc1399082a8e7115496e484d909a0042a38c4731ea9027e064809d013e1c2aa37c59f22fd51b6234864d085e1eb2a35c70304ce09943d694698a5e14c40175467a37a4a9c31192aaa8cb1c0c38080a52751518e01580230965249639c86788a6b14d4492546181de5162a2fc25901de03d4161933f052551762168466a8b71e4c3cd8812a8b3027c06554218c960854a10545790462094701545597b2180c5f254538f7e1afc40954518e2e07541404ebb904620847684e7b9cf639ce028858c89e3127427a84f087631f4c3ea8eac875f0ec41d746658f7e4c2c332481d9ce62072682c7410e72341273dc7e30b1a163c21784669ce717ec2fa8e72903b39ec3008eba9037206c3c7881ca89714c4a25544f8912123c2184dc38b66370aa26c16302c2205aa25c5b10b210ebe1d78086a8931f9436483af102944268cd910f065246c285dd10b21761394884544780de007c0fa4389809a013c1c45445936e25aaa21c6430e7a1f6c1008678a883054c9ba543f8f2a15cc40b543da72a0a92a1dc64112d6235432b832f0d220e2c40a54398c965082a19c7df12f150c646c88c1932a2302a13d201227a0ca493c530184a64c02a10c6b50fc2253aa0ec2cb0549504635a87450ee14dae9b5929492472654491536b8ca64a329a6c5ff10694cae01d8039002a004c0cf85d30311415e2b887aca0a70c5c3d65033904a) (q (ReplayFast.packedGroup 6 0x589e08b81150f59589622b887f922621fab11c74d0581577e0b195deac431bbc37e84e0aa8b1b3caa286d4ac3f137c267870a914f03944538502ac3b0c4c13283e0ac3704941cc88eb111158660b0823906e20ef2b0bc88b025d1d9e0b580eb27751d863b387610e15585619e812aac271c6c36856118c6e1dd2b07c913112958363a5884aac17188c973560991fa21d2b03c0fb0a3d581607a851cac0704bc0078202ac030c9c5b94c738b46166463955ff810a01f428e55fd8d2610faafdd26d0c42499aafcc47710c557de3f7874d042a1a22afac6f50e120a42af9c4cb09b21c2a1c3c22b006a01140a6886486ff0e1c3cf837eabe3091c24b88110da957be0aa80ff0ab604caaf6c4d10a2d57ae4bd88aaab7303a4adc55e98cbe1132af3c1190f5957960e381f4abc718dc2dc48b58cba07d2032c06500c2019c0eb88b5111221ccaf0c125001202aaaefc57d027d57761b9836b0f59576e1bb87acabb3161423255d7801202b2aeac8b51111574e1ad81bf0409574621393210d621132ae5c08b2b95573e76e8878ab1f0494ac78130ab970314ae58878ab9b041c0bd8131111e226aae5cedd015921ae44b886aab93024c07480caab8f1ea43cd83848f0b2094ae2898111e626fc3c255c58f021e24ae1d39d260a0f32ae0c23d03e956fe0a595a9020e21ec4478130a77700fc9dd55bd88fe188c0728f54ab77197c22855b9812602f2adbc52d0b1d56d64ae87fcab671ec43e587fd135a26947d689b70caa1b5c9ce55b199f626a2ad7c7ff2b5b22a44d255ab81b2035c8d255a9811e0312865c0e501b6432aad3c47f208156961b78142ab4721844ad86acab4351a42c749a18fa64f0c9d589a0854f094c1535321890a4c82acfc95d137956760df81d6ab370a240f9559984ba5664abc530f905a0c3498755998f2e0f82acbc5230a9156560af8142ab2703ac0675591824a563e441888cab1b1d0441e558b8f8a0c1c41786f707c1562617b952eab0f08b44325585861a0fdc1ee558387f656061ee83df0f3e1bfc422557f8e2a555aabec49f0989545e3e58838880f101ca8b55638fca558a201c30d08065292057c0e10a12249c057557b822604faa4cc3a7293153d62cb94f4aac71f04ab155798e5620baab8c7bb2ae139f63a08e7caaef0c341fb92faaaeb125c36a557383aa1ee432b55718f6e35baab7c2f7133555b61fb956aa9330c14a4c556b875a10624dac3fb2a3626d441749ab8fd61d3c4d55569875a1ef440b55678f8a20baab2c30f0431558e1d38816aac30c141d38346aabf096414a555d84b21c2aaadc0dd016154660ea832e880b101418687eb2a31556629285c8aaaf10f432c555583de0d326a3cd3b09ea351a496c30728d64d92469c8d3125916de2db9288aaa716b4a9e5551908e21243cf938eaa9f1fb43d6554d8f8e4c4aa77c7bf29dd552e37385c6aa931f7c4235547812600baa87c74f2a1d55163f0868ea9c71efca7155438fc254e2a93c3f92a4d55061fc953f85aa106aa9ec7e32a7154ee3ef9538aa470bfca9155398f820edc40b553782ba04f2a9ac1ef0ccd54ce9d59442aa631fb43445385a70a0d8aa97c6430fb6266aa96c82d0fc61f041db830728d60d240c983e0aa570c1c1ee537d8e864df2a94c6910d11549e1309364aa4b02ec396825905aa0a529f6d3ed0345548e17b8d2aa61b1f0498655218e120a52a8fc1630285547611c821c936b1bbc37b89b4aa371e3c3cb9519a71e2112a8bc74f04c226d2a8ac07b0a3d544e1838348aa23057c09e550f8802212aa60c52329815436441885eaa1701ec2e0550984ba4bea78cc93512ba266c2a4831d0ffd141678c8504aa0f09749b254ef8fc253ba215c42b089154163f395038e96210aa80c3f9294953fe3dd899aa9fb0edc40a54fb91fe24a2a7cc9b70b8e1b8c41a54f788a6159aa7ac691102553ce0128316a9e31a442298686a9df1ac4a7054ed92ae1722a70c6870d1a1bbc3a693bf29c2085aa75c5970ff553a63a68686a9cf071c0f854e581de0b12a71c7e10d62204c40a85970772159c22986870d1a1bbc9bd94e18386199aa6fc42708c9537638a85990f6e148ca6dc43d0a8a12fca6cc91b126d535e3a587e70912535624b8686a9a71d2c3f3868f0d0e08ec36a54d18b661aec40954cf880250228e5d1cf2396139486b54cd8476085aa65c1cb042d53260899362a98f14fc8a754c5a76e171aa61c1b70c7d53062ce8566a97f12242458812a97b1feca5dc969134919963618664888f1c942239312a97326644dd54958e4652529fbc43d27ed52de04d80c8a96b1ef4a2f8497102d52ce08994b182c204f2a57c2470d9d52b63d886950ff952ae12e83e0a953234c43054a7844e218aa52c26125f5528e0ea9300a943026c06842d190c2234c168549f8d2a4e0e38a9382a7ef4fdc4bf549d93764edc4bf5343a6864ba2a4dc84f10f152663e08348a92f04cc4458852a92b1f0c98953878fc602042d8881b270e205aa49c09b27e9524604d80caa91f1d3ca46c7df1085522e16f82db010d265624f8994a9131004a43c74f1091521632a94838a8a520649c8972a8ff1fa499a46cd89ea1b32a3ec0ef019d51ee2d18624a8f308bc9ba5471847a07e2a2fc7bd1029512e12286cea87f1494a1dc4a30b8d500617482e5010d4fde2a293df926a) (ReplayFast.packedGroup 6 0x437402490f300a601641b890e700aa1f043e3837d21ee11b4245848521f60d0c878446d8f8e1f0402390dd009243cc1bb90f10cde43ec1a1c46d21b214fc1a190bc86fb058c2be820f891216f202ac04721ba01641b890e700a601248799379217a083c87b81630afa12242de92ef0f7e202c878834f00aa43ea107d379217a0124879853f21e212149bc90bd00a6012487992ef084e0df41bb405980a6012487980590afa43dc1078683217a272c87892ef084e0ddc3e3837d8cb60df487d49cb8d0642f402490f300b215f4486c53f21ed1a1607c85168d07083c02490f300b215f487b8053008e43749bc834306821f043e390d921ce0ddc878846d21f619be11d93e688db1fe43298b1686ef109c226420f809243cc02c857d21ee161487c8053008e4374230848b090e121499f90fb21ea43c486c861d0ca614fc85e937903321f1c31f8af880b30164041814280b3016487b804921e6011c86e934921f6083c0a0815d217a14fca6f90f0841f014c015810b217a0ddc1be87c7089a083a1bec053008e4374b0c90e70ff2298429f832921e24364331844c86ef012487992ef041f14fc8784059809243cc02390dd269243ec0298163091205042de810b0f824bbc40787bf217a43c4873834f00ab4364194865314ad014e02390dd009243cc79c8f3700a6058c2be84890b7a01540a0802b2c4e1a142344055809a0df41bb8371102a1a04a364053808e437402490f3009a3ce479b8059010a014c1be8377041e0154a3640539e6e3ce402490f300a6435c0af868300a6565486b40599e6e3ce402490f3008e437402990d708da057c02c90e706e219bc0a080292c4e1a1410d466f808e43741b8815f009243cc79c8f370d0511b60af83790d06050a02cc05321ae057c02390dd009243cc79c8f3700b201fc236866f0d071624b13813c8cdf05049a586852c4d11b61be837700aa1eb4217846480b30e2c02990d702be011c86e804921e63ce479b805906fa0ddc9b98055027d016602390dd009243cc79c8f3700b2086c01481cb00aa050202cd0f7008e437402490f3009a3ce479b86810d0a5b5487d96270ff205044e58461010d01562c185890f59014e02390dd009243cc79c8f3708da160c2c487ad2c4e0ddc0e5805304360204aed4053809243cc79b8f390b12160c3d6855121ee1a0c02390dd000e014c02a86812daa43ec02c87f921ce586418c8339217a06ae0d588a11106049202cc05300aa0164734446da1ee1a0c02390dd009243cc029805500ae11b433786810d0a5b5487d890d06a20dc487387f9073a239c550490d9e6e3ce4b138683008e437402490f300a6015402c805715b2439c3fc81410106057485e81ab0a7e228c878890d084e1aa4328844c95b30584b0c81410616045c3d6446da1ee011c86e804921e63ce479b932121e25b64236933f2692436433590fb0ca62b642ce8b1688db0df41bb87ad085e11b2b6cd6db26925b640b0881aadb70df41b88816adb305049a4802910365b5e11c821aadab1a0434288128d07011c86e804921e63ce479b861b0c46187c87a90f9090e57642c2935508d600ac016842f0d021a0c34287ad06ee0504040807b042e4d1c28b871f0ee20aacb5f55dba6c6576c09e537982ba4de2b69c1c303e15b4611b82450d195b3e18687ef07055b360fa834f04821a22132c31304ca4beaa66c68f299a1a1ab65c66d04824c4ab64c725088a19b2b63c72d052d58ee3d8963aad8b03e407d841aa147428c8fe827524a15b0e07980fb09c15b0607594b6ad7f1dac3b2870a895f1eac25745338e1209941338532a7930fec9e456bd8c7e06e40dd96b90d8e5aee3bb841310355ae699880870d92206ab5bc43d2ccd5ad61758770ad671f5c9ce56b1847e07e2b57c7450d6a1dbab19c1cf2c655ab638e9566ad5726943ff56a9ad52206c2d985b50ef3503c3bbc7790dde1ddab54c5130c621444998881a9373190c4dc56a78f7a4fcab52c15f027d5a8e490943aad43215ca3d569f85ee1f74454569d8c1a212ab4dd67d0ead5a660b08142ad2f0fecaa444af8bae12c425756958a5a162a9a6c7d526995a4e4318aa0ad231c9c14a568f893a13baa63c69d0ff54b9e1928656a5a74b4ca6392e6ad1b500c4e1939cad1758e432b48cd81be0b3c0558edd11995a26b1c87faad0f1feca5d8676ab670e44ad95685a73a1b941e6568391ae25744cd83312d0314ec3ff567f8ffa59f64ae8990acf71fb43435679861a4beab3bc4bf09e61dbab3ac6af0e8a1dbab39c74727b159c60ea88ab1f5a195ab37c981115559b62158449084e162ab35cfad12a959a6b3284c4accf195425f9665923a25ca985c45109224c2ab31c31d115159863048842acbf09040fc565d89221142b2dc2f711515966470812d06c9595e21984beacab258c3125653860a1eb2b28c7330e22593e27f8756ac9b09441e6564b8fde1eb2b24c1c3042d591e39987cb0d3a58c49ce56458f3e0d1ab1ad635137d590e0f78727052159064b6898eab6b56d44de563f8d3a195cb1ed6390ff958ee34e8654ac7325b44d356378616049c1a4563592de1d62b19d4450cad54d63939534925b20b44965631a74a1d5a472d443040225f44728366a9971af4a65868eac5f1b245018086ac5b045408b8805901620143d6562b8546080ab14c32903ad)))) (q (q (ReplayFast.packedGroup 6 0x5d32050c0a301421c2ac14c0fb048a1db4179582781f2147ac12c309005d608e2ba8610b0431c7c385542382be508ac0fcb630c162db2c0ec7e912f1606e0c0817d27516066bb580ed013d605e24e84beb02b0c141a358138f2a1e7440b49b18b1a1f8c4d8858ab023193432587a70f36162cc07c48708cd60365f38bdb0bfa2fd2c05c8290e9e210c3cd870aaf8308fc14742c7ab52041cbe042bf858e1bfc15f58098c861cc442e58078d6257dac02c25905aa11b414a49c3938620eac01c3072619600635a881aafff0c341fb9508afef0c341fb97f6affb03aca4857fb8f1e1e7c1a4536187424d82bfcc79707055fde1d68382816f02dcbfac25f01495fce3a28686afe3115434a8c7cafdf4d8cbaa87acafdb161409f57eb82c20dbc09e57e990ca252c2d457e79dba5e9aaf3c4d30179046e08d95e6afcb022c06a80acafc71c9433357e188465e92befc1bf04055f7601b847910c956fe04780d7029656fcae685f32f455bceb7980acafb712240435775811e5dd2bc2c03101ca052cbc257d99012203c9b357d780925a4abeac4b501595f1e01597c6afa70234bd457d190de02b4be7c4b508915f3604680e115e25ea2be5c88911d60e7abe4c639053305b42e0428f851e1bdc14c57c78afa1192be2c1332f87583c22d57c1a62204ba078c16d01e1592e014821704320c44b2557bfabc22282bdec16f10220ef2bddc21b26f61a1a340c68104355ee6248844caf6f121c232405983e201640fa57b582de204424b85bcaf67122c2325617ac2e068a1bdc37b02495ec607580caaf5f109c2428448af5b134c28b57ab891e16e2bd4c0e1097602b2bd3c08d01595e962398456af47052c6cf8130af43091c043579f91d6224abcec08b01aa0312bcdc6bf0e361dc2bccd627027d4fae0d193eb07390dee44188a103450dd61ba837b0f595e5e2448464af2b22840d65793821604fabc8c24126895e3e98895a894171fac4234a0994162824043578d892618f42df55f9809257e2bc5c015003a021abc4c1c7062d5e1e009801b010d0cfe19f83370f59578676e95e0af0b01149f65783ac4e5d8a342c4930d0910a6214844aaf0326644bb867aaeff13742244f6d866e07d21a0c2470da10ce6095833906821eb204cc22b006a055c0728f6c812f025c04c870aaefb15e4bb7577b8926058c2bc85b8aef3197c22555e9892257a2bbbc2a301855b4e11a96d2aeeb1394062577380fa021405e802708915dc6211867508b10bb639082ecaedf058cabd40f1807203c4043576da66617b2bb5c2af05721c2abb4c55b02615d9e080832902495d9632e834eaec7058c2bc813eaec32184bafc8eb07315d7645d8204aeb70204042844d005604aabacc02d03e95d5e0a581071b3e04babaac581022e04faba9c11312a14ca603f9328aea308840df81da8007243c432800308ad5d3e0719692a9bf1214a6f574d81f64cbaba5c48d09a21122ba4c08f01855d1e2ad8f6eae8b25b44bb5743a38626741c1821aae833c4c3118f14ae7f412430f904eae7b026c9d4573b81ae56fab9ccf7f0c463df2b98c7032e615cde1d396f0ad471494b5157358c463fdab99d70f1f523fb41958f46ae630a5cb898294ae5f1d547cb572d9e7e05547cc572b8e565ca63c9882eae4f12ec07080b0ae4b0c9c0a981249caf052407f812e9c9f192c727843d1cae5c8e3498e509c9f1a7434a843d1c9d5c36324864b204f35b46b886991add4096812902708f24102581d70d16063ee2b90c32b2b395c7e0ac81511ea15c76381971b0f4e1ea4324864b0c9e1e4c02791c304360d3c9d4834906e20472b80c0e92e015c6e01e8039052d5c6643287f911d20e7ab8bc0dd2e2b023405557138c92193cae0571182d217026becd7d1af15c3eb878f49064a3d02b87c32706523eaab86c22d044e3e92812c48108fa409276bc1bf1dad5c2e06e80e51e255c26431885f10de578644195e09ea713742274e859d0a3d4ab83c33d2de15c16820862320915c0e02380431e4d5c0604980c8adff5bfc7f182231fa15bfe11882271f7d5b6624496d8adfb5bf47cc8f9b0c3a3e5ab7ed6fd207a187c81f56fd8c46188482356fb9ea2188c7a756f982de12242e056f7912204c2742c64b1eae3d3c7a28f430eaa3d3427186751d095866b0c88a0ac8f1c3cb234d7d8d2635f2b7ac0dd011a02acb79ccf30349585eb0b889eade319243278af8addf5bb4769869d1db55bb634a86991da95bae47688d49fe33fd47f884bb1e153e4e3298f92add3052c09856e7809201147b256e58f361e9c325864d08ce1642b71d055209a1fe47ff54858e2a10f4a4256e1a05214fc82656df8be214ac2e442ed85da1dd2b6ec6490c9a1132b6dc95b10c15b66325864d0aea11a2b0ccedd015554d682690450c463e8aa54c4d1091a112a173c2e7048e1dc2a36c35b1eb94f9e7dc8f5706523ff29a5cfa90ca63fc27b5d4a9059d3ce61a782c09d8b03d428b4e698f361e4c24a8ec4962f12244094af9847e07d256cc7b90ca60cba3d1c83111de1e8a550d031208e156c7b54a6185b21dc252bc6490c96020c04086ce939712543b6818381f614720bfc18302fe00ba341c7330f964e72337c7c72a69014e02280532189196e43088eb269d11b637786f705890d0e1a796d300b31c9c989405582c615f40a04053808e) (q (ReplayFast.packedGroup 6 0x648e329843ea98b1efca625921860e0f82c8fc69108664c4ac8ec7e10d0d63e621e98f8b1ef63dc2a6591b8e862602c8cc7fb0a7258eac8bc04f00a21a3ac8ac20311722242c65c52531955a0e3e89682b2275fac2c7568385ee5a0ac88c2011325249e4938502b21f070c1c2590d83860862c85c7310d321f3433c59098fd25a52c83c0370062131ac82c0c5320750640d256f3811a0374b795901ab2204bac7fc101024906ae0808151035563f601980370a9963ee39a8758b1bb190cc6e5053805600b482958f98a9a55f4c7bc11f31eb029c0cf4753887a1edc320849f0e223eb448d898127061d4c25f55618f825582c79c11f0a9163c6b32957cb1371904c4d48ad8a8a24e445658ef89661c2ac76c52d0f5963ae188802ea62f1ecc98b468d8fde1a32c6cc7b331b1638e39a98e2b1d310f4b1d58e7842a0e0298bc7cf262d639607297a2a90352042a658e389ee1d5ac70c7350d3a1c3c21e84f731bf58ecb20d6410ead23de47b98b6b19f633cc5b58dd8fb2266a9cac2a5272a19e2c6dc8c912de0a943ac81fb2a51636632187cd2d95635e3a587e70d1163562ce8548b1a7092c4c058d1821a04aac67c82512a625644cd94030dd20f4ab41c7b32d0563362478448b197128c2e558c1893e6302975c03d00720a3a204c74f08124baac64c4910891631e0158188aaab1f1caaa58b5887a62d2109c213318955be3e8956eb18b1fb44a758c381e602f2c60d389316d62fe38c8980a7af044cbf545cd89461732299c73527ad12be29984af07c13bde77b8ee70d2a3bc2779c69d1de562f66088b9d04022daac5dc96f0eb962c63db843d316262de29298b6b1733eb448d9476ac7f1c3cb1f58b7893e172ac5ac70f0d3a58ecb208758b16722a44b558b1acd61962c57c48f089962b63db870f0d3a149421e849f0caa59ac2e558ab8e6e1d62c54c6b10fc21a22b2bd6572625629e3df86b129de6296333866b090a109c3928448b14705a4095446380a2118c01754d58b7a083ca6a58a1a712172ac4fc163027d588e10a9622b13b0b049fa82c88cff5b4c33f8666b137269cb65c8230a4a26622b6c7dd0c861154bc088ad06be250c2b654c58cda5b2c0f8534da69a14ac2ff94c51375626617598978e421dd2c4ac25305fe08041b182a51192238ac49d20504fa42aab22c78f2c8962467d6896f0cae09cc3ac588f842a1fbcafb83810d220e2c3fe53b58f560c2c9da85d6b11b052c1b2588b860e52aac44c69d310f56d4341543d840250f4c3858858e3a25e43c7882eb1071ccc38786830d3a58d2c40c7df10894e16100938530ff1a54a21587d8e92096416c872105820d3c148567984ba59e2c3dc2590e421c2ac3cc7b90d3a61b2ae0c72d2d8e570414a587790421d0412983f3130223cc4aa83d30f16172ab3fd67f0eb161be1f2986eb0eb1a741fa986d2b3e1a0a544c511151161ce3ed8201270a61c63499442ac9b0be41f2964cb0df0be412883cd11e623c446088d70f720754a28832f05960e2c20b586d87221f443fe57818c865e02b17c6c72c5d3f163218fc4a057127c81552f590424bd219cc1670671000e0248002ae3b1bc4b8e561b82a6586aa65c79f299556f60ac95bca8d720b4a35568d8fae5a32c21c15b308556fe08395beaf47041cbd1564ba77a592ac35c14b034923963ed88e4ab8b1b7cae253f78f6e4fda9c3c083270d230e39b88c2a6db00cc9b6586385fe618ac30c74b30c15ace39996b2b05b1234c165423809a508ac0ac3a130295f0612197c0aecf054cbb3577581b65dd2bb8c47d2ee15da60a79768ae430884b90586982965bd2173c72105cd572e06a95ca8ecf091c3b35629845658a2ae8c4912ba153463f094d0a95b1f34a5641c18c8e0702434c64710d1219e3238866b09b123c2de44258c8a1092c1cc16330995e361209838916b090445a44ad82da5e3205bc4ad016d3db611f8f6caf270574bc9577b8c625deabdec2472f795de624897788d0308ec340577f891e5dfa342c63d0d095676110959cac771c3cb1d57318de25cc2b0ac1672c2926e639d89b8aceb1c6cb3a55d9890e5762acdc23d2b3556ae06d95aaa197039c86555a582c25692492c7d3124904de3f18136934705244d1499d846e26724c3c7e5130d26264128988ac9308d4b2440538086014a1bbc48506ed619e24796dcac1b1f9cb065865890e5172066c6f301994dde0e19376a6e312149b8535b807a4d6ab46c3f12d1a20dac31c25107e20f32c30c7e729994bd632192f5278560961859824b0bf4ecca05817d07c1617616c955ead931f7c9ee425f8f8e07bc4c596c904be096c017830b024e0d32c2dd7af0d0d23de47b83d0b0b31afc3df8706b0af1fbc3475855892e1702a09c2432825614e11e81f0b0a312543b6984f848a1b52c26c57f0281612e4cc88df06c55f8e22497e30899612623f80e710a5611e24985bcb08b121c23558438ff20e72c20c7ed0d1960fe0428083042e00a40a0583d808a053c431583b83e255340f941d9837e0762b04c7bf0ccd019e033805f0162582421f549181de5242addc4912b7560e632f81f4b06f056c43158358e421dcac19c0ed296d33ce6799368b0630a7cba4582f8dde1bfc148582d807e03d426980870042112a468c8d1114960ae0b680f927755d363f18594abcf03d4af340a3848a) (ReplayFast.packedGroup 6 0x2aac2f586510c8220843d98bbd087a1c545d495772b0a5ffc1869501049605ccc5b98c112aa1d047d6996a955717ac320882115561e5c3e28d271a6e55dcac295010e2a092c0b98cab0e82630257ec5eb17ee1f0c391866d27e62c047058e412aee0c34a80849f325633e474f874126992aae9f98e0b1ace561418683a103260d22469cbff0bc62fa23c2ceb91d6a0f2e3e193f2878f66e43e5882106a21ecccaf8be90a4a1e1439983c90c821c3c34e8afd07e60f1c17c991913365b2cb3883cb106a26444d386010eb21d5c3fd87fd01ce169411782cf11a6140a1e3c3513372657c5f4878507922bf434e870f0c821ccc29287cb10421ecc1e3991913365b2c1e588351322269c30087590eae1fec3fe80e702b61694555934e878f66e41a8995f17d21e141e48afd0e1e1ccc4108bff078e17ac5de4afd8d3a1f2c3d986833112620cb2389bf137a26ecc8c822f01ce3eb44ae93b705f258ecc7487fb08f6056c1cc996f155723a44958502906765849d843cb893e1494b37899b079666b21e4d95f17d20f245fb4785b2be2fa42928bff33721f2c41087b30bd65204ce38bf70c821e1457f8afd1c82359c1cb849f05f2321445488ab0e5651dc4b58741324a33e23c2c7b317fe66e43e5995f17d217acce38bf70c8214949f9871d0f1e1e5c3c282f92d96269c4dd8cd310421494320899b12a60efc1f683891556127c38a98b712fe0f2c419966e9557668c555932e99a719043e587b310420be4454893112d6266c47893c32d0a4e743a08cd3087a66fcabf4cd399a60ff4c47478597fe1c74caf87b333721f2c5f485eb2902671c5fb86410a4a29445298d37093e1c54997878519554cbe1fe82e10e921e8420b8775083666cc12380f9265d52065ff85eb32be2fa429287b3060a1f141d093f306920d1c720811f039e671ca408ed4b24b549416a82591c820a4438a9924872f0f941cb595f8bc62ffa1e4d9b9338e1ccc5ff85eb0f962ef4caf93b0878f1e241e383c8b38f2ffc3e193f317f567164cd99c392a6171a73cc6011cf14f7e2a493df0b8d646634e86410f9620843d989bf137a3eb44ae99191335670638a95572706073c348982f0ee166fe195854cace31f2c41086410d3a59c246dc8210c861ce4b37478587e61e121e4c3c931810e5e17c82510f962084320871703aa22ac3c68fad1182236ca01957328a20a0c19783cd0d4a1a8c06f839707e60b42cdcd9b9180166f6476896ab3770c141d08380b3732ffc3f583ff331626d442393330bde178c2f599b90fd6211c4d5981f336166e67058dfb1c0e379c6ec8525287659acc74581f8bde20945f4852517f6607c1298bcf17ee2ef4a1d875312a940661f29018b36f26ec981964cb36b1abc3b8532d8e86127442e5019a0324cb2cd9c3ab035e1072c8dc4a3323566c63f58611108d66be175841ab35b254cc5b59ab85c20afacd4cd7b0269669e11993ecb34b1bfc14a59a39bb20fcc66959a1888a10c2ccfc6951249623e71f988f19a566763908294b3370b5420a5999830a5612ccbc58f2df21652ccac7cf0b3a148c49f895d0ace53c498b562384b20b54b1159938202586acc8d5c9033d663e07b823705e566363c9864926b60d1acc5c7eb07fe25e2cbfd97f1a6d66260c294aab1d70c3cc755987ab920b0acc2d2ab25621fe493c59838e2a61dacc0c7c30ccd65e637e9978b2ff359c27b8d44b2fb1834b39597b8fd21eb2cbcc52d0c1a175acbbc03d00760d32c69d68311e15a763f4969cb0ef0e2c21e87b3121224d4aab9383039e1fe41a2811f0a9d616e3cf884aabeb1d14afa53b98c861cf410093b8a8ef246c7d686410e2a634ca3b53b1a76225fab34c6910d5e4e0c70347859042094c3a098770f0a0f14b3755f58d5e616c989555d8e2a10f438e88270e920b64aae8259093657d414a81cf014e59a4aab5481887a1c54a409556acef1c5421e849f0e8e1c749ee85ef12fe25547d6891b2cee4e0acbad65d08a212343b756778d2259dacb9c95712fd65c6100867ab2df1804a1f554b93364edcaa5596d8e824e7266fc74119bd12ae4158749095565ae6128cf703aa1c5c32c5969a75e50ea704d9651c11659e47889bd2d0965969e198d91375571637495c499bf1cfc66f59639aae35ac3008d44b2c330045f4995f8c022f3acaed2ab253e14fc89e587b8e9261eacadc48f0b816566245858cb2af163c2c6852f08cd6556414874f27a5654e0c2952ab2a31fa43068846b29f17bca82594d8c1a4f62ca5c7eb1089652612c93ceb20312342284c9181fe0524c804c8b99161a5464856a189f617ccb509656acb71f44b2d43a5860a04a41d28348b28f1d2c34359458f9e56b498b555d8e565cacaae5943891e1142ca0c743264f4c9cc0b593f92de2592c9ec52131e564ee165875eb273168c3d998e90d3a64dc7d68783135a1feac67c525319d248627a85f3124225fa336c03f007a19b2c9bc7b3087a520cc74593590ae25fab2bc5f3287d50a6348965690071ecc49a895d10061ffc348878328524c4ac6ac28f033a0d129fbc52527ed46ee29198d4a36f41d48dd84bb236d64ce0b3812a8a63190c39d84a3130104ee09d8531023964c62ce992fa62e64b6c8f8544b2571fc4a3559298e021eb2c93c4832fd14ed618493b4b1bb148cc6e5925839e555a95cc4f72571))) (q (ReplayFast.packedGroup 6 0x38346fd88210e3a4fcc29293332ace1e3c2f58e071a4e376432082f70352382274ec7b3087a58ea749c2c303f60d8a73cc9bd2096266a731cbcf17ee63845de4e4187ca236a716c69d31bd370634e98909b6b235c1974da38e8a66526cac4630d1d0d061e38341172535963d991ba9a9f01b4095483384864d7a1a0c341106626d45ff483390663002674c07b05e530969db85250b961b9cb65483397fe309446985eb0fea0f1c1a08ce90b861f445de8bfb0e6620ca674c2650e3a0b9c9f9933307b61e5c0fb826107ba063c0ca819319d246fc8559141252e48140a880dd035a624c19597be984b0d045ff87d10f8a654ca9385eb2a564fcc0b98c2516c6310c4dd93b719d930966748c251d71351617593d099ef0ed41d9940f010e143c3ba4cedb16e2ef20c3c315030e0f72674c3f516c5310e1fa996c8683647c5ff933306812b1e2ce87b31d3d25a616a99248cff4c4cbd794e086832ea417f87d1158e0d043d987f512d233a42c9867f1db23b5474e94090b3a1b2c76996ed31b24afc4bb89a71886642a33fcce912d214945d482ff0fa22b1c1a0882517fe1ecc32096cb115225dc4d3896b190650242f587f50d96164c3e887b30cfe1a74c748e2d1c7e1674c858c43257d320e29282ff0f6620943e88641115225ac6414ce997ee25a42928ba905fe1ecc41287d10c8222a44b585c3158e0d045ff8c830fd24cd442385eb303d320e77098e90bd6390a621c355100125a65d482ff0fa22b1c1a0882517fe1ecc621995f1d7a3ad4a0486411d6e17ac71a98e912d625a4454987f195651fc6764c438bc63ae2563c3c706822b1c6e0873332be36d43e58bff0bd636549d886011b45309671a99610a2a185495c8e6a958f2b1c3998ba905fe657c3e588310f662fa4292996129012b1e1a087b317521f2ccaf8eb90a4a0bfc4128e792d1129decdb868294e714b4aa748db87220fc417f87cb104a659cae296828cff3b54720949f1db50e5ec8c868286832ffcc428c010fea0f1c5ff82e70e3a559c3a88ba90f66657c1a08a7714e6344c6218db50a4a0e5c9998dbe86832ffc9998ba907e20bfccaf87cb0fea0f1c5ff82e70cfe1c74ab387b30682236c61287a10d222fa4292986f17ed236e6b28d571ac634dc61a85250e2e127c12888da86832ea41f8995f0f961fd41e38bff05ce19fc38e956719060e4461282e10e921e843ba965f158e142c29283411d6a31dc0ea91e899071f2c418871d2ace4bda640c2512d190b9e38e956705d6106c20b816b077a08fcc1782e6984b0e4417f8c251da6320467b964d040223c44708362984b0e4417f88250c823094b2683e531a53096641938518492b2612883e52d1919fea048c0117fe1c74ab38751175220941e387b30f9619fc53b8a731a260be45648db50a4a17ac9998d951b7e19041cb88a9188625ac66fc2eb33812b265d483c717fe19fc38e95671a260be43e587f5335a32ec2ef8ac92032310a564c71d2ace0baccd1467fa03a19fca048ac8995714942918e9298e326f441e4ac98fea164c5d483f10f96183c3d192bd0b3a3a4ccdc8e628cff40743a28bff0e3a559c5d483c70fea2b24cd182eb05e231c43e186af2bea59d433f8d4498e31fd41e399a305c2337c17882eb07e20bfc3e587b31956353c2918c7119d240661f28aaa9a9f0e443fa859305fe20943d98d4f1d3a33dc640859d04a640626a7c2ff0e8a2094320986f30961a440fd876f1a8b1a2c24385169957353c6a2852319552b262ef8bfe958f1f2c3a88ba90f662fa4cdc8ac71592671a97bc3f132c63514c478d56a03b4bdc80e586f904a1904454878d12d6500c9c1964d18b932ae4128cab186a358c69b82530e2e190424e966ea5ef66d43f68ba907e22ffc38e95670ea20f1c3fa85df2bea668c17599bf0f0e4bdc6a28e7730de31a297bc3f10f962ef45b18b4b0e32127497b59c79cee0e5c63459bf8f662dec4f889ed17ee0e5c5a559a38e8a1dc43ba86b70d72668c28b59b987e21804c4759b58fea0f1c5ff99ad203b2ea43e594090f660fc430a9961203a66d42928be8b36b0fc417f8825133626f441e873f179d66b638e956705c21d143ba87a10d72668c38e87a10d6e1d1417087750bbe145acd1c07b01f20ef420e4de7b2de379ab34c49d0eae53c427755f58e3a1f0cafa41a9878e362417b83910fa21eccb2d984b12d607ecb34894e834f069c02e81a8b28b190cca2456d8e7615b2ca2c69928ed64c6b2d96aab25f1c6ccda592b892a145ac92c2592c85647e1e38b92b2131834c845689a7ca52044de86df133558ee34e96892c7562fe4128251315b1274c5f588f8e7e20f44dd93b732dd527e3d9949eadd708ec10e56858402642ab38d46908c61644c2a8686ab871f2c9f1554b8e2e1bb2a40c823106a26f4aa589baa8ef1ecc2919944a88b192c3659054a84b4d6c1c253e19faa51429a7c52332614cbe4ae89350f66153cc8f87fa9d3f22a449889a5325d33e61f9868299a7511432c4b0185f209440ea83d12dd60cd257fc2e127c12aae1f9874104a6570a1e4c7b30a4616744549424878f2ffc1e38aab15fe0f242f58bbd315a05ccac28ba886371a7438787cb0f660c6a57fcbff078e2bfc2f18dfa95ff66645f44afd859a620a18dc9bf137a64647d6895d0cae0c6c3fe4aab97fe66e41e388d315fa) (q (ReplayFast.packedGroup 6 0xfc43e882ff104a26f44ae899b15da3e8638a880295db096430d85a3072e148c3fd8e591c621a4434a87210e9260d47298aed05293a7e0e08c089ae70b5412c850d03820fc46b98d3f2c7635fc390874905220a541a799869c6f0964a9282d51c96590c69f4db589ea5a3a323c1c10c8e2fca6adc7d10ff61ffc3fc86270c4a039424096888cdf19bc348939098872164279862491a323440d1480392ba61da323c5290a1b06a4401850d0e660fc434189bb05fe1f443d996cb0dd226cc0ba8177036e26f4470884f03822804323484f808e01141b346478c8e191442788a1034e3e82250c6410e2a1282576ccf708c23b12574c3f1257a4e72286c1c1182a1f441f882ff10061494cb28ae903821434c378c6d05d6233c743450d878e200c1f882ff32ca2ba40e08aed178e1434b3a8c1095db200c1f887d12b6607045ec4ae9900607041f887d105fe1ecc1e38873036e1494412849f319e61bc0b98e810c8210f438a88a9122a24c4c7b84c490e7179c5e34803a57e07060e098910a531f443d994c6894320943a08253130107fe3d882ff07220754b2683e51b6a23c20e0c5e3312207041f88683138221640ff85eb0942168caf58e2089431c8c3e183f10d0626ec98189bd12ba235c4df896f12361ccc3e882ff104a1c4427f87570eba1a44cc09313039e10cc25f84c70dd61b9c06f83d3106e09dcb8a887311f60fac1c887b506665a04ab741ff87e20bfc0ff83970bd638da0ffc6831382216427f96470b46607c31241c1b122178c1f887d105fe0d4462187c30e464fcc2f58ae915da38e474f87b30b4626f44dd893512ba200c99787fb07160e541c8811f0d223574cc093130cde0d240e784332f5e31e43cf854529c2094438c85270a523034092873925ea2204250884d03fe0702621d8910bc60fc43e898bf0f62356c2d18c432f7a0e443ff89a5136e4e7439f85eb1c41310e38a87b13122178c3e885a311b6310cc6989bd1d3d310e38e95671885236e21e87150f621f441c888db0ffe26b44d38fad1266555c195854e988712d4b418c3312d655744db8c431951356e2f18d5b1c825ef676985eb1c713b4e38e85eb2ace34d26add8bf31b21cfc39c87410e5e12d4c4885e310621fd41df83510b46390421e8e6f0e3a65d4ab392d11952356cae286b72f7a5f2476958d98e2e094432098910bc60fc43e88825273a2b244df89bd315a634c38e95671a85634e4ae87b11aba61de2d198770ffd62fe2f18beab12317a41e354298e22127c27f94290ead623e3da986cb03f17ec7364e9f87e23a7ab44c39507264fb2a63c2ff104a17d42929688a7cb1ec4a634e2389f613fc7114d3389fe34ca6e0c7b11b8139e61e385a30f661f443fa82ff104a15442fc85230b2639e49f255b38e7e56ccc37981f137d5276a4e883cb0df56cc300996885875724161834f119e4cfac24cc6d2c9a352ac0fc787317d5efe17f83d31312094461456ed876a2a22b48c72b2acd5a0e9998c331a6a35646ae872b19bd59ee12c8290ac7b167c31252f78a1a4bdab1dc4ff2c8d4bf62fd92fcabd717ec27d8624ab8b1c743d0538584a24e12ad9c73f0c0220f2611c2531845553e39f860310794af63a092bca887096416153858e665a329afc5dd17e54d3e3f6874d0d114c1e0db8418a5ef1c7c57f52bfa4fe2fca142c28505161c2a95ec73f19cd4ae613b90aaa4ff17741e351bb8816105a80ec1b7083d406620f936f08313b7e32195eb28853b6e35b87ed0e8a11843434ed3883e106475bc2e108153a7e9ce873f1cdd39ae1c88b84915b190421e88ac9cc7191c18088a89c6b0974b484e098fda163a6f3c15d028137663d9934e878f0f1c0d48b929a9f65e4ca648c38d3208044614a738c9629ca67bc74d2cf533b63f6867e91a71d143f686af0d0d0d0617f83d283530d040d483fb18020d041f688d319da2fec34189bb276e65bc5e74ced91a62ffc0d4834107f21c749f995670f8617ac5bd8bf70a4a20843e887b30c8255bcb2d8953137a25ac67681732b322ef421e8c4332d5320e00e8d4e93db1c843b848cf8e8a64ba0d4c7b332be06a45d48bff266617ac46789ed1cc62fea4f6d33327e61e3c5fb96771779233e2f593331d6a233c71a8eb931c239aa467d3331d6a1f441a087b30e8e1c74ab385eb1aae38d4cba8391087a4a7c93f83e5081a31dc3b899c10d2258f23c2c72105d61dc4c4c84950176143c67b899f260e107a0d4d95f0f0a06a45ff88cf1d7a320c9998ed8919f2ffc0d4878505fe2094caf89ed19561f443d98dd9119e5a226ecc2ff06820fb475c868332324ccc75a49f1872256ba4f6cc0132be06a43c28bff05fe20943e8834107da0f1c3d98be90a4a65944f889ed17f62fe4399868332321fb44df89bd17ee25bc4ae899b0f861c8c37486d90c8a191c2f589b30cfe05d40bb8691109a621c3fd87570eb20e541c998488f0b06a4caf834107da383c7058dfb0d0626ec9db8de68353657c3e8834107da1ecc0d4882505fe2ffc38e93f32666559c3c785eb0f0a3af476c8d6b1c86149432083912cb610f438a984b12d619540fd949f0d22253c76f4785b2be06a45ff85eb0e3a559c99982ff0ea21f441a083ed078e1ecc20587a10d221e142928bbd17ee2decaae986e8f0b0d041f687851c6a355c21e95b28353657c1a083ed1c1e) (ReplayFast.packedGroup 6 0x17ac99995671c7a3b1c6b0839107ca1ffc63f89ad05d63eb4ce043cb8bd60f2c36b475f9152269c49886d9b25a4e8236bc5250e3a168c3d980bf0fa20bfc41295670cde0e443ff89a7276e5b2cb2b86411d0519be6ba88ad1a8119162f481a90b4602fc3e883510c8a19bc76685eb1c7a1c4474e84ff1d8e1f0c39186d9274226b44b787570e6a39d2337c1a90b461ecc05f87d10fea0bfc41283510a4a17ac33787c30e461b5c34893a1134e4edcb6586e70b8e4024c2a849700f606bc28f8f8d0c424012322c5e90352168c05f87d106a2191476685eb1c7a1c4474e84ff1d8e1f0c39186d9274226b448d896f0eae1d7c37187370596130c67a80a704ee31fc12c931a8db31a4434c8ced1d9119160d485a30aa21ecc05f87d105fe20941a885250bd619bc3e187230dae1a449d089a7134a24ccb658c2511ba398cc7e85490c8a0f0c0bb8175109e213400888811122268c1b283950722049236bc525262610cc2a289371262246c4b788a90c861b7c6768c0d28523952337c7b30cde4e844d689a712de5b2c32086d90dbe3ba4b278e4c8cdf14942d186471c9a199e4908e828c8f1ecc34e88ad1cb514ce32095ad27c914a630596728a4f03fcac7450d84a60f32278c7110a650e5e213844a83831c843a48a60817f143429480bf03822fca063d86f1c4d02fe0e087d1017e2ba406383970e2e09441f881c10c8e26ec9818825137a1f4432085e1137e1434278866f178d13c646d8e26872f26f406385e10dad031e2f080c684c763f46ad40c787e226ec98180c72c9a09440e080bf05fe1f444de88e1109e270442c895d137e143441292bd04c60e5c5e385fb12460d4433784f5093a190c3be84ef08a613c43a28b1b0e361abc343868b2c921e3c33344f19652168c6ad4397838202fc95e83f10c8e26ec98197bf02e626f44ae8935137e25ec28687d1104a339c7138e8130921c6c3e387b30b464e849978dd90ffe1a440808e67072a4c4c296812508665ebc440854511a6242c27885271d0e5e94cb84263a57a25bc30d851504c60e5c66d8e59059a1c4c401c4fb0eb90e5e33784f52085098e6738e891c4e0b34109c4ff0e221d72063c6470382318c4e088590a1a31b42fd84f528f502fe0e083f10fa24afc2f089bf05fe1f441f889bd11c202fc41286410f62266c1cb895d0c8e14340e080c70dba09446318213100630e2109c7b10fa20e44c3683630ffe52b434881fb0b3e3254c628c74818f26f43e8895d0a1a4e844df89bb260602fc41282ff137a19043e887b113361b5c38b83f12c9a0f4c0b988e1072e1d24328895d0c8e143430d81c10fea1a4434a896915722aec7298d3f0b46148c3ff8e31071633dc109934f0fda389c23081fb26b6083439f8367068a260409681270252067424d9671010e098c06380a492d302fc38b83f113764c0c41289bd0c821f444df86470a1a070433788db8f62200cc2446d78fa21ec4323850d0382318c38a85a31006236c61c43978bc2191c0e08825072e32641288968817f26f44ae850d0fa202fc9d042578e661d5a05fc5e104ae0b843a48691138221644dd9303137a2574323850d03820fc43e882ff017e0f4c0b98a730dae318c7258ab91576593438d87b30b4634fc3b987ff0f8e13cc1c5932f0c4a047c2f793b5069129ce4de895d126a14340e087d10f2a14843d587b30b4615243ff811f07160e441a48b848daf143434882ff07e226ec98183d302e607043e886d714e6270442c89bd126a26fc48d882515da1ecc2d1899b0a9218a436c811f034263d426146d785fe0fc44dd930307a605cc34887d1137a238442789c110b225744df891b0c8e14340e088250efe29cc57684f10dae641c26184bf08fa168c3ff8629072a0e4c06e93ec94e713cc27a87730e363a02278c787138221644df8aed13021c642d186250bf631b205fc2e10e921a444e08859137a23844df89230c8e14340e083f10fa20bfc12586e504a23234631871b0ee631b427985fb09e2189405f87f91d251a9e3888c6284af0bfc1f889bb2606070428686470536095c1e98173106e1a444e08859137a1f444128d7314e638dc3538733137e25bc48d89bd09fe1c443ae8d7f09861b9c3d9899a9aff023413b88cc94e70704286861b1056191c3e882ff104a32647738b31165e39043d985a31cf235fca97899b1d5e1f1c778904b14e633dc2ba93b49ae70bfc1f889bb26060f4c0b981c10a1a270442c89bf0c8e20944b487331ae638de2d195eb1c4d35ce3c3852109fe1c444c08aed8936175c2f7947a92d31e1c64c8e591d1219be39f98ac84af26fc4b7891b0dba1b94375825704a2326463186a709fe1d7446684c2872f0fc417f83968c8f1ecc32385e10fa20704286896915d226fc4de895d1382216417f83f111c2213c3378aed1ae625ec41283511c6e2c6c320987f1336168c1cb85230ff61ffc348838b3306394c72c8e3105d66314b2498d496372c6c2d18d5b0bf63a0271bcd011f42336a576c7d10382143457489bd12ba4be2337c50d0fa226f44ae8aed0cde35ce0e08b8492d307041f887d1257e25a4576c3910a1a1f444de895d0b461ffa4b4c50d03820fc43e88aed0ca225a471b8d4b0e7e17ec27a939d13822164a3d4aedaa4a07041f887d11ae63a7c57692bfa73a1cfc5ec4aed8c820b54a92850d0382))))) (q (q (q (ReplayFast.packedGroup 6 0x168c3fa85931d5e13fc28a92de87931f14ab3933327e61ca42f183958a46149474a8e971d3a38aa0ffc26303ce148c29285e90bba3a620f6c23d083d079e13187b30fa21fd417f88250efa07fc0f383950b2607b21cac1ff0c8a1ecc3e882ff104a0e541e486d713310f260f381ff0efa1ecc3e88918872b079c0ff877d0a6507b682583c883cf07fc0f386450efa098c3d987d10fea0bfc4128351072a06a42c9904b133222a449e89a712621ffc3fd854907161a4408f83450c8e1d7c0f6933f247e0d6c2b5867518211d7e01e86910e8e1ecc5718ea7115a1a547188ead0f0a1f9c9ad894e8c8f1c6c3af439583fe079c322877d0fa20bfc41283950c8e1b5e32186d68c8f1ecc4cc88a9134e24c43ff85490716047c31597fb27b90e560db861b063207fc0f3877d0f661f4417f8825209647444cd8999115223c44d389310ffe15241c5841f08320bac17083ed26da5efa0ffc1e70c8a1df43a382630f661f443fa82ff104a1c742f185e927e6559c2f59885266606a42c9878f32ea0fb482593dd25a226642f789a714c21ffc0ff83911ab1079e13187f50efa0e542c9884f03ce14ce82587b30fa20bfc41283c9933224620f3c77d0fea098c1ca8593109e06a432287d105fe20941a8904b0792079c75743c98efa1fd413183950b26213c32287b30fa20bfc4128351133251dc1e4893d134e1a4408f87ff07160d1446e81ed8e961f9cca3868908a659242b385ef2a1d079e3d985331d4e1f1c4cd89991152191c4b189a712621bbc39287ff0ff61524718838b0d221a6408f84ff068a3ab431281ed03ce1f9c34485ef2a1e085a427c64504c61ecc3e882ff104a412c9998999115224f44d389310ffe1fec2a483910d22047c4278969158e27c43f39505328e17bca7b4ac78d321a546b749f19ada14cc6bb49699aa614cc6a8484f87164ccc1a887c52d220d14b1b935b247e0d6c0a2917e872b1df432287b30fa20bfc41285e9109e26641ca8919934e39ac3ff484f8c86412c36bc62b2a0a30421cac6d7104a0bfc3e886450efa17a40db861b0f66266445494770792237c4d389310066047c3ff854507160e541c9847d083e10641a283ed0802213c48c862b2a0a237248cc23d23a25a4c06980dd05e60a2485a46d784c61b5a3bec2630b4616741e386d78bd22f92322c0bf04c63344322466fa9b21312322c6d704c61fd448c859d18c6164c337904b0c8a02fc3d987d1104a167417f86d71cbe22b4777871b13322b1c4d387c70ef919be3fa826318c6164c32286d7123216743d980bf0fa20bfc412871d2ace4ccc82589f10cdd24663d980bf0fa20bfc4128e331d6617a499981a91d52168c45646d78bd61b5a322c0bf04c63344322475f8f8e191e2d187b313321d7a322c7f504c6318c2c981a90c8a168c8254645904a0bfc3e880bf04c6318c0d489190b461ecc1a8899b133251dc1e48963134e1a4408f87ff07160e44322864712d23be472f8d831dde651427f87c7068a0d2477a8629158e079c3cf81a10dde406434449698f66266c4a985e312d21f0c3918ac692d339344ca8ec68c8b318c0d480bf0bd617843228ed092333ac475987b30b4614cc75485e30db21f0c3918e9b0bd624644c889691c661b7ca144cd18a462f9a631c5e90dad19b6391866c84c7098c631860d2ce6098c63185e30c1a1f44a8285dd0352305466884ff0e2224846084cd184c617845e34c75887a31d264cc695293e58e49d04c9580fe542a646c49d264d31d627a981698c71b5c2f1826298871c3c61cc69d27ca59f458d4c2580f61462490c7310d32248258dc73509f61d5a574c3ef19610f2e391956684c70f2c1318bf307962ba4b3985ef0fd225e420083ed0a5206a42d1874704c60d4438e933327e617accba879316362fb4612857525a22fac0ffc5a30f6610f40ff4c2590526184347802d004a0724c7741ff8bd61f44769839103fe1ffc62d89af1886626258dcbeb0f661f4434a93a1135a3eb44bd938330fe3342576c08f2b992ba657481a90796098c5768b1b17e52ca63e886992d0a52ec9d04b1b95d206a41e582630fa24ccc2f58beb0b463a745dd4aed8fd2209476593330bd64cd47608e391cde33bc3208715087a13d424e825332812ba61e5826314e717a45f946d98e461f0c2d187b3126a257436c485788661a44a4a42638fd21ecc29288570a5206a42d1897907da59cc2f78a610dce412c2e3857512a64f3481b893512ba257c024826294c31f443d985250b460bfc41296cb1152237c4b089a71262213c13148dd98221a6460a48578fa20bfc41288dd0352298442b89a7276e29ca42bca01140a168c3d98bd90be6595c42b8d5a94e7595c5ec4a618bd64ccc28a8a610c82410c7118c0494c3168c29287b32d96266c4d389532cae2f549f28bd092d3168c29287b32d961d7a490d69b274123763e887b30a4a1fa417f88250c16543ca8285e9182a30445b586991dbd236e25f84f30c7d1df63ff83911b050f2e1e586d68c8b168c05f87d105fe1914392877c91a70bfc819477d8a4a1ecc05f87d105fe2094b6588a9134e24c43fd87ff0a8a1a441c884332a9a360a36bc0bf183919163d98ef91dde626c9f243cb817e17a40d485a30c8a1b5c1e585eb26664aac71e8ec7087a650c94f46d78c8a1c742f481a90b461ecc05f87d10796) (ReplayFast.packedGroup 6 0x17645dc43c582123b7c3e283ed124a2f942ce86d682133b7c3e283c5124a04222ecc5d9078d24965ce80bf07ea52ea1e2c10912ee3b7c77a87c50f1e0fb460886d73376126c0fd85d9333e5d141e246d79dbe3bd43e287af0f1e304449299ba821304242f78edf1dea1f1460886950f961ebc3ca878f0dad25de08489770c0226863e28bd892ef1f145f9492583f624924b6c6952d0d249634a89248f171f146f746d793424f0c22989bd0b162574a7546a587e6620a32dc28301be0a02303d75f1125173634e8ed68b4f4f34a7c45a5acae14169d78f1889432a94282449b8b460f1a1e7c71726f90a9e7d686410e2a337c24e937d16a50426153810913764edc76f943f12fe1a941e387c50bce389a1e2cbc7293e30421e0c40d0eed0a9e3e28bf31dbe1a9493f41099dbe1f2c08488350e7e1d045af41099dbe02fc35283c70f963bd43e2878f02122e745b583fd25ea66ec60881fb0d2a1ce433c8977272625b44de949f2b862f1c97b8c1482133bd476f87cb07e61d0441e89bf1f5a1a941e387c502123054c74887282133b7c35283c7036e0fcc1e082530f961d0441e89bb26060f341e78109137e232414d83bf10623bd43e293bf078a0b2c1538821237a023c32081a701ae227c43b88972b5205ecc8d871716a50f160db901d288a106a1e0c7c51dea3b7c1e080bf0f960c643d78a01140a0f142d28c14878b1f1476f80bf173a3bd435283c707821f2c9838b6b0e82094c41e89bf137a26ec9db849b0f160f142508bc717b217642e68bf289433b7c3e58741107a26fc7d68ef50f8a1ebc3c78cdf293e27c44d38b53182209cc348874519f61a2224dd30304a63b7c3e588211dea19043e287af0f2a266cb65852307a62fcc5f281730bb2181c2eb8bc7093612821e0c0bf07da0fcc1e08b6b298e2e7460a83a10dad169680498833112591c2d285a70cb5531ec8c95c2a97b0ff420b465b845e039c32d54ad87424072804c7cb2b86567c9f246a59dbe1f2ca5686a520123b7c3e587c5106a1d04a5d54ada0123b7c3e594ad106a4f1439f8b5f96be549c5d154bb9766549c5b554ad9dbe1f2c77a87c50f5e26f44dd895d276e168c3ff9983178e2f64b2b94958bc22fca804cedf0f9602fca4a86a5937a270442c895d1dbe3bd43e283190f5e280450285a327421ffc35186a52011525676f80bf0f961f149fc88350e8230445ce92f516d531d6b328c74a8ef1664acb524d84ea49329dfc7c70f821e543c987910f1e1c8417592eb083e0cfc1d983b5277e60bc54485110ee2645c36854458742102a66fc72119bd09be375826e991b10f4646496184a6646a3afc72105d61d7a499c93312c11aae21e87150d5550a61fd8978a737148c9cd54078a4a10f42a653bf8e4260bc3ba536ba6d647d29dac0ff029256429cdc5990a891aae27a8c8c898b127c2928715087a20843208ead12fe4fdc4aa89531f5a246c4c08935134e131425f87390a9a08b424080e102aa1aaa9c8c43d31e227c267dc1fb1cf920de41082ff19f620da983c3a107fa4c1a9c1c70f087a127c4bf84ff123d4db63eb94c6a6cb1ccc41d534f8bc21842993c0fb0a314c56080837b82a20dea97cc52531f12c6e3498b1aa5eb0e841fe904aa57f122c12086d4a0971e5c3c798e6a06f1da43855033835237f2804c6270c4a055c072976090970fec9b286ff109540163a396609f431d3c4224f8d83522e52492c7cd297a24927b6c5790b253c6639f860110693be61fd951a9deb1f1c3e28c089dd72dac1668b529dbf1f043e28c189daf1f2cada95c29da71a643498eea9d3f1efc74f4ed18d7e1dda759c1d51d5909be13784c49d6313d424e94dc9d3f1d1c3ef8e9e8d575b6c355431b8636570a757d5c309fe4c7a756c97f2cd627c2754c48908d13a9e175999c9d3f1c6c35f979b28a619943b7940710293a760898e998136062274bc4e522f93a4eae490ec9d030ffc5054e79892a5e82735c4f50bee4c52733d3290c8d398e2fc87d527c539661d687e5102d394e3e588349c971eeca404e4185ee1eec4cc4e378bea4ec2718c1cf2735072611b81c90556085a715c2211dad388e44788b72c05376604580c29aff050c09e87e32c4d35ce0d28d7b1cad35b640785730f59356e9358d55a24e14fc92e43e3862a0f8a6a9c9a7087a63c246dc5970a7e236a6a8c12b033d34fe008889d02f133de4b2862499df127c4c04ceda7365b4c3444ceb8c92511266dc7a93319334623e9922993308ccc214c6381b260c2612c7d52a9d29861fe962293e31edcabf49a78f6e4e0a4b4c7172ae51d9e0258766929f1f94ab4493d838e3db248cc7b51e3114ce1d98532909f0b5420f47fb85aa59ea3c2c71f0ee11df638a8c748ebf107c3ba83b32dd91b5e17084168c8f124c28b46458fce651a2b5c251187514ce1208344879305cc0cf4395817e2e1a131c3e5194107fe0418c2483cf5924c5241a983ce148c292864504c61ecc3e887f503fe06a42c985a307920e5474c8d5507221ffc4d785e110b238c4299856b0bde189427a8e66872b1fd413181ff0b2606a42d181e70c8a1f4429185250bc617ac71593331d2a0e5421e87470e3a65d496843c983ce148c13187d103fe06a42d183c917c915ae3a385a30fa20d44a82948910863ab4675878f19320804753923f0e364efc10e45339c62)) (q (ReplayFast.packedGroup 6 0xd24b89579188de5a04812563b84fa5672101c22506b6080a468c157059f038c46882ceaad3035c0718f28a97b1be4378963b297a55a43b854bda97a1bc43d08aff047653daa5ec2e10f361e4cc0b8815297a5e42c0bc3ad2d555fee34a869318255fc637c87032fb7012c02782c8af8f0d7c7b157bf8f361e4c40a881702d24e32bdec6f90de21dd407c962eaa071e6c324864b0f26540c40a57b38c96193c11b821aa8db51b47c557a18076193c326809b021a00babc8c64b0c9e08ec10d576181ae5d7c06155378f52192432787930dae0d1c1a4959b2a6d5d7e43b9745913e068a131ce1f04c6360ab9ecf611ede19d47b2572f8f261bc44178c1ca8db51b47c357298fb61cf41f79894addb08047e356e1adc240b2b5ad6b51f29569ead38483090240f2ad3d5a7209152a6324864d29515b8682086751f955b6e324864d0bc2113ab5acf870cea3e7ab4ed69d20a95aae325864f2dad408e81186531f615a767e9867520715a6e3298fb4ad1f415481486531f7556ce7c98f9e9fbb3f747ef55079dd2541c6c04dd78e061ea4ad94d0b9bae342c1f78e1e95d32ba4698568992d266f4b265687892e5a02b41c24729ed5a0612289a0aa371924327951a9f5f3ecc78284bb1f5d59ee7c482731f1d59d637c86f10ee9400e78690030976401ab38c6490c9a179c2275661adc23d62b27c29503e5591e14f8f86ac8708dc9de563b8c96193c17782e1043158e63cd8793102d09267e086751fe5082e1058248ac47134c225541b8c92193c01e823d283607cab01c64b0c9a15f42344fc79f4a194c7e355b58ba61852ad9d81b07c156b63cd87a90c96193c1c1899d2b8d3e4e7c98f84ab3f1bc4b9455978652586aac8c7a90f260d22ac7c03504565a4aabfc3291f6955ce17c88a89fbb3d1429f8fdcaadf3eec7f382751e3955a611d93bcaabb1924325807f00fa1b3aaabc4ff1911553e0c783e0aa9b1d547f3554b8f361ea415b82b3070154de0859464aa3708f40f9550b9f3e5cbc7c4550783aa326aa81c817092e512aa7fc1132e7953e6249851ca9ef12544d054eb8dee1bfc3b8492d821265dc49654e18c16211aa6cc0dd298f05440d154178926505aa60c3c717f952569088275216551163e585f50f66126c2d396aaa77f126c3ff538d8d8e1b240435361a1ea13b496b5307a5c24b6c27290f8a5ef1f8c2e052f580da01c42dc4e538e7e394a58dc70f16354afe03680710b79470e3a587e7322d401635a991c9f7b00f4bc8405589125f1c02a4ef58472085a778c04d00a216520f3c7bf0d62079a13fc27f01553b7e04599049d97042ca9b4e8980a25f6a735cb9b07ea2da26e8cbf10bea306a6d1c1612af533063e1882e8f8b1cf43e24c6d84860bca3ecc48708d11cee3ec873a987320acc9485d68db71f4c41e44c78a4a53fa260c4c70db613024d0c64b0c921b424b6c3f12d652506a04821891870ffcb4887eb02120e84cdd834726664d6a3e3c641104a0944aa5442d8d1e1a2421697b28f8b0fbc46982011f7a0a923e0c24707791e6612081f28e771cec9c6478b905663b236bc109007a00ec1a5460991de1e622cec68f257e1a220f3c7e70e9619140f38688821304243e2859d0f8e2e722cecedf0f8a06a497a8bb28213268476f878b0b3a042477a87c50f5e1e3c4b686090dae0f1c2fb87c11822368c46147c18aa21d1c30888428daf042430487c50f1e40145f946098f5e3bd476f878b02121f143c78941078e1824c7094950dad18262ce8ecb0f821824a8149418f5e3bd476f878b0b3a1f3c08487c50f1e17dc6218ecb0f821d2ccca88c392c639ac2f086d68f8f04243c7878b0a463b7c3e7859d1dea1f14cc583ff33764d842ec8847108a07ec09685ef0e5e4fa44a0897b0f8e5fc460847c79d12642c74347c19de225b4744478b9dbe4bdc3e293af0f151aae32086aa8f174bdc3e28b9d1dbe4bdc08487c50f1e1e2c3e093bf1ba11f0608487c50f1e50a460a478b9dbe1f443e0849b078e33040848ef50f8a1c3c34e873718724f944d6896f0eb20b343c583fb2a0e31b23e0d30719820a6c97b81091dbe3bd43e387c10f8a1e3c294860b1096210ca8288470dde1bfc36583ed1ba22e7434e81a9175a230c1008c552486470c10e4b8f974a06a45c753bfa8522ecc9d7c1a917393be63c793349c332e9c0d48b909ba337440d48e1899834bdc0848edf0f8a1e3c99a8cc103523be46664e2b808e38aa97bc10907fe042476f92f7078e1e3c423860b260f1f145f252f7a60e4bdc76f85a302123bd43e28bd917e62f94b4e87470e96305460887cd188510ee21d86a30ca94bde3e292f70be62f62983c3ff02114bde76f89a12cae4f344af947b09f604243e2998b182925b63e784550e7625b297acef9021149fe0c7841e879f19041e74c758e2a31d44d34f198e426172084c1090f8a3072713c1c504d133ee264876e99bf06641a24b5f8e425ad2552c76f0ee203ec28b49778f9e5302492c3ff2c191b5e3e28bc68bb30ffca0442a78bf62e8a084c2a7021225dc76f87c5124a666497a83c597660fcc5b542a7878a3b7c3e588211dea19043e287af178e1c544d0873f31c212749ce8c15137e0a9c7d689812976337c1288b52878b17844bb410992ee3b7c77a87c502120f143e58c110d2a4f0c4df89bd1f5a2574a4f93172742) (q (ReplayFast.packedGroup 6 0x3e9a798c64b0c9e086414d96ab06a240a44578f311e823c147af8f251bb24c4472b4f318c92193c0f997371e3259c4b77406380c6017c10f86490c9e3d0c7838b032de207cc18c826b1e9d35ce7a2800100c6017c10f8eab205252a43d186490c9e5c147ab8d732de207cc18c826b1e623c6c7a7d5e12f293d36076985c9ae7018c02f87a316065aac1a883711ae63dba7a2c0011d5640a4a5487a30c925c1c1bb8b0303265aac1b88f3d1e8a5c14ba34f45ae0e2c0cb55837100be087c11698ef1f623d7c7ba86232f453cf6824822d1f690006000904c9e5f4de41d08eca800340a4a5487a3034254d40004f1fafce217a000d029000212d4c624f13ae020b54adc4001a05252a43d186490c9a3d9481494a92b4e3aac7a897a100023ea43d1815907163c4c7988fd71e3a217c0348edd125e5e9c78f8f4d03263dea78fd4a91e3e064c7c14f1f9e9e3cf428484e50eaa3c7ca498f449e2740a4a5495a71d565e847d487a302b200cc43188a3035a1e8a000cfa90f4605641c59029295200fc324864d2dba113c03884dd2e163f5c42f80691dba24bc281902d1e265e9c7be80ad2fca0004797855b29fe3d9a7ebc033006a00c4c788efc9f533f24c6a96e69ecb3d4cb854f51a052192c9b887a3205252a482080e52e0a0564ad3903500923cc478d80312d253cc681486490c9a3d4a755d0290c9219347988eab1ea23d4c78d4f51a0523cc4755879b0f2620643d194a90c92193422784dd1e2a3c4c78587f90c46179c5fe4f318f361c0c3d486490de2192c327821f1ea208c4119822d044e3f5c7d48fc103ea07ccc0f804f115e3cc4ba14f51843e1924325864f1ffa08bc112822b1fc63f447dc804f043622bc0fa981f2b5a3cc60c995369d573aac3d197d5205252a4ad38f310f46037401890290c920ddcbeb90349e6340a4a548f311d561e8c06e80312faa569cb1197d71fe53cc675587a301ba00c43cd879310325f5481486490c9a3d947fa8f51089e0ddc25a902f2bf221bc7984ff58ff22ff4b3890289ecb3aac3d1879b0f262064bea90292952569cb118f650ff259c45fe4f659eca40ba755c7a32faa40a4a5495a70c925c14b9a96fb1d563fdc7b28377205d3d9611987a301ba00c481480492bf221bc018885f11061924327864d2dba113c04284b5015a2b44004826b024a07ccabf4eab8f4640a4a54970501ba00c43cd879310325f5401f87a70c96188c7fa87f904663d94bd0902d2bf221bc2cc98df2dba3cbc038808529fe5c342c896e11d5563862a88610af43588c8144f658f4640a4a5480dd0c965ce4c70808d0062192432695f910de3d92b9ac7a301ba00c4bea902929521924326844f06ee12d40c99739011a02b443797352bf240bc311902cae6b63bc11997349eff08c4114822f1f725c1c7fe4f31815a5f940468f312f423dfaa72c6f90e06192c32782390432086c9a8836d01f653927d8c64b0c9e5c1c5818fb10436156c1b88f5eb1e33c14b838f0ab1df08cc1168ff52e0e3ecac76c6490c961a7434c8b0c9173013445c58e581c603747844f6982b2052c7b44fc98092011c7e457d582b25f1e0ab8ff6a77b087c9de8b02ae93640cba457479f0241047b796db31c95c363cd87a90c96193c10c821b057a0e0ab6dd0492e8e40d27f7cfc12f8e3fba6bec64b2e1a35f4bfd869d1aed3d96bea844e8f471e8c7d1902930ce40a4bdc902931da3cdc7b281b72db535f63258d7d2e195b6e07580cf0f365b6c99a86149ecb06dc37886f90ede516c82a8f652ddd63b6a549028b1d3012ca0758d38df21924378864b0d965a043ba47a38f4640a4b6e848d0c964dc481c84e5208938b63878e2cab971e6c37c84111089149e0a485269a9717eccb047a3a052192cc6987a326e23e523d1d0290c9219346a5848d0f46112c25a96232b963c426a5d0292f72066cb1190351a966312c73c8710155352ec73848101b6352ac73c64b31c34dc481658d3a052634ca549044b1bf1924326844f096a1374bf28f12b1b3192432598d8b06f11d4c1b58d98eda512ac6ac3712d55634ec698fa2af73192432697b8b1a740a423980db0c9219340cd844f1a97063c0cc98670c92193425a85eb2dba5ee404298d31a96572c77e58d38e061ea43c99731279e104c1a44d4b8066010c324864f03e6352c7bc8f0d2016403c7d5808f015a05541168af09a971e4c3d4834d1a960cacae58f04b18b1924326844eb17f21dcbba56238c964dc2aa6d0552a9a4112537c35b14dd1e8e324864d091a588a28dc51b0f4540c6c5f903f09ca40c27b2d04520a218748264aa1954263142aa85591ec9631681785611ed155ee0af957ab17f13a4276902cab9f573c05556038912580ac52c0dd2f45626e3cd87a7312b01340288590addf5bbc5fe55478096551ab0bc14b020e585aba2c88b2e8962462499710addf192432596ee9173042c9d44203829a0d6c101839d117223a2c44c10b2ec55e8602597a08fb3192c32687d8b0ef126c2d448af846e0acc9de443b86a20e620ebc08d01be02aa081c8a311ce2284457888302a600cc1158329024a0e7c1cc8007001e041408187d10f66218c0eb81db11521c5c4b5843aaccf1c54b33586d811602aac2ec2b7296d612631885b8b087091c40894f6b06b03546ec5831808e089c42f582f801602aac0fc7a90f26) (ReplayFast.packedGroup 6 0x10f438a8ead293e1954a03899b0d220c8c52c4a178cda00f401f8a4f15ca285c5498aef887a07541f291f694b357dc52c4ad98cda2c5452f8aef1d5a07547858a1e858b0b149bd82be959b295434e8a5c95470114a4b4a99a5fa4c247294a9195b24bfa547c5fb15992a2e3c193e294fb17d4ae14a6b8bf6394a533c641285d289613b91e08033006499b8b3914d63c2c512866d1642299c0ea866d164200f401f85eb130a2afa535cffb003301dc03a807300f22a8c00c8a8b08123c3c5338f21144a2ce433685eb0bc62c8455f8eb315e927f601d8039033d27560ab912e88d31fa4adb4019954627f400c89ab078e17a47a24019935601d400c80790c36170423489d50aa2119454781a914d62a44a678a7c9523168c5484a8f80f200642a884650b462a3c200940915322a4622a92d893ab2754a3f8a9093ab26ac0d489d488d326ac541807500e6005400c807700f2100499a94090fd24cec592846902822b842cc8acd08aa48d48bb835f25693d1654381a9153d3d0613e8a0e9e7f29ec0d48f37952a19b454f4a7b94f619b45434b378f9a1a649d04aa388064f5403b80752a4e0ef41fc818f08312a2e5458b3703522a8a6ecc08b01aa573c6ec4f3584a25142795c7b729093ca638a81d5316127be5338a510bea293a4f4d5f7042a20441bf49e792d20f949f049e383aa482a204c9e7010e17bc20489e91412278c2fd89ef0bb6280a3c5c7f102120c143c54f27887a4bfa792c3ad08393c8616a92ea93d317bc20489e7010e27a4504860113c519b63e1866c9e2316b44a74f018b5a3c02787c109060a65da785c2590e565c6a780c7bd3226205a4f3c5ef0812279c5044eff809e012c38486fd0591279e77f89e70c06279277fc051009a17bc3f885950a5a279430089ea924f5f942728926872f12141cb4efdac525754bb34efb8eaa12041684ea581b65f726e3c23708220dfa6d8c329227524467d692e690330ffca70405d8e2a5ada007cd73001e01740cd8f5c80bb003c02e8d73032e3e8a02ec00f032a244400780391ae60174069800108661e9c3d486490c9e047440c8db11e7e3c8c07f80db01b23e5c7c484932b363cf47a78f852b663e1c7c7832b024a5754ba84db18336003a488c00f033635cc14ccf9905323cfa40cc0390c9e1934aa342998a7e0002124c4331fb9003e6b9800108663c7406f8249001e3e240cc8fdc801f0a641248a7f0fb23c7406a8d7301a6000421986490c963cf440c800f06a25ecc2098f5d1e463e647cf8f872d6a3e541af855b1f223a9415b8f93296e5c1c0cf400f90323c7406a8d73001e22bc2098f22801f206414c8f3d049229fc3ec8d7300ba018402f80011b62104c7cc8f872d6a3e54211855b08b65f14488800f2eb936c640c8d7308263d7240cc2991e7a092453f87d91ae656b4bd98dc71b621e6c3c988191dfa3e2a6d8d5ad2f661e6c79e8793103229fc3ec8efb2dc619243258dc91b9a36c47a296da9dfb192c7cc8f9f2d6a1fe46e64efb8332607a6e3d5ad2f6651b46e38f7106b63f4a6e3d5ad2f6610447f74a7f8f361e9c77d859085333bfc78e42499e3a03848228efd1e3a037c06a80d309263c040b682491e52012c28e82990dae004c06546d78df21bc49c6877084933c0477e8f1d01aa034c7a1841314fe3cf4ad697b32e7a09246e38f351e5a19d47934249af661ea4324803d00761b5c7858f4504925c3c52a4f0b8f521b5c01d803d1fa24f9c7fe835b148529fe79e84930f5219243258f0b082656b453f8dc7007a00ec58586d714fa29649f380010866194c7e3934b06b63d7a6e3c04b02da124c81d98e92bfd29fead680010c92192c7908f351e4e3cac1ad8a7f1b8e29f4329903b047a3c92785c0010c92192c4578f4f1e6a00f458586531e493c066b98fa29dfb3c7477e86371dff03848224efd9e3a03843cd87a71dfa16447a190449dfb35cc77e863b1f453bf678e80e11ae6000421987010de213847cb8f67207a18bc81f8559000219245f0843d17713bee24396e49ae7018400080dd01ae35cc79b970b1df63cf44578f1b1e0e3d0c78884230cea3c3c77f94911e02041c77e8f0b08b6583cb744f0b9e863c442a885610ab63c5c78a8631092605a42dc4efd9e6e03747878eff00c25c2c06b8efb1ae622bc7838f3d1e363d0c78886751e820004211804b01a61ea432587931dfa3d442ad8f150926504cc0f8f0b069656b4782832906b6345a7a8d7c313453c3e06e8f371ae65c2c79e8f1b01ae3bec4578f071e863c4433a8f41009653fc7874f4180021924325803d1e822c2a787cf3701ba35cc06b8efb115e3c1cb858f3d1e363d0c78886750e061ea43258f011e1a0f845d683c31e1e0adca3e4f418ca63c1279bc0d71e823cda7a7c04f2f66504cad64f45800210cc81186751f8d3d0e325864d301d3d0604993f51ae53cf624a98d89e63108c22b4eabb22a04ba6b9d8e52b9255a21b6c47310c9018e23b8864800340a4c3390292f721924325864f1d56000410f806320923cf4118822703e63f7c7e6959b115e5aac1b698050431018e81486490c9a3d4c03147a38c92193cb7f959b1605018e0008d73044e3d14755902929521e8c7988fcb0c46018a798c7a31e8a00046b9822d1d56087c1188f4100be40a4a5481a131aa54d47984f418e061924378864f2c9e)))) (q (q (ReplayFast.packedGroup 6 0xf265018837141a1d0401d803d2d223c3c4c2834507160f243e589b3150229ec50887b10e1e1a74166967e936720dc50683f5017e2a6c5098afd1e6d0f2601e803b14060d144c28f0f106e5a447fd8a0d0e8200e46098a1f15062a7412682cd07ea26cc9a083c89453042498c4837906e28a401c89d1148609d48534a43945220dc516c9d1007a48024e8c039007a51d241bca29007a00fc5168a0313a20f945318a431e6e0cac41b4a63945228b44e88a032d4e5ab4506801900ea01cc01c8013007a01dc51f8a39077a0d441fb989314860cac8f29083082646740a89369113e222c72b915d06e2476c15180c921b1290e01d8039007a448413e9068947f00ec01e8325064e448251cc03b007a47cc195913293a3280cb5689d0945b28b45014a3585f22aaa516ca2d145201d401d803d007e01e433696a727e64044900913d253e1ebc51a81d5087a14fc52392ab0bca170251ac82114aa2c5419483230f9614fc29e95ae945b5ab45068a29049a1d047878985150e5a3454f4a2b8f6200f454991dd0ca61ff2514c039007a267c4e64a2199f62a92506ca0d0212006401d803d1e1e4c645148a2b017e3fec51c4a0d803228fc5068a3527e61ef400c8a390cda28c403a803f00f217ac2f48a2d0b82126c21e92d0941b00645138019147e19b4518870f0e661d443dc803b007200f403b80791486283414782cb149e28e436a8a210f961a74b3f8a59864a36c2527c7bd2af1290e00c8a3f0cda28c401e803f03aa482c21e85eb1459288600c8a3f0cda28c438787510f721904410803b007a00fc03b807914721b543e5869d2c7e195c88f920912d614f4b314a19803228349e28a1093df1d1480249df84ba5c6a4c2c1091fc125b617b8a6686371a4412b421585c20ff479240199406006433689f280330c6c3de882f0e52277c10a85e306361ef42f493f32a4e10f44b689f9003220c44c281d514a227bc9c18a4e930b10f454b496d86361ef4417872927e63c8450c8a58842b085479b8a9f06363fec5228f0b1426075401e803f106f17ac4c28a8c842b08545014409937e25bc12b4215906e0c6c03a807700f219b43de8f0b08121d4410a8a11129e0ff438386cf0bd24bb44f4857d0b71085641b84090ea20c6c7fd87bd0cda004c03b80790bd217ac2f1882f0dde1bdc4b683fd0e0e1b3c10a989c92db006453d8a4314ea29a453881d50bea3ab2204cf0b06361ef420493f31566287241bc31b1e4225b441b8a212d4e287241bc4090f6e190456c80190fae00ec01e82511566298c1f281d5106e2adc29e911295672b6418d803d007e1ef441793f30e5229745778ab288130c6c204866d0f7a4fcc5874a95821253f24b6cf21063625b45108ab90f7a20bc3948a15087a17a450cca150ea201cc01f80791432147c27f92ce92db2b6400c873315922b6400c831b0f7a20bc394896d0cda094400c83f1104226fc4dd93032c9a2954523875315292b265648a6295b33fec18d4ab9944219b450d4ab79442298cc3199bd25fd2abe3998758952b178c5274a178f6e13123ffc9570f8d17361fc841a881300fc58e86fb165d0c6e204831b142e3c2c2f58a1488130c6c50b8039007a2ae451082590e5a0b54149431b8636280a1edc7d7106d0c6e50b831b0cda2c542048a55155e0f6c2018a9507ca17943368b1500ea01e42e0849b25550f6e3948f3f04c20fe41ed4409aa4e3c3c79f431b803220c455b831b0812173452385df0bca27ba2e6c7b100321f2c38b866d007600e401e807700f25ab41a285cd0daa0e2c399869d2c7e59fc13982752149102600c8ab706361ec401d803d0ffe17945238345081217323ffc01900ea00f403c85c1093640242e68ad924251736b5695271e1e2a040d48a9a88130e2c2e6431b8bd2075418c8ab700ea01dc18d83bd00ea00ec01e80790b82126c88d91fb064e47ba18dc1d5156e1c5c00c807500e600f403b807908120ff4201831b0ffe2acc54d85e507ca170424d91fa8fff1ec400c87cb0e3a57141708aff0d22106c20b86570c760e2c7d6849b135a1ffa56cc1d5003201d401c80790b82126c8048a5d05c242d413a926a956f17ac55b4acd8bd2170250bc01900e600ec01c803d007e01e425a8a03142e2b9421e8f0b159a287c5418ad92a4e5ab454e8c13068a0fc457385e92982147c27f90ad04fa481a573c039007a00fc8fb928d213e10349264ad9887a01d401d803d007e01dc1de8ae714bd2b36785843d142e01d401d803d007e01dc5668a110352284ca9383bd141e0e4489591eb065649ca566c43d142e006403a803b007a00fc03b8acd15b20ef45218ae783aa47ac88b832723ed2b6621e866d007200fc03b80792d5a1b5456c8a80959b10f43368019007200fc03b807903522b34a9396ad15361b5456cc7330d3a2b9a566c1a9087a285c336801900ea00e401f807700f20ef456c8a4507f252943cb93f30daa2974566873315cf62d4857827725392b6601e803f07222b62572ca03142e19b400c807500e601dc03c8b151e7e0fe4a52879727e617a42f18b0f2982126c57385f51d5d2b660ea91ea952700e401e803f23d6425c13a924694b33c2c50e4a1780ee01d40398079081219b42f18f0f15b23c2c2018a1713e601dc03a807300f210244bf8953126a25547d685250f6600643e588210c82) (q (ReplayFast.packedGroup 6 0x298e3c787950b21297e028804d0a5a1f8c2c84a5d80a20134296974c94b325fcb3589a6869704241a54a558af2547a528d41530ed291e24d8bfd0b322f8a522c10926f1290e0b097552bba04f40a185872c4d28fe38f89ef2872192c06694112d5e00640e493552d7d28e613b81d69463004c9984a2da8c2033c065851d0a2e02743a498209457352ccb085f317e9289e0098e788f1b1584bd145c58a4a1f5c39983f12d961e34b3789bb280620f42e283d2943f00c478f4a1d81ae5d2250dd09b21721fe485a4a1990fa243c062800d08ad285623c803701ca055c42f452f82d2123c2e085b9101e202440897d90672585429797e2942766c430947058f9e1cd422a86990cee1c142774a1186fe55941c14a0f8c062f72506c0dd2f4d280e23c8481259127e6c0394ee93bf1f3c2cf93e493a31cd44b7892309ee59a24cac22506b60e74bcf81348be313fc4ca85f1279a257cb1e42818e2609341668280930b47dcb2f929c919b004c3d2940b27a50d1e08483468eff30045c983f117511c6e01a95868cdb126ca6085991bed153e0a781308a8f1ef4348869310261f845d643c98a9e1dfc2a3407984c20b0203bc013010e504c122881480eb004c07d80a328262052039d1ad219a13948d5403f8e9a601cc5496d3314d00f638d86bf2c1100ee009804d1d4500e61ab8e5680331c7c3a2850b0d6e1dba00bd0fb258a0a8c9214015ac9a075447693008027280c01d803d002a3f6c03980152d4e006403b87bd105e1cac1798013144e283c4ef89f8802b0f2401d803d002a04241a29977130a559c3cf86ef108a28444214015802617a43368075007e01e452a8a5114be17042d192d1087a17ac5234013879219b400c807500e6004c00b803d007e01dc03c8319002a284c01c9201253e0ca493c83bd33160ffc36a9409252e4ac410c86532456032451882a321d900e6509801506320f24336801900ea01cc01c8013002e00f403b8079141a0cac1de90830fd6662c1ff86d528122114902921704321bbc37f91db2e36032411382f321b24794150808b13a22332509c01506320f243368075007600e401e803f00ee01e48a2912120d244f413e8a0d077a1faccc583ff0daa21148a886ef0dfe194cb8d8a1a9423103c9954015863200524fec7eb07fe211200ac3c90fbe1ef441786ef10862114b5385e90cda006403a801700ee01e41ff8217002a103ca2f88172a8a173e2ba85b8802b0f244da801500261f7c3de882f0dde211442186f1104e005c1ff83170f5a173c0c489fc941b28fc51c49f9807200f44e647c584a61f124f9c7b92a310f261e489f30bc62bd24f9c3c913e617ac55f49f3879217a4583866d16422b544d9c77d26fe595a41bc2010e751a9638e87470ee11a0e25193892cad0f26501866d106e28343a086830d4a1cac52792eb2e36304c58a82cb04ba1c3c54e83f307922c94349963527850f2650186a5149e1a0c1e48a5f0e565c6c12e8a9d05f228341f9866d162a1ee4320883718261c3c37f824b25d60b2c3a0882113664e7c4df89bd31b6266c3f6852315c126ce50186a5149e1a0c395971b04ba2a742f48bfd141a0fcc3368b15106e304c38786ff04964bac16587410f92636c4df8a8f26c91a9634183c9140620dc50686a513e6287c4d987bd007e20bc4fc929e93672844501868313e6287c3de8a0d106e0f243528a1d0e1e26cc4ef8741007600e401f8325065620bc51c9069228a1ca41d68653142a286425d96309423280c34189f3143e1ef4506883707921a9401e803f241620bc4fcc729087a28524f9ca0d106e0f244d989df14061a940ea8a2c93bf29741668a0e936720dc1e48073003201dc1798039007a26cc50789cda3ca425413e9254936701cc41b801900ee0bcc01d803d23ca449c19592548d4b01cc00c807705e619b401e8b0f1436295416691e514224952341c3c9140619b441b8a0d003201d40398039007a01dc3fa868306a20ef435282f313662c3c50d8a55059a0e4492291dd04fa422a4d9c837141a1ec44d989cd059a61d450749cd80ee01d43fa8351077a00e401e8a5d143a07541c891e704ee41f24d9c073106e006403b82f3141a4f144de895d00ea1fd41a883bd07ea1f2cc418a5d143a0e4451546a58d0602fc50683f50792280c39592eb2e360b2c12e86a531063cda341ca030d0626cc39589de936726cc5018077106e01e433687f50daa1f2c1e48a0d0e82006403982f3139a27e44f94a11807600e413e832b20c127e601c803d0f621c3c34e91e32cfe424c92983251e81273641b89f8936720dc4fc82cb25d6283416689cc8d0701dc41b8079140619b43fa86d50f960f24506803b007a1a9434182cb059a4bac55c8a13141e1ec434e83f3146a621c1928327223d1a963e58a030cda20dc5068b0f1536297432087b107e60be4cb689bb2d96178c575468380ee20dc03c8a030cda1fd436a83c9141a1d04352872b2e36092c37f89b314f63cdc1f98683137e26f4464895d0bd20a9457b81fb166e2c2c3f78688936701dc41b8079140619b43fa86d50f9628343a0803b0f621c3c34e98830eb259fc1f98991148a242452c86568d4b20dc506801900e601dc17989b315721a9450949b380ee20dc03c8a030cda1fd436a8a0d13663cdc52a83f314ed26ce01e869d3106478c1f981d51489) (ReplayFast.packedGroup 6 0x2f8641198a097a3595c7414a7194e255da2edc73309fe1c342dd89bf12de51d43ae42578e522efc3958b4d0e66208438682510bb62fdc27f902b19022e5412b8c03131e263497989b717a21e042fd93e28bb7176c5f58729177e1cac5a6870d20561ccc6408b9504a2127c8548bf7269a2f847888c070f964ec43008bd0a153127c399882109fe17d48548256a0571cac5a682510e522efc39988210e1a17a45fb84ff0bc62fac24f85f5205609dc3ae90a9a86e263a601c729177e12745e842578e661d7412b82cd0d222d94afb8c030d32301c3de87069b67020ca8a4323924a36ca18fd0a9063e0c8c89c50a9a23a0c848fe50a585f2299a84fc15927d9425e0a581a29ae31edc3dd8d70a127041c0a583c327e2068a574cae907e20fd4652508b8202565a654cd6119520fd468850839b9a0d1c1848216a0fb03fcb92506989a61122830c03101be2192824c14f08ea156cc3b4e15829e16a470a854ea07f0384bd3503b8f9617d441a4a998bf62a627fbc73509f63fda36fc6e30dbe671277dc6490f7e1eb2727c30d0f7a393cabb4eab803217d4a764e8d803217d4cb94e8794b253d49fb4deb8e4e58226e6c305068d37061188efa9b57088c711887b018600240058eaa9b4f05a4bd54d4981aa640cc1a4ce787e65632373c7d70032255c2fa88210a4a171c37186e7107a39044dd4ce387f21f84a808797102a106420b86bd0d763702649c7e10d6228ee3df881494431ef435a94112d5e645ca2f8813092605bc03a49679a5631444b48e1090770b7c518877b8f7a517c40b8a9308311316854827d240500662fa89c110761d044b393cb1442545c36d88f50c36170c00c96a72d5a13146e68d792c9a324a262ca210b86186c2fa89c10db6545c9e58967107220ec3a080192d4e14943bd86e30b8e254c49a98fd0f924d9447a8a3b1a92338cb2685eb1b4e131200cce8d0bda1c7c74380cd0032339a6d3cb9b14c22d42510c9c10bea4d949e58bd480331d344f786b528720064a109411144207249ae44c58dca1d042624ce39bd65a9c6f64a3b8e8236ac51d84031b4e5a9c6d44a3b99c65a9c67244c5ad4e57d451d8cd9098a33fa6d5d2bd080636aa6e6c5f50db6259c68146db8e721b6a681cbad1a06100c6e64d498e3a5a9c41781091a91324e999871d2d4e20bc6e68c931a0604241fe987c924b17bc7fd89250be62f4a814c2353219408e04b80bca00b125428f4ffb8be617d45ed48018f625a2c4004ff78c4a64fc3ab4ff5859a62aa677c82319dd3fce07d89cb088e14727f7c4a908613f861ad96169fbf0feca194fdd836606bc7a04fdb8fc616b4a294fd7a42e483433a91da9f9b1f7c40b466f806200dc24f87110cde3dd263ec9b927564e9a301c73908aa180c63e4fc781e60bca7d8c5e914013e4e9b398a28e770fd439d4f919022107a7bec3b720390f2601b803309360f227bdd66525fd3dd629298fc9ecf0cd4a1882829ecb041c0bc4af186b632420ebc0df04462bc40eb4f5fae420cac459888715193d4e111835b064e586a009c01329c91b5e00986d69ea3004cbdf48b9802622e27a7c013282d3d16009981a9baf004c6eb4f4180264e32744c0131d113a7e0098e9e8ef3004c3bc475f80261d7a6cac0131b2912be00984ae9e7f004cc7544638026118a544c01315113cde00994229e63004cc2f425f8026097a792c01330493c86009941282ff004c0bf4f1f80265af2051c01301453c3e00996b89e17004cb544ea580265682751c0132a5939e600994689cc3004ca454e4f802651aa715c01328c937de0099400875f004c1d74dc38026370a6e0c0131cc136c6009903a932f004c4cb4a41802629026b6c013281d354e00993b29a97004c9d44cfb80264d4259cc013268900be009802e810f004c0434b3780260424b56840f03164c343cf9539102a05b40d98a0727191cee100873a965f429c13a9200964b623c54f89a4964320a4cbd473b8e764eac61249419356250258ec0130926501258ac61b28892c3e3f18d6c96171c5c6e04b078f6e59da1b6c04906d9131e41184c696030124c1b4203844a080a496c30712591b7601a8e2a8c13186c304426f8dba09ba4b0c82312c114bec33852e95fb010c75248198fd220624f3c25113cd2bde4188d4a885b1bf42164af58f6e501a577c7151aa52bae38a939085cf293c1734aab87ca2aaa573c71531612a360a48a8c95cb0404b924ae188e23cc256cc2212fbd11a6306846891871fa4a704311860a230a09dc31102750e9608483a495ab0424a894ac98212605255fc1092eb52ae60849636869b04241a648b5821222d23c8c7910f261e543c783389243059c0b4881a915b1edc45647cd8f9a248255bc82331812ace398943c869304241a44aab8f722c02552c82332352a7e3da965a8ea7208c3a94a9d8f6258fa54dce4f00012a5e21397b69527004c24b824520752a3e117974e951b03fc0924a87aeaa576a541c1092ec92a061b894b086db03941b64a7b8976283253bc14901fe158450c96f694eb29d494b93330bd629dc902989304e6495cc6180270046113c9598a7b1a5210f468f4a7b864a0cac93e9933228129de0fc81f700fa08f40129257017a4ae253ad297266609940fb9893032a0f741ef879714e31bdc41746e98dd61ba44118525098e670a534c7ed322d))) (q (ReplayFast.packedGroup 6 0x383c6e283ef19f92f065e08cc907ea36225e0c3f307e232ea57ed201183e2ad454ecafd156a2e22538c3ed3102105c20d83b907760edc1d681b3031e06640cd83df14ea1a245388bc1153a307e5ad8b171946307c0ea8cbc953b2ad454e922a97832db455a8a9d2246422490e832b04ee30ba5b6cb6d162e2d6a5b6cca3183e0f946594b1787e22db257ec3f517692ad61f983ef173d2a765d68ccb040232940ea8c3c8d131f84c8b868f0d12122c5184a75843a33ec3f086bb162e1a1a538d20123b647948c3829d07862d6a33fd88103f2597c0fb8363077208f4383826523750d8eb6981f905b60b02140ca4f050226ec98183632c9a2d1a1b1c281137e3eb43de836305ea0bdc5388a751b0a19fc3834a759f5a5a9c3de88cb2a0220bc9998d9b196a1bbc6cb8a9d14523662538ca4f189a232c61f436386c6293c5a34363850226fc7d687bd06c61c1c465867f8d2225a4538436386c62f04140867f137e23247d68319149e28a455a93331b2e644453a83f919a92ad614089bf1f5a19fc5148a71a666376a33fd6a717850d8e14089bd11c226fc7d696a70f7a1f8433f8a711bba391c33388cb12d220bc6cd86910dde517c344838b03f60d8a33fc7e10f7a1c8c64986b1075a19fa538c7130fc20a044df8319149e1ef45388ddb0cce1ccc4178a750dde0fe466a82cd049a636a538c7e1050226f447089bf11923eb418c8a4f0f7a07544b48691105e1c1ca2f86ef07160ee434481f903f6264c53883631b0a32d41fc920486c71f5c1b14a718cce378c99b8cc492c31a4cb4448cb8f7a29c2140cbbd176e2584b538ab50f7a0a0439f85fb26ca20f43eb8d9b0e0e4ccc34896891c8d0a06b2688f512ae5a9c14096570bc638e2140d64d11da0f9417c87bd0e260a043f194a311964ccc72648cb8f7a0be41f2964d11da1c4c3f194a309f61cd499b88cb19aa1c8c417428189f61cd4389964d11e625bc4bd88ed07ca0be43de82810fca1c1ca5186910eb60b3457e933707fe333ca0489b919ad2bf63488e331c9a26e43588e5485031c4cb2688f1127e23cc46088ed07ca0be452787bd1842368471987dd15fa39543f08c252946337472682810d6238c2612c3190f7a1d343f094a31c9a1ac46764c2189f61cd4b2688f1127e4cdc4658ccf196a1f7457e8cd72a0a178c3084afd8bee115499248cb8e265934479896f11952ad65db8ab50cce2e8255ad6a7184a1cfc2fd9365107a2ad46ee8e2f0f921f5c7278d9a92c35a9c5278c5d18be2584626866726ca17ec62c4961949e5a9c62f87bd105e4ccc3868b4d0bc6190462d8c592cae17cc4aa936512c2319499b8c2095230be4b44964d0d2223cc478881b1f5a235c1c58a90870f11e41158153073e23a4bee8afd070e0124860512b84665e12477c6370c8d146e477851aa23f009c016826898d317d43008c6895ef2bdc2fa8bcca23b021404085b88a37146c3048ebca23726f436d4ccb9b16080466551178ca611f4ad14d0d837e080a652cca50402343215dc2bb28c21c2a889cc4b07de30aa866c3f307e2307a4f4c37f13d208ec36750b5a3ea49c419491349e1f0c240f941bb898e254a0dcc1bb03723c3c7a085b30c7a1de2787c1bb03723c3c7a085112d7542be28985111462206c3b6841ca15b04241d3881494531a4c4b446679452199c4da8b9f1e2356141d08f10a15307cc1d981ec945317a4514502b8e7a65c2788c19315a928a62f586672b1605cc9998f110bc626d40c98a29039e40ac7678e5d15ce3bb2815c5eb0cce562c0c98ad5071628a40e789b502e64ccc2f187d11ff625744d689531f5a40ac71e89f11d8d40aec5b8bc89ff71ecc9df46678cce26d45c34f118cce26d45c383072b16064c9864ecdb26a51ea6e9cbc909fe305a601cdd31b4213fc6e24ac3a54a4524195920e9077326caab8c648ccf4ccc2f189b50cce2fd23bdc77b082d199e41d8c030cce1ef4417870d0bd6293cb5389b50bd22d5441187b90c8207545e4849f1baa27c47708cfd12d6093439b885c953b1f847d688c912d22a74a94483b9806199c3de882f0dea17ac52789b507f254049ea82650f3e1eac18a8173261606040c7841b16aa07545738ac3005e20eca5f8430980726d46054a9d953a08e411d8814953b07ec10b899307da0992333c5e9136a178c54e8ec70bd639347768ed90936199a54ecc03153a17ac4da8e5d136a178c767849f0e560974c5c895512fe17a4647cdd129812a763208c032ffe178c4da85e92982323c2f58f11153a38f472d88230a4a1a745924a9d8fa20bdc3dc86410e56097454e8ecd1046127c29298b911552a7638a87d107221a74c3c8a9d09fe26b40e7896f32764eb2788cdbd1ba63684292849b326d323e12e82eb2b32065498d4c038bc626d46018c8f1d8e07544da85e31d8e17a42f58ebd1c7a27c44b9891d0efa39d2647c9b5191e3bb42f485eb1db239342d18666991f1ee43208c8f104614942f48f1109360e443e899309e231ee460181d50e2e26d42f494c11baa17ac72e4dd58a4a127c21e89f11d5a3a0c4b9861d1b97247425f4c8f8a4a300c4da8c8f0bd2372c0ea8dd50f76126c74185eb1b413a0e21e948313e1323e60189b52b0a05cc60581d515ce32062f58bc8980726d464f8c030bd23222601c9b5191e178c63f861b0bd631947fd849b27ed) (q (ReplayFast.packedGroup 6 0x13fc38685bb0bb61ccc4df8b2f31751b966df8a911da90d0612883408b9317a41c385c90d1320c430a45c9ad4e17a43de85eb0a2a063c1c385ef2666080c527831f077207e41dd894f032a05cc12b882f0e1a1bbc3338ac3266e1f7cc4094a110264f5c20686110d2203f459c8a750d12164429085c912aa25647d6896f28061b944b38b4d14b2080c12b85eb149e0a0461849678a2a259c5df8afd16c92efea4a875a95fb0944b2683d30f120bfc55b8d0e92cf2e64a91896704a20f4a372c6e50e622e64a9183d312cd1cc639b87350e623382561c5e90c2a0e1a48fcac31dc2396c77495071ba920ee5279333169a1ef4417870d0bd65a9c41d8c6518fe10f4c5b849f123d2b0e3db87bb1ae91316512840d098a4a4a1c3c5e9070d289651290a295231ccc3eb949c944b2894139827d212128965129080870f063c1c3454d98ee3ad441c8dfa870f5a9c3de85eb0a2a20bc377948d2666080c527831f077207e41dd894f04ae1bdc37888271afe1534028838732c2146c61e91bf0fc6307c73d840d032a163c51896d501fa1eac04d81cd1d490e1e99985eb063e5a9c28a8203149e0ee40fc819323a615c4b5385eb0a2a080c12b8b7b05020e1c561454d8f7a20bc377948d0f7a20bc3788827129e0c7c1dd8d7f0b1a4ccc1018a4f077207e40c9851b0a9a474a41cc3e5152115362c6851b2d4e17ac28a82030a9a2dec2b8d60b25c1153628d96a70bd6145412b82811586582c1c3cbcf09ee2fea18fc94f02e6080c12b87bd266617acb538a4f0fea205c40d87c90fbe1f8c3f0965f0bd2064c0c7965d0832107c99e8f4d28963144245849505360fe49e386130a3630045b283872c1665fc6518281063e1eec1f298cf18ed0e1e86a910f233647148d8910901b60e1a101c3b70f7a20bc37b86f50dde4cccb5385e91572080c1a395612c8a0d141849539296a517c0c98129033206742dc841f20320914a2595451b2a2ce407680a484070edc55c85e30f7a17a499996a7149e1fd49ad8ca50692064c0948199083e42a411e801f037a1534383945f10361f7c3f19839163a16e46268c510536184c101857115f9080e8ac91a1040646c22b8c0e52482465c9448fe1230115369998a4f0f7a0edc6528349033242a4016841f047a4d6c55c85e3105e1bc437796a7104e153440284970a6e15c4aa2454d876e1ef45279333194a0d24348811f039e178c2f48257105e1c342f5953b2a7a550ca9c87c90a9a20e45df8ec71d2a3afc63e8e6c977f2efc7468c0a9073146c3db8ca912d625cc4db893928ee20e45f3454d8a3632ac5fb87b7195225ac4b989b71272153421e8e430db638fa654c7b70cad32963cf83090f32517a651d29b227214fc954497193e625c497f4c5f84fa316e3298b4c98a301fc04282f2987f0fd45b34c258ab23852610d18923261d548cc4be9ad8a147a5a7c27521412bf6941917b040648e212bc3ed0f7a20bc37b86ef2666293c12b867f076e105c20c823d033207cc0e3834894e335ac6ba8d61270635024f4ce111bfe55c47058c511a5637740ea8dd484af095c1f68a7113d21ef42f1882f0dde620438693330bd65a9c5278be907da2bf45a78bef17762fd45f58b9116922de42dd87b7087a07546694b4f87da2bf45a78b95180a2df4605852505ee1f5c3998e4a969f0fb457e8b4f17162f245e18b7305ee1f5c39985250f6e52025a7c3ed15fa4e0c7568b4f03aa2e025f4c25707da2bf42f185e9266617ac5278be916962ef45bd8eb317ed2f765ee860884af095c1dd87bd105e0fb45388a9d13d2178c2f486ef31021bdc3788827184a35fc61f82b3083606cc6108a3097bb17e42fa8bdc989b16bc28d4c1f8fc6307a61fc5ef153a1bbcc40846d1cc2146c3f185af1026122c9c54c3d8c42187c96f4c2587760fb4c4082c11cc235fc610c5ef0a361f8c2d78c1fb2b2204a5c9c62122f9095e3de882f07da29c454e85e30bd21bbcc40877b0fc6146cb5387bd0bd617a441783ed14e22a7420b82db05be10640d78b93183e0acc2f186ef31021dec3f186130de2209c4f48d7f05361fd412b8c00983f3d3c802881a980348e4941920f1a1a45ea5c9c5e30f7a20bc37783ed310229c42f48a9d0ef61f8c30987e1082e0b6c16f8419035e021c0cd8199031e27a437b82c9043606f4600881b092a2e4a600c5e30f7a20bc37783ed310229c42f48a9d0ef61f8c309841705b610640d7819b0332063c58e8b938a36095c941920f2292464485892a504fa3bf212bc7bd07da10640c793d513d2178c2f4882f0dde620499985eb2d4e095c6e98c0084af095c1f88b6597522e8427f8bae84af2e645b2825717262e449c18b8a96cb30946c44a9d8dee1bbcbed49e9a6665a9c3de894f0fca0eb438394b50ef601344f44a718f7a17a41f6882f0dee1bbc99996a7149e29c454e894f0fca0eb43838419296a1dec12286cf035e29a42dc4a9d8f7a293c2f59333105e1bdc2f183ed15fa2a7433383df02e62db460f83f5167e2d745b08f2916c9307e5a18b9517223ca45c54b6d96de0fd45ab4afd876e337c20c4a9d8f7a20bc37783ed310217a45e08a4f2d4e17ac99985e315fa308460f8a9d16d9307e1f28c1e98432ba468c8ca91a2a343c6108d1c984b36146c38d8d1b1630862fa9382983f43348894afd87da620457e4bc19782) (ReplayFast.packedGroup 6 0x126c70a48cb846600cc0a995f8915b05540ac815b220d20ee01180c88f9300ccb8447c781ea1234bd6467d922621d2214c0fb0eda125428c4285838619f402784910cbe4d6c1428d5308511dee07f96e88e1b05b42dc46e5abd64c2453546e3810233a2344c1d528a23f544f8467f8b32398c2fc931e84df009413741cb8396086a2edcb7b17522d2cb448bf68b8b46041af92408b771f5c3e987d51b5d151e311919289830fbc1f98da088c703b40434387a3664a1c3119284863f197cb2f4317809a013c1bf426f80460c5a12bc95f0c4d08ee17b87d72901080e027823b010d00562f1801483db4a7cc8092a68377055c5474015802a4ccc5f585e90376005418f826f03da080c12b87bd105e1bdc99985eb2d4e293c3dc81d50982118cb0e83e103ee1e7c985838689830754b2688f31f5a27c2231c7bd105e1c3499985eb0b8a37ec21e89f109fe25cc484891d1272264425f84c127361b8c6f987e326164ffc94f41bb949e2d2400ac1bb03da1ef441786f7002a0f843cf826f1d0e00544da86670bea17a4cb041bb802a232c333826f04ae5a9c99985e9037617d45fb41bb9d1a1b9200ad333002a2eac0dd8257063e593447a8957002a118c13787bd105e1bbc99985e90a8e2f4476c4547a91a17bc4bf401583760c7c12b87bd105e1c34320854705f2593400a88f10f92131a2a3c1bb063e07543dc846304de1ef4417870d0dde3ab46ea85ef291a17a47074463837609bc24f8823063e080c3de882f0e1a4ccc2f596a7149e118c2dd86410f7207542e287330a4a10f44f88e8315d625ac2cb885d0502151c13891ff2cba26122e2c5e913d116ee0dd846304de095c9998e8d0bd2381a2a6d2b12cbe4802231c257063e593447a895711e609bc9998e8d0bd23eb4cb78f271ced06ee13784630b76171412b831f04de118c2a685bb05f2293cb539333169a19043de85db0fae06ec4bf45db988a1ccc74387c9293917165279333169a1ef43f28e868b77293c2f48c688a9b293c5a24463949e2d545279333169a09bc3de882f0dde118a18fc203149e2d041018b7904de07b410182570f7a20bc37b93332d4e0c7c33388cb07be0f843cf87ab062a2e0439987bd1d1a1534743949d0fae34522a6c5ef0bfe2dec7808b76863f09bc10182570f7a20bc38686ef266617acb538a4f063e35bc2f48d671d1a247c231c7df291a17bc743431f84de080c999831f08c615342f48d628a9b1904128882304061ef4417870d0dde14943db843d0ea624dc4aa854512fe165c2f7894f291a17a46898d6b05fe1712231c2030bd2349a18fc26f0406095c3de882f0dde4ccc18f8d291d1a4e0c69885ef29190c7e13782571d1a080c9998b7d0f7a09bc27f849f040620bc38686ef063e118c99b89b31a99118e658948d0bde4e0a18fc7370f8e247421e84be850307e4b2f83b9103509be10182570bd617a41408b7283db17a40f6817304061ef4417870d266617acb538a4f08c6153461a8d371ace358c1378667063e35aa137c6410e6662dc21e8ae7156e255448d826e8a9b118c0b982570a9a15ae2928eaa8a9b07b410185eb2d4e199c18f8d810ad6350218fc31f04061ef441786f10dde209c2a6456b8cce118c0f6831f04061ef441786f10dde4ccc527882702e615346ba8d31316e25542b58752898b4c7c9b2446383da080c5bc41ed863e4ccc2f599430b2e05cc1018257149e07b42f485bb050213142318c76898b095c2f585e905024ccc3dd98b70a4a254c49a8545087a2fda231c3871d690f5e0e381f6870f10f44f141ed870e20c441082570f7a17ac30d8281063e165c41786f12666209c23181ed11960f5c26285f517ba2fac5c887e305ee1f5c3d68521115913165279333040613142ddc1f9077208f493f41ed870e080c12b87bd105e1c349998a4f031e16ec26281f9077207b22ddc8310bea2f745a48ba717d61f8c2cac2f9002b0f9400a44c58b764abc2dd831f03264ccc2f59943149e0654b539215064a0cac8989067228657c462f914c88c716ec1c382570f7a17ac30d8281063e064c9999943149e0654101882f0dee1bc4377882708c6063c33f841908360ee41dd88090236062400d8b1d213a1724262913e88c716ec1c3883104ae17ac30d82810326080c9998a4f04ca07dc2318bdd227e4a4c262c32b2405118e5278203266609940fb87bd105e1bdc97d83150f561e7c18f88cb2ea6186c0c985eb3286065412b96a70b5e16547788be90ef6060484e83b908c64bc42e49173227e480c2628f5f245d172630d8af68b77186c34483878c360c7c0b982030f7a20bc37886ef104e199c1c3854d8fbe62041ff948d023618440c494f30aed0e1e33382570bd60a04999883b070e0f94128964d11e63eb417c88f71e4e3b1a1c3ce171e52381218fca4f032a253c18f83870bde17a42e485bb04ae4ccc2ed854d136a18522edc2570bd217ac5278195129e0c7c1c385ef0b9216ec14093332d4e176c7378c791d8225663be843d1ef5176e2f485eb031e5a9c28a946704ae06544a7831f070e17bc2e485bb05024ccc3448a4f0cce176c41283e5169a319c63f87350d564cdc61145db9bca37f42a38c748b774ccc1018a4f077207e43de882f0dde17acb538c331aae34d46888d591aba13fc21e85bb14e21f7cc40851526161034a4a92588b77)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25845f64f9b939e27dc10089d69f2b066c20f4c63a69e318a7bdc14902a645a2791d6471e453d4e39682949e9f052c0ab916899631d549624c7998f232c2794c35f06b649f2770d17522c20d548b44c6398c618ac2c94c638c56318a76ad0c321ca0d6c86d4c63a652318c99b911d1dc23c2406785c30ea2147c5de8da1a39e464c8be90f51966052c083808f1daa068a631c7512652147c88e8015266e1c34a6b8ee11e520874631841108262ef46d04c63a66e1c34a6b911d1dc2125c994816d1d12308c3a8851f1e12170c0678c629e530eb41ff8a109dc31f7cbb1951f005204541d683ff1dc1318e0298c21177a499c8be92d721ea4b3c083808f006e108c0bd889b113a214443e81bd18c6086491d4f0f891e11442dc87bf28593c2600a85ec9e030cac8f24efd88020bca779c2b7270101de07980769dd3425485c8755216528464d58a109dc325041c045bf9b6616fa76cc22f27d9147e249851e9dab4fbc0bd4ed381da01da760c6bd010d3ad68ea91a89d6703fc7a94a8f829a2a3a755c5d30bd936866d08b9c9d2b0674600434b808a5a4a0e5d33f03960d2a743c3491e1e0d126c6c7a90f4e36326f3cf2506912f3e0858de694ef43a495292a122d629dc89b4bbd999e2ef427b8bce951f0d6c5474daf8c963e6c7c58f951eba3e1cb5a856106b636ba655c0451955383e5018e0f2d250206042808086130c241a5407f80fe01ec2de4e77892e1b4c040c0810b7931de0b18c769ad753e42704d679ace35ac8ee822d2491393e0b783bc9c9b613cc6b4e4b848a118a66accd524c6449486f908d24be077c8b1428d8de21c0c14b4287850e0a343854e458de21c0c14a4e438dea548271fc6ef334933f634e86991c8932ee65d8cfc9c7312242354e33838a07da0c4d78b2f0e06221ebc3d72f123bea718cb8317620f945a84e2f82a24fb2707c47d08ee4b1a6fdce0f1bf644dc19491f89c2b473486884ed2391383e6fd8327064a4462353c7130d4d382e7698ef31dc9381e0ab93ea9bf747b4896832b24e936660128d989b8b00cc01b803120c90da611c8369039533266648dc49be74b5423892cc995701246554cfd99fa43f40a69106977b333c5de4d338ea265fc27d8d329acf35ac6b34dd38ea2192c365950a9993038c6644dc59992039c06f90769b7f009cc634dab80020a3c7848fd91fc6317c7d34b978aea1a3a4f3cb6f172e2e245a18b950d26279a6d0cda124f645c41ad922c9b4336848b3835522bd36861ab835f243d366e1ab96169b3300a40c44a118fd628426cac08f0189363608e8d4a9b1719348294d8981ca01140a597dd1f39355e0228d56940703940d288a3114a218c1b68a029ac700dc0728d6298f3038c63c4d8580de3cfa658ccb118f13606ba296e89977054465d4d75829666a40d14cb181ce32c26b5c231045208bc1a191f080b30164016846499ab35ac66a4d678686359a050c0a1005d0f5e1eb81f70c9e1eb21a1c21f06862f726b5c4790902496a6b3c22b0466478a6b1c4792d25358601b93ec84df09bc0c44d5d8cea345a6abc047008642fa6a9c04f046e021a6a6c55129bd30f6986879f2a7115c661e85709a6f08b411391d69a63054c0aa92869a2b038406a90f49a2708cc63649d5915a2752686c6f9108932ce0728cb299fb054c0a8814922a533b6859986d21e933a61e1925699c35c9c055808b21e1118e025846299bf5e1c05e4cd7a4ce5ea492e4cd5a4ca11f492c4cc3962e330a1cdc35b0735334e66992e308ee4b5a669c48108e64b72665c23d04860d12664ccc901ba03948464cc9a0e603848d24cc5998a332c6644ccf89fe13ec5db4ccb81c2036c82c4cc9a0ee03548684cc581ba039406b905c997b1f948564cbb82ae052c87f40e9809603a40434cb5aa1e5c02659c0d721e931e6ad590cb21bd06d62468c78836306c40da80868b7716ec41e4c7981ea31e2515c41f02da28aa63fc15118fd32c606c90d0890b014424280869957010c8604ca584ea316a651c0ff026531fe0aa814922ad0316baf80c498fb052c0ac910098f35e1caf340638092018a63bc113028131b6241971898d303d428f4a1591062852633c58502891c9e3938c4d8f7e4c4a236c7a105c211b2622c88b0b7215444d14add8ab62b72611c16d2f5528ae0d980868b93186c2e48a2b17b5307e23c97cc98031bc438084e090ff1394bba887f15c12fde14f82771bb10cee084833b0f592fa614498c297cf011c02190c897bb2f745f38231044648825f3cbdd2432089c9244bdd844a08cc117921a97a3488c111924a977f46c411291a096bb0c9c19591e8969757cc05e4b2f82ae563a58ac1631d112bf6243868695ef156cbb4960f08b923ee1598217846e085a1f3d8ff0786222447d83e69587149458a4ab797160fd45ae4a91864e2bc2547c29f1b5529de2768a76932b05344ca41df89da077a53ad30709d2138c8794a71a17a13948a349cd939a51d45974a6b8dbe5202520d50517592886246851e93e303cc6364857a15e14442898a4114620bbc20e47578e2225bc48d84bf10ae1d5a4f4c7e11441278e6a99352930b096432487270e1523363d488cc92cf54cc9e2490580963d3a0efc0d514ed077621188ff120a57f422c405f951a221c43888b303be077402f982e929f120c11987f92fd1247e083847f11ef) (ReplayFast.packedGroup 6 0x130666e84c11bc53c26194827518613bce37c86f131a61dba535c5f50a4a29aa516c0ef14593ba63a398969b7f4b6c9748675248102866cc8dbf0226028276fc49709261dca769c16932b52cfe24b84930eed2bee000847d08e240d2556cafb087a2ab252ec5d314b9270ea0189c2879b14949ef42e38a1a0f341288b3e85bb0b74171808696cf2ebc1f98b669d6b20843e994b927f1257e2d3895e99cf4c1467345958e2e165273bc5f517dd38e65e184f517a938564d98b4c9c1f000421990251f3e410478d97851edd381ea2c976a9bcb012c7694dc785724e026e2c357226537063f488469b432c5c6c5c3f516b53616211847108b535ee6bd877a9ad718840d24d678be65a8a46ec8dd183134de350843e99fb068c66ac89f1142222c76e95d7026133260a581071b0132d608396e8996317243124cab971a17ec5cf43839e7e0e0a651c0d70349249e239892694eb054453a4519860a14624eac15113a914c64118530962f0fbc58b49e98e3a27a263ec7131fe9283e3008a0e98c70ea46e34c238442574a610c14919452d1e0a88c7c8d8b123483441d984420762254c4a9334107ae36281ea955f1c5497c4075892601d250fc0dd143d249e070892694ef039c6e04a7581ba3b7a51dc7091e6117262e4996093cf32c495d4961a4ae45941ab924a86870d0c6b347bd9116227ca6346a7845e381a32bd6410cad14666c294e6810333f404044dfa73e4e9455742c18dde1bdc160442b84e609dc83841df847a077a0f5c1eb1bd50f5e019944083df1c3c3898b4c83bf3a1c0fc4081ae463922039cc6300e607bc2c98169308e5414040842b1c7229da040c073033a07bc03981690b26186cc23875118c6541473b80811dd20f5c75a8cc90326308420d841f034e0ffc727833d03bd0f5e35381ef98c60f5c2158073291a1bbca828e390ea21ef40f785bf14e9133e5e384f717b10f5e631948d0df21f7c03988290332107c156880f1f250ab61db841e83df06742f38da707ad077e4508edd139a5c52039c07318c6077a039c1ef0bce01cc0f784df0ea2146463184cf055a03cc5a341ef92c21d440f7496198c652343779549291e146421595051c7232ac3a88073147603cc0ca82cb12c2308c30d85b50b663ec46a980152b0610341ff8cbb196a02f41798025043e332c1229773298a279c5f68e0f00c237ca65aca071bed308e631948d0dde1d440398a3b0a3210ac0ca8961177a1ef42f685c31b410ab6a4382ad30152d1e88e80bb05e514663a8851903df3f540f7807318c6541471c95c90b2629de2f48a75922e2f6228cc75114ea01cc07a84930a3217ac4b0841f140e28c253ac01517b2318c53a80728f7b1ef44174a75aa0a38e43ef8cb5122d28ee26b906492c3066c039491794ea4d84983473181b6039c871407f87f65542039c0731faa01fa375c0dd015901fe631807f03bf3a04a8f407f98c6541471c948900e61d442c9807f1cee033c0f781de8d4f18e42c945bf89264c9a215cef3290e4e020efc1df14ea17a45ec43d381be038493341ef892618dc2df407380e60edc0f741df99a645f4859914b25ae4b840ef90f483df318ca4686ef00e6042441794990fbe552437c896106321bf437f9505291e1cc471c83ed0ea20d241a2881515aa0bd43d581c706164ddc1208691092e1b3c0f7865f07ae10c451d841f05961b8c9938e4b1dfa16e4662806b0c3600bc04480a502e61774a2b8cbb0d4e308c53b842b0eb606b44c7898d11424c0c48b8edd168e3354375849f093a0f4c6f24cd5898602ac13883d330122eb25a3cb4717420d045c54c2394ea2f6251dc7df00e6042482e881492c320a40b19798885746b48aa919f15e2442a07ec22b044a476a039cc63291a1bfcaa487df0ea201cc07e83d712c20fec206819f0bce178488e93291b7e3bf421596c692c31d44631948d00e60f5c24780fd083e05bc2f385b8885762bcaf48a3a87af1bf437784e10c6e3e9a07ec6fd0dde18e49948c231ad501ce41487df18c655241fd83ff085637143a8948f291a1bbc78480fd08225dbc2068cbb2a0a4cf400a8f4d20ca331471c8cab059605cc39883ed17b201cc1eb861b0b6616d42ee8d9919aa1a9cc2994c5289625846f998cb12aa25bc53a8d370eb5335617482e503110f5e3a88c632a92523c78480fd08225dbc2068cbb1e9a419466295051c7200541fd83ff10521f7c2158bd900e6068c4508edd223a4ca45de82f304d633b2039d0bb1c2a01cc66783d709ee5802215c48f0856650cc6687bf1b150f5e8e08cc5236e414a07ed0591e12318ca47954929421d4483280fd07f6107c0b783b907ae16cc2ee818887af1f7c7848c63291a1be441490592a0a523caa48e392ede0fec1ff94a1002a107c407811b0dfe1bbc14a88110ea241942f68f0f177a175466a83d7292a2d4a832c6370a29417624b81b70e1941660c78f09833e318ca4686fd20b21e542eb86391e1141660cf8c632a9206dc3ef870d092e3b5253bd2a114ee11c494c5053a19e41d449391b8a05b48ec1ad92849fc70cf4b584fd58bce164a631c62b18c5358e00096931ac611c48164fa7a65253e27cec0d701ba417a631c6110ba6318a76ac40f1029318e3158c629c1f32ac50193ed01ae3b526f9ca032d26383c6f94beda366456c1ad91a292c32d245bc8ba717d6)) (q (ReplayFast.packedGroup 6 0x10341f0953531023d2c7ae8bc105aa321a52bc58502850a66ba08f028493000421986f10c9e08fcc1d4247a07a59d4818879b0f26204ca9a824714ae5574a9c981716725bc47d48249053140f66b98f9701ce3e2256dcadb2c713e661db98d095b73e643cd86490c961e4c31685e7102639a412394af0a263d0cc08803b154228c4554c0010c922aa421e8adaa05f40bc0004f998f361e4c40b8d5f03263e642f48d5f0c360edc38187a907c25c1c1469379029e42c481e512d800200dc42f96931dba3e5c7b997d31e0540f600084331f1e400c78696f31ef13e660ce8d5e9f0f3e141108f869ed33e3c0ac900a9ebb0004805853f1e910a6680d8001006e5a4c14c424980023e94124414f9ed2053a796cf5d2f8e3e62021c04900863cb2818c00108f211ec81e501bae3e5cb27a5c001203614fc7a54d5f800210ccb304d0b9f0a3e3c7818c5f1f3d288e5118d0b1abd3d760ad81591f153cce8188a0f1e65053e7cc814f1eb93d8602380451ec144a67e582211f653e9611482231f49389e5eb8e2717194496b47956f1699443e37c86f1221e1dc24d0c07100de2682611cf871eba003c00080372dce218445d96b518453d8e7b18f8b029a3d727b1c14b02ae3d8a887d6830ee942e63a3910e999f4aec31192c0977b333c5de50378ec640da713cba3017e2f6a184ce27061209a25e8d0b917a142fe07b82f283eb38fc1478e43272e07d261bc37f2d9e0862551cc37217e2a8a88cc47308b253ec28351178a8e4652794d2311e5245d288ac4d70a29444e26b8ec4a21f1ddcb098774a05f11c423d902e977b2ef45fd50678c22607430a4d0d8e8e1852590c7e91a1a2c82702cba1017e2e2a260c77f20ce13026decdbd1c0944361138062a21708ac1199216a1fb00cc01b9144a17f49f482bc35f24450e0e3f8838299d733acb998d7c986f053461b4ea59d4a499a791cf231f113a9693090e324ba21fc8c44df18c3a49aa6d6c233045a479a62dc88f0a9d2d1e0198862944b4ab48fe929b144a316a4eacb4713a9341e2c680511d4931fe27495a8986f0d5c551457b8af6415a4eacc7f217e053c87e48ad93aa22b48854c2f9b5a37c2616c4932f91300e6178c37035230b2260c4c11782300c27f8e1b07de341a885d1af02a6055c8865109a4d208c4972510188fe140ca0f9100987700cc01b9142986b16c42d78086986730ec61a85f518653b0635d8ec096bb2d7488a83252251441e59c8590a1ff5cac87f510188fe16a26a3cd4732fd43fe12e872b1c7e390c3854d478c3634cc6a350eb82de16e2692c1d50e2e0a0a12bc5a704ad345e5d681a91a2d27a669281a91a21270e3a289e890d3255c434450d87e6270c2864c71923226f24cccd6d082d195e387865691bf08041fa87390c860bdc3ea8c7113325e0446f856106cd31c63a083f505ee54bc63850e9b052206a466c74d11993bde1fa8ef6a0031ccc77b4dbd9d9e06a46de4e539382394a613c25104a6309a75ac6431d6932363208c8c9def1f542ff949c9c17382c77b4d0ba002342a872cdf7055943866e18812a1bf209417c87bb2b6136b674781a91b59436e3df88128adb148c17b87bb0ad943563cf8816a1a74aac8b78559255d274638889d0a1a31d24170979aa19f28c420f4ce78e920b64c4b49a987e6339c4d450cd89ca0262547c0d9151d432e37a86fd0edd432608483490f3e2052861c7950f3a20524f3c9e724ad430618b838292831fac1ff8417070208dc4a04ef59dea406285fcb4718fe443285dc0332a1a2b9285cc225045e4872600c00108663002831c0330062418a84cc4272ef138e611f81f08a3b020c28e4ccf999e38e278dcf1b16d13ce684c90b88a8f151c8c24985930a096479c50998ae2426285cc57123a121b606f822f10d90f56046808f20bd0476b0e83d504ce047401750b3a8c21dac3b2981890db09dc4368a38a16342345c250af9c7e5e6c4cf42038922080a856c3050691429692890eb053e48a27b5c29d04463daa851c2e13065401607d876d2009428640688070f5942668e9861d239d42460aa8124a11f2fa4144802530a507860f081cca11b2d4c1f28bb2a1130974753508785c2173220ac82d07f20b54a808415051e390c71f89851279420609486c71ad941fe2aa84750b5141de00a94c0a0eb5064ad44d699036205c3df965c9a3b1f94bfb437786ee00fc9904c879ad2321c1f28e0c889f114422780852eb1147603d851c87cf09f41f34b4f9a3a47ec5a7924ea0e70c9c98a507181ca585a835c1072ed141a6b0c81a299e733ccaad499f85d61c844cf82952f82096c0fa4ff39fe61452204c40926c9419e27f8ab6a0cb0424b29505da13241ac1ad90869a3b3474847827d23bd416693b922706b645b268ec27704e641fa661ccc301c6035c8704cc3a34e036486940c581ae03125f1ccc316b52ba65b68ae91a392e3e5c78be29a27056c689505398a2581a820c76d083d0eae1d583a9010d1ff699796548f631ec43fe4f0f9e1e306281ac641104a0be4c5992fe9feb2094852467f89fe19fa54cc5a315310e9e18283a72ac21f94a124933926618927eac7950f3a204a7d8cf4110253e9e287850b010d3dbe11691169e6308c44324d9581ae365260dc0f520452e7e60d8bb503522e7a78dcb5903522d6a787cbb3017e2e7266ed6ef19d5) (q (ReplayFast.packedGroup 6 0x40c400986f90c9602ccc4c82d51a961b2c9de9643203620ecb818fa314ff000401b8d732d25296e31f8dd700261be432486f10c961dd4524841b0d96296c3d480130c96192437c86f10eea1b2c5248249069a5534532c0130c96192436590b113e2301252dc00108661c0c37880b301720a446c6823f007612642c295a494a73004009800108661924325900313e2403c526c0811c8d22e645c8f87035a22944958509225122e6000803700d25a4c49785091f2d1c06380870311723b2c05280ed2a96033a524c0130df21924378864b0eea1b2caa696e31825004e0098a5b03321ea432486f10f2620bc5248349288e2992524c01303362934524984308261bc452d806f0e061924327829503e616fa526c6f10f2620bc52487030f52004c0c783e1149a296c0cc8a530692607c532d73314c929765508aa894b7004c52d879b0f2629fc0b6807514ba004c53f816d14b618ec07c879b0de21e4c41788152f7a53e253fd63914bb004c52d80f91559292e525900c94b7375c0098a490f361e4c5268a93102a294e2098012949b004c0cd81990e061ea432486f10c9e0a54529834903ee293400a90b094a71c0c3788295102209242df4a4d8f520d24b988c01000210cc7ec8f491f563c348018f091fd9292e0008649209e3c5c62f8fb69493004c0cc8d5e942b2bec3078f631f16308c7c249f180023eac329900e8fb34fb4307c60f0466089c7e0460f9ffa08947e841678002403c7868f7908fa287a05ac001200e3c3453d8f7880271f64324864f00261ea405a83472b361c0ca818ea72a3502d605a8167003a628c3ec97130f361e4c00988151e7a02d4b998a4b0c1e294c4f88a49000210cc38086f109c2010450a49f18fb21e6c3c98013102a3cf427a90448c1f02d40b38a4b0c96296c02885ad27fa293205ac7d90f361e4c009881502ce125ca8180b50f520d241a38169283502d63ec879b0f26004c40a8f3d2a061bc44178167000210cc380860f2d8613847a8962f02c602d40ca8d8c8c1f1f64b89860f0f361e4c00988151e7a1bc441781670c96193c32689f10b6205a42f68ea902fe29fa4f8c7d90f361e4c009881502ce125c6b695028c1f1f643cd8793002620540b384972a0616d46b640138026059c40885d7ae0e0674164c28d0b7d004e1db87d92e26090c0b3881102de000401b84330e021bc416496c31d123ea457d89f10bae124c26b801300762b6c581800f1cd24fb22ebc1670fb2090c00084330e021bc4b6188110f361be4600876f032a0bcc99a840d2e5e5fc42eb85e1186a146c307905093e31f64164971301760a322dfc0010c92404c82a8f1d18be3eea164c5bf0de21e4c0b3882f0fb2090c0b782c9092603ec31b90eb19be2972164c5bf0fb25c4c378879302ce20bc40886f90ede605c2068b0305922b6c4f88a5d25ea3e0a4f8cd73075a059c40880010866409401b864b0c9a186c2d68ea91f52358c685814b2a3e3cea164c6f90e0656e416489f08b7f1f640b388110df22d7c2df879b02ce1be43ec840d108a5cbc16a881116be0eb4c0b9713051a03cc0ca85d720aa41146348d331959175e0b387d9048605bc744879b0e021e9c3c985ad0b6618ac6e18de50bae3ccc4f24c69a0263d641958fba8fb3107c38186f118d21f6426b829502ce20447734cad800210cc324864b1ade35dc68c96ed195928560ca8a1498bb000401b8c5c94bb17b47c18a5d033d31a679181670f361e4c40a87d909261bc437c87710e0618dc6348f4684e709cc13b8f049f07193c32685ed02fe067a7a3c2951dcf092445747d99e461e6c3c988150fb20edcb7847d9aa9a1be437887750f2620bc32487d91dcd3c8e7c881669cd305440a58f3a9ac35c1c4574d0b800200dc6b981512d2531769f68b2b82a2055c7a34a7f808628560008fa3208a3eec7ac8f831ffe08ac50a9766915f1c0c3788293000210cc32491248fb300045958fba82cf059cb1c42759ac20002123cd73048d010e02188af1f91091eb9c8a7f011a09f48344167848e059c7cc827488573e14ad9967b169909d612387d9033a5c1c0b38001006e1e6c324864b0f26204c7348f3d295e004c7ae8fe70ea209d47e98fa5008e10ac62e8a27021603bc7a1814f205e4fb4685442b808e000401b804d00a2053c81793ed1ee63c0c21581d69a173c8c1684ca5876e321a62eca2701de38aa13ac001006e402c7bc8f691e1a3eac7ec8fc308f609d402381d68fb3091c0c987d895b70a3400086491a151f6600084330e021bc43ec84e1048e5c1c56d9535051a32947cb8f851e063e3c25d827d18b932963ec82472e0e0a343788793105e1c0c3d483e12a6a40c456d8001006e35cc1db9817190e3f0c7b48fab008e0884b494a7f9f6a188c7d947d9833a091e1238fa28daf00043248f0d1f56329480742478c921e6c3c98813048e3cf46b986d7032a406c00080370e061bc432782950f323f9c1dd9817075a3f4c7d293a3008e29fc3ec902f27d91b5e1238adb033e1b5c79e945a8daf135c07a8703076e5bc41dc83bb0de20a4466f80710dae44527aecd731f12037c7814f4b9ae64fb27a2d8110a352ab67348a30848f2b6c1238015155a5bf4755819518012ab61db8015000210cc38086490de206542708f5d2e622ab47a28c86848f2b6c37c87030f52091c00a83b7075a) (ReplayFast.packedGroup 6 0x30040c780f280fb567c38187a90c921bc40b3829500fa02cc6d5834d0dae375c858407d8f521c0c3788167052a193c3248799069a004c32586cb0086003c057879b0f4e1e4c887818f187201f20b3c19b0087091c057800f0086193c326819f02fe059c14986f90f36210c0b38001006e41447d18f5920aa3c7428d8d7302a211f42a882c92e26546c18c826b2bc22234c18877b1fa663547b84293b03e0b2213ad0511f46187c8264247801e02bc3cd87a70f521bc43c981951872091c26b882f0bd9091e057800f0086059c12386f90de21dba123c1670c92193cacd87a282cf004cb438f3d2dfa5302079cc390bd9010e00780af0df21bc402180f30ee21e8c0598e4501ea135c28f8d5e81e7004c324864b08561b2a03ec7030de20a4c37c879b10864144b99956f1865010e37c86f10eea004c66e9051208a18847d1400f80fa059c00781990336104cc0f828d1e7a16fa007c07d02ce03cc007819d03263cf416497132a362ae416a947d1c55003e079807d303e56440b38f3d04ea3cf4327864b08322674307981f2e6656447a18afb0086004c37c819509ae003c41d8d7d16be630c01197632dc635e41a196b481e701f40b38f3d0bae1e6c03e86f9081a21140b3814f1e7a3d0c57d8043015e03ccada819e81e73cf4324864f2b361e8ca5e8b0301e63e8a0b3c07d00261be43d486f102ce06646eb8413303e0d24b9995cb0822091c3b78d7d20a9091ec0f97330f520d24009879b0c92192c36594bd05c20e04574901e82cf1bc43c9882f00fa02bc2608701033a064c0b397132a362ae417482d5019e38aa0b3c001086602bc03e8dd709821c0474a8193033a1dcc0099791006e2b6c6b981672db2164c02185792b5a3d8cbd987d882cf0a3456d87a9068e091c8078dad02cd091e7968c87048e0a62380c773303e5644380486d8046630a007c00f18ba285241dd00f1f3e3ff47dc8f571f0235cc595822b2175130603e80af0ee6175c206901f208a1e6c37c88452e5e1bc43b78dd70c92193c3d197132b36546c1d08c012a7e13045b347a3a0aa004c00084330f521924325968f069a31a4813477380265a1ca9a94c08e03004c37c86f1154109d6b9885be829f03ec2498f2080fb01f40cc807d015e004c00084330e061bc4327819d052a053cb888085092e60ec457414f883e02bc03e819d016a1c047ae86492e0e09246d58f7f1e863ea481782751e5e053a380ca490de21be43b98703052a1924b838dab14a609cc37886f90ee654d4aa68c8488575a0c82042498e061bc4148800108661924215407d9abe004c37c86f100fa092476f97c884931c0c378819b052a004c324864b0d9622bc059c7a90c92193c52d81f680fb107c03e8d5f015e004c38082491c8a02cc0ca8f6d1b191c063788703052216fc37886f90ee21c04aa684932c091c060098c130f520d34324864b181a31a45639054868735cc62e40f3a036000401b8f4a80fb375c37880af00261be438187a90c92192c3658775221e53dc24a834900fa09041489733016a066c28b85e10c2a662cab78c02816b004c32586490d96443c37c86f120821dd2057c0af016a03cc79e86370c76186c325864f033a0d0c7968419133a183c7d18f43205e010c53f43439e7a21b2079c0af0c76004c05a80f30c76004c324864b0d9606746b0841e816b02d405740f3a21e107a05ac6371abd02be05a8c010df202bc00980010c921bc432580f32d0e1dbc82a90451e3a2a6c25d8a4c81e702d437c80af0c72004c38186490de2192cb0886cb052a3b9c20f40b5833a02bc37886f900261ea4324864f016a566cb43834d0ede33ac05786f10f2620bc05a86490c9e566c3d4834d00265a1c80980f3000210ccbc886390c361c0c121840d02de3a2497d8043068654fc85843439f761be4378876f00264ef47ac832b1a1635f47cf40b5815e1bc43c9882f0df218ac31c861b00261ea4324864b2c221b2caa6841f032a375c05a8249069a004c32586490d96092453240b5883e004c32586490d96000421990250de21c0c05982911b1a5c74b0187a31f523a146858fa2815f06dc2f390310c36004c00086490c9620ec6af8193016a1c0443683431f2e3c0c56d8f731f3e12eca8d808d010209ac05743438e0235cc1a1486dae0e0b22380d0310c36004c37c86490c961b2cb408751313252f4245951b008621b47968701155a003c7c3912c90db004cb40848b0086192c32486f90d966264a8d94bd0ea240c430d8f2f001e053c8968f871ae60004219912d117206b47d788a104423b747838f7714f63f2a1a1cf2d2062186c38095ad2f66183c7b0912c82cf2b6c00084330c92400c7b489f11562059a05acd5f032620ec2f385e90c36004c3248b2f162202d47818f8f1ee6374c7c4886d1f1502d679687030de20a5481e9031035a228476e80b50686336c5ee912d008e3c1c7df8a391eed0d0e37886f90ee6004c00084330c92192c3c993790686382c7074b11965e1924b838dab1efe1bc437c8773207a186c20d954d1622308e1b78eca962340c40098649029e383c8968a9b16212cbe00986f90c921bc432587750d952ab600084331ae622e47d78b2f1fe12a863b78cea907717a40ce81951075296e12483489077375c30d8a5b10761924327959b0f520d34858901290771924327959b01e6)))) (q (q (ReplayFast.packedGroup 6 0x17a4b6485ef1d3e50cc1e0869117e62f1c52c8c08807f17a460e85e9173a17a42f381e7007e1f5c0ff85250c023c3c84382c3156e031a161cb6b0fae1d0453f403f83ce17f42f48b9d03ce17742f48ebb0bce07fc16190870b9a133c78f8d050bde2f1c29287d712fe527401f895285872f1c1618b8516a61f5c21590d10a4a1f5c6048bb3087a0d8a215c40b14460d0c78f85ef0dd225fca4e89550e823eb46578c291e4e3402161c2c3085517f652d85fd1e3d0b0e39082eb0e92096478c875f05860a424fcc7431919192e3258ce68dd33f6c30c464b8f465184a064001819a1f8ccab8a5d02c2206c4d8986500010f061e08f0a8bfb0edc61e82ad21023c2a267d8010d6a1f843bb840d099d17361a185130a22192c86744cf8836106417782f107763d0487087970c924bea124c45313f1079e0f381ff8bd24d7a0f3c24903ce17742f385e903fe206474085d9099d07fe2e681e78bd230542ee85e70bd207fc5f28bc703ce290c1fd94092aa2133e2f784ce83cf2e743ee87112a764cdc5ec8b850bfa50fc17b86e912aa14c43a98c1103ce3022550c1a9175d07fe30587e92a0a18fc0ff8a5da716121cc0793c132ad193e39a87370c9d17361ff956a849317a42ee8bf30bce17a412485cd178e2a8432687e52ac60eb454d8b85102e1a443dd87bf14ba3022550c525173a2ecc3eb83f130de2f6254dc3ad10352a1e72f87e52ac60eb46c1881b102e1eec34887bf1dde297624f843d14b2599c2f784f32985296e1db8c3d055a206c09480a285bf296477742498bd2092420197ff07ee5614ab5841b083205cc12182f301f6530c60e85ef2ab2255c4e082df182909262f385e9049217345e38c150c0225fc4ab89c105bf570c60c42498bba179c2f48a5d0b9a2f1c52d82df0c0214945438b9917021f5c17b87bb04912a1e3998b9d16d61f5c53fc3f52939296e52d8a7f1d421eec2928a8717321f5c17b8249849230fca4e4a878e662e745f28ef716d529fe5b68b8120022dda2e6c5e918390b7e3f193d52a0217340be87970f56143416d82df2962204c1dd910694b754042e687970f3e143440983bb14b52996874841e94bb17747518c3d076e0ab4094881b14b7028c30c94c294a7629484a4a4d9a1e06a469e4a4b97422e2c0d48bc494932d145a181a9002a2d42521cbb3275e3062325c4290c9528b65078bcc942b044c9d194b1270d1d8620692fa8c0318045ec400180021d82508c001206d15ee000857a93e30004850437580020dd24f1c00121650cee000833a850f000414349a18002306a4cec00120c9028600080a092ef0004bcc48d18002278a45cc00116950aee00082ba850b000414248af8002408a42bc0011f25210e0008a86907700045214805800228b23ecc0012bb91e2e000878a8f5b00046bf47a980022c3a255c00109551e9e00099548f470004c3d40978002025a3cdc0012ed51e6600097828237000408d433f80020cfa19cc00106711e4e00097d88ef70004bf7477380025afa39dc0012c4d1c2e000962c8e0b0004b0f470380022012380c001261d1be600095f2813f000404f46f780024d9a378c00126e515de00085768dc300049ab46df80021c2a36bc0010f5914163008505287d1a9e70c8bf08ca7115441b897716d64cdc60c464f998e33940d48cb68c9b30643268bd912ae1804729464db2de2f6201fcb850f7625b417b83f5181254bc5b58c112a8200fa22dc42308b5192e206881a8c931bdc37f876e899f2fcc6088c15099e2f945ec8c1909461c12267c4cf1829183e129824d1689175e4d38ee48983130460e442bb35e0bac21545bf97220fd45b0458b800203b4703451f874242b2286c79721a913065ec8be516d62e7439d8c108857107c1d6840a87070c5c1c1439b8e8214321b1c7b920690d362d18eae868706e442b42c9a9966472057c14d015d0a663db8aae83af00c40eb429382b22942146c249290109d60198c1e84e738cc1b1426f806a3dba124c6e10dbd091e3db8dd483bb42a40fb4167845e2342093c0e30d4d03cea048a10816b046413740b388ea2bda057c225073501f623e81dc80871edc74140138456422a007c65316190006000800f002601b403885c10002626c00989a100a2013c026864b209a3dc4b4e8add2071003e0008051009a004c3cd87a70bce003c77892bf14b9003e2f3801300022684028804d00e21924315862d1de6626c0078aa92db663b454d8b18801f626c00989a100a20134324864b15be2c4c59197fb2db500063788793105e1ea43c987a7001e1e6c0218193187206640ce8001015e004c05998911e7a004c3cd86f9108601f479e9707051a3d1452540b3808606740b3407dadc609d45fe4001ab3e010c0cc807d0086003c0578013000200dc219879b0f4e1c0c3d486490de2193c32687931eba064c14a8c3902ce624405a80b32e0e60ec0fb935b1e5a087c18c81270bda00bc25a80891e862bec2c58fc910be5e4c07988631dba571c45180ad1b5e06b430f8f1481671c0c3788295002619241248dab14961b5c1398b4d016653020b3c7a90f261e9c007879b0086064c61c80af180217b2079c001006e413c7fc8c6d208d02ce000973f0c3e5a6a03ec19d00871bc43c9882f00fa010c0b380b308260a4a059c16700fa010c00780af0f361e9c3d487931e7a) (q (ReplayFast.packedGroup 6 0x1484a1d428797aa642c5eb418390524ce4b2481c90e961f9c2e8932708522bf20a2c4b30106103420083ff07f610440c182871e360f3c52385930ade0514c1482c3267240643f397f3005a5eda0a2c287079e53040c18593148e10041fd83ff1e3612cc041840d0822519c2ed8091028a0b0a2edc1a91c61051604184b3050e0fb4165840107f60ffc78d8183171e1f7412986910b6e0b240a2856e8b6f1cf410093948adf0a1c1e794c10306164c523840107f60ffc78d84b3010610342088c510ade519c2db82c3048a151e2a386d48b6f1b8c11b901901223f1c01490b10256178c2ff42c3b1ae0b0c164456f83060ffc20086e30286314414383cf0b26291c1fd8f1b0966020c20680fb305258148298efd1aa6417426884d5047a635c82c8669059208048ec923d18be48ca1e7c3fb07fe0a1c2f48a42850f060c51e83ff08220a1c06380150b6a01cc2d98d6d18290a1e0c184b3010628f4206840107f610441f683cf223a4ca41438efc879f00543ef8a65102e206ca9d87bf0d2242c4a3385da850f005417f82cb05e20bbc74f828721620b8c47988c118122d4c79a8b84830712cc0418a3d081a10041ff83fb0822060c17882ef2ce665f429485ef079e00541438c3521622994a338bfe879f1a9c78d8825035214945eb8b512876128c4aa83cf180e151e9998a42830712cc041840105960fb40c185dd0bd2182ca82860e859306a460741838802314437184b301060ffc1fd841103060b2400a9333298217042a38f39329a17bc35385eb0352292c6099383180d0b262008c5103061b8c04184b307fe0fec208882905960fb42db88410c1a183c1648bff28ce42c4a9d8a42859317042b78575323a0b24381460f904a30545a98b6b17b22fcc60882510e26128c9dc45b7880231440c186e30966020c20683ff07f6104441482cb2a0a4f6499e85470c1e42c408487ad17fe2fb42db8b930c4240b2307c60f0d134a9c95786212379151ea6085c10a8d193e86e835b2189183e5b187c517f1151e3f488410e961d1c2a38f388bcb4f743c793f28bbf1cec4a845d18e5a1be414b45478a3a2972259c3ff0966178c5ce44b387fe100404184b305d60b2c2a3933327e65ab43c785eb0ba22e545838b8a8ba332e46db8c411a22364c12983e50d11151e1ff8b9c89670ffc2598015173912ce1ff8b99010610041fd84b3173a4ccc2f2864f171a2e2c5ac882504a613dc3888c8d172912cea6083ff1732020c20084b30e221c3c5ce93331b9236946cb85df2d4236da259c4b3173a4ccc5ca44b3973a2e6c5cc8b590d3a190441282cb04a61cdc3ac898f131a4bcc5c6932d09462e2c2ef8b9081070ffc1fd808317110a1e74f87df050d10de2d680728107020c1fd842d802a2eca184d5050e962e5a143c1092a763a1c40a81691e8105163f387471052635c347842d0d6e119488f8a10812f17442594091846e283a041c40107f60b2c1f680830f1e1f9c5d68bb316b64ccc9f9957917562ebc3078ab281070fec0419505175a0fb420883ff0802103451e8091012e2ecc2f48bb11e362ebc59494c081433ce4a60408387da10441fd83ff0802103451e8091012e3b2c4148841028a4ccc2f585e90bc60c24b48872b0142067c1438289086e020c6d9946318ce534c5d68b651bf634b45638d211a52530463a8d1e886f518c09e43099d961b8c9d1885b027905161fd8bb2812f3b2c17582f127ba295421b80c71c3a295417587471d9620a470681450e3e1784050819f012e135c382838706120e44697414585d63b2c2a3997d0ba6051442dc86d033d151e62a8de10e3233341268ecb0596380ca2b849f27722eb42a3819f318600940118c6730c1151e9e38d990b0a618221bc74710521c742f588af0bc602840cf409187f62ec420883fb0802216c5d683ff16b60b2c3e8897d17664ccc5d58baf0e6e02445d285e90bd62ea45d089df2cfa084a048cbaf26662eac38789db13b21d2ca82860b329a2abc5d185eb17522e9c0de8d990946310c5b285151742208c2a38e2d128610dc8be8091020e34fa557d8611dea1184726497d87f60ffc5d993330bd6178c5d58a4b160e1a9a42dc40107f62d6c1fd8bb10e7a080420683fb08220fb45d99333175661fc4be885b155e183cb4882eb16e22ebc1c882f730e528f61fd89dd081a10041ff841113ae470c55b8add15b606a451e4add83522c9a56dc25304021cf455788c72726281c4ff933330fe27d255bc015140d2ad67ee8ed4956351344bb4aaf8832107c1f6941c955b013473943a5876e0424383956328920e943638d6d14552aa638898e294ff0bacc4c841f133e02ec7624a5b802a2f12313c5990c4d28b60b9856a9447149412bc5f504ad260e9fc8c0c9287190434e89828c4f255c42c89432dbe189c312907127d126662d785b11331286627d8d66941f5924841475f82121f8c1db9539102a16c47a040db81b6139450c46e9af2e4a8a329d793033d17fe6cc819e8bfb2f8c55a8bb48b9b1e5c1c044cfa6d642d484e8d3888576034516980d141e17fc5e543c184ba52ac0ca999c8587080491f40c783ce00fc2f480c705861f9ca148a42858717a4161862d2792290a161c5290bba17a4a618bf30bde290cac181732ab225544a9897b127e2e745f28bd90ca63042063c1e7007e5b2431685dd0bce) (ReplayFast.packedGroup 6 0x9fc24e89cd04e24cb448a80d124d6079c0d6862d11b506b693381ad0eed034631586372bbe245a04dc2a1231206842ee81a722ca026c74e851d2746100c068451d809a01ec0b180c90806031a150c3090c360a84b7a9095079e0c2430d82a12dea42542f4819d224e2d4c05c810124aa06840d39165009a035c04781ab034a0c9c195889f2496479444b8161047e05e404383c324ae56941b785ab018d0a860d391650542449c76594ad26f10a862f3826b0a3a0c2430d82a10355147606e80d7212a56e487142a1820209ac0d2889f112e147484a95b924aa438c1f282a08a3b047c0b981a131e912de0d0841a834f06dc25b92670c6e49ac316926d0ab246a430d81a70a13064c0ce8a53231112de25b819d212a12dc0db91a901ca052c30d81a5113e22844458edd0a125ea4056925d096a5ebc930851d24da1e3425e451d832618ac8c4906b24d5142604684bd8326462225bc1b7235203940a5861b1fd23f9489380ff0a3a42540d2889f1142229443b888b1dba220c481892b2dd2395c546852306a21f7417b8e410f7622a4455898f126212dc871804b018e165c2a2847909763624bd49727114e142400687131a6e63ea25bd7e5306a5e7404584b7097a4df4055451da24e06dc8d480e50c363fa47f2852924d618ac936852130d606ac44f97a30f1a5d5c43b855d0ac6498417b87bb091222a449885451b12087c1c6924b02de03a428e4529836e46a430d84e10a4306548c444e18b2e0394bd185510ab613846ad451d98fe438a0d3c1a71af6449a289c1b7235100260ac909501ba06944518949209249846a68159212a03740d288a31292412493088a11dba227c445829319aa153c24184b5001249bc84c89cd01551386a6f92608967311444f44a98586479222ac16f0c562044c2a41ad896a12ecadd925c8207449c019926b1fd23f9406e81ad1142040c6ad8edd11064794b9280070012344c056926f096a56ea214c0dd01ae42541e7d5c921c50ebe316848d10090dae193925486cf11ec23a925d24c2109caec43099fd605640ab814b02a249ac9259165224e3b2c085979306e60dac3c885730dad0796b8094610f4656e207ec1e5063e080c07e41e5844a08cc88596d3248502de68a8ced1a2a3382050c5e7016e09942f083af016e009412e961d05da1cb405086e10bce0d9c13293d10612133426485eb27ea262c0e181e517fe55dcba9857083cb4f4420880bb05da5fac25a826b17ce444483d91c72346473c8d98479044a054c0f24309816e0284012825d2c3a0bb439686e109920c2439680b72c3a00949e893f504ba262c0e18d570bc2028417686e10bce0d9c13280bb096a09ac0c784cd198a0f3c65d83fb0c2a17248e69079238a2efc23c8ad0879f02dc9e8825d1316071c3b04309816e09749e8898b038e1d842f080b70bce0d9c0d08cbb061209921d7c3fb0c290c2605d84b5034209ac1fd86150b920c221b3c1932c39079668a8ad08143179c05b961d27a2099412e898b03ca071c01685e101760d9cb10818f2bd262bc1fd825d0c2a1d8440d80a086cf4f4412e85e1017612d4176826b01f61d94abb876107f6104430a851d29f24d1c0c9813d115a16342158308816f4f4405d872d05da0974ae08a3b0bce02dc6a282e9030200bc22284e106ce1e549a384a886cf11143968ff309c10c268e98cf3216d02de9e882ed05aa351405d825d2b82179c468931d0822067c095851d2c4211140179381016d0bb618a817d29550b7e31580c68593144c1764001800216b416487e3103e1e54c4a8a9b018d00062d682c91036104c2d682c9103605ac3bb94eb0a22144c31a8cfb155a50e41d78000859317a443985e90d920b2436381b10bba29cc35a86911fb614a42d685e7007e2a1cab682150c020f144bf89551f5a175c4ab89c10db60b7a164c6911fb616b42f38aad14be17bc4f089eb14b227d2030c06103490b0e99f81c326f66472152c3c31ec90a860478178850f041c1af812e83070a84bb041458e9a4dc204bc4970a66021a041c2cb08220ffc200840d147a051417582e905ca020c3ef8015012e30d440b881b2a761efc3488c15018e272c5b58bd917fe2e14604873709f6519c1c3870f0eb60c944c889091951025e0a28083002a0bac60a841107fe28f403980c701061034039881b002a272c5ec8bff17ca13ec2cc92de81070514259808308020ffc1fd83ed012e3c6c17582cb050e060c16487e7054a07ec18480730352304a152d5051e361d0c12982cb054a23149db9303131205cc0d48c1300e6353c30586a72cae53020c1c74304a60bfc32187db04025ca42db82a50466231c46288e127264c0c1b38837131205340838b8f026205cc6a788930d4e23ac0d484c7073d025e041840107f60ffc78d8253028a12cc51e841105960fb40c18097267a0b243ed873d040216dc1528691118e23149c980c7276e19eca6084531e720b0c2f78a4732120a1ca1f86a6812f10041fd83ff028a103420888292a0a1d2c1e790192c920724016802514861cac14b86df0176025a1e7c3ff0fce1d2c1fd814505ca0bacc6b868f0916151a143c1a917ad060e17282eb0596060c14382c931ae12542a342879e36094c17f87db0e7a080415288c7118a23849c993b706ce19ec0968453050e11545c787e908d216342c886a70bde))) (q (ReplayFast.packedGroup 6 0x1fd4925821f073901ee062800924d6040c8c48193224e124c08b909501ba026c09694c7113e2284259888b1dba01ec0b78e572fca02b4925896121c602241ad80c9057a4872062c10323120314a4890e2818b045c84a8103231200249358309011604bc8b2977d0226577c936926109da0312097c117212a12d4004926b020646240c9912701ba0c2404d80ff1cce15446c041178a42040e0b9800924d6026c097829302de040c2c985c10aa257241b3410385260e648b28107008a0024935816f025e10a4184809b102249bc08b82c721d61544bd18131112221f438d91e5047e03a48718aed2e7656fc2e18d67020649b2163d255025e0a4c004926b102249bc247925d033a449c2a1853d079e0024935848f24ba00dc24492610926499c1cc9165020e01141c5842906123fa47f2808f06d621fcbba84e52126159443d82c711fe0c04bb8984a873300249358feb096e12f2149c12f033a449c925842920e64952097c00924d6026c7f5909509c205a41ba9165025e492c14983990b710a4e004926b08de124c24b9267225649ba097cfeb001249ac270837522ca041c84a830901361424042846f0926125c244829324ce49bc09796e92f0a08b411383510aa2479490e82c30b251426004926b01360e6487544e182e606840cf44bd801249ac0b1809b298217047b684932bf512de0b18809101e2ac43d685730fb10e6608383090aa20a4c098437582d25e4c765810b26f24d8c2b9899c8527222c1ba41e58926201209dc4d703ca5812081c00924d6026cbba982324c100261cc9127001246247ad8293020610a492a81a101363fac25b8bfd035614fc0cf8319065649748f2813b09ba113c93387bf09c220ec8b244b780120e640d0862324ce12dc09d819e896f0e646aa4009832a3d6c08185d30732449c92a800924ce12f42898f010a1100261cc91270136188c29f84b724ba4f5c00491648a27040c2e983990b2e026c25e85090632356c268976d089d14261cc91270342149c8b293d7083512f604d98e0873312f4149842924aa0c240d0809b0a122ff40ce9095055a0e62284c1a1033a142420f9095096e308c19e9165139a041cb8b886f0b32316a284c19d212a10a492a8309073305cc0d081a311423b74b8b826b139a107c71c8fe32c3a4ccc8584375913e4da2149c09b093509feb1295a88207040c2a8926d0ab24594bc9855524c2187c2cb81a104fe425428491891b46107a13fd26d020615442aa92610ab24594bc9859704fd040e936861f0136040c930847508520a4a081c59724da187c04d8bdf061201841cc91650b060dd489385132312065484a9255096e4f5c92583270205144e2cb809b17be0c24030839922ca160c1ba8509212a09fe6ad827f2f5d142618496f3096a5ebc6ad437581363fac7658193148a1c041ba9255231233a45d443998a120e62030c8951116253444f806130ed1266ba289a28733268c893436b86d61224930436b811e124c247926724ba5dd4211949a86cf124c24784891d4909fe26e819d1ab5050e024803708e25a4a09dc09b0f8d045e937809b090211f493387c724b903f60c780fd24ce0664893811702aa054c935924b0926050a08bc19901fa499c08b924b0276050e8c4925526820f0c20780fd24ce03e40cc912702be013404383ab076608fc09e91e5022a0cac1ee8b70822f066407e9267022e04ee249848d1ab5045e8c481171102242c07e926701f2057c026809b1fd6021c09d925d028644742a8857d0af249849368ae109da20148714143827606646ad413b82be013407e926701f2021c8c48117111223ac0cc9127027649ac13f814306a2004c64c91e5048249ba13fc13b231249ac0af804d01fa499c07c8087043e045c4438199224e00cc1b583670b0a498402488651fd60ebc0cd827f21c50dae268966d089200ac9b142718fc6205c97789b08277057c02680fd24ce03e4043821f2312045c44488eb0332449c04d85c10fea0dac1cf41178332449c572925481fb045c0cc9127034225d49259255031e4624572888911d60e64aca813b0af249ac2c2926108ea054c024804d02be04f401580231bce221c43881b303364254070808d015642ecbd4826b01fa497209dd26d009a066408b815f224e06844ba924b24aa063c8c48ae5111223ac1cc813d0056008c6f395950aa2221c438888112160c9c04d8b7b0c3a49ac0cd857d212a498481f84e32fc212d413841178276105c92b9255031e46240af809b1fd604f4aca8115022e0f7424c86d7164220ec2bf877f1be249b224cc15f027a00a492b83c30332449c08482a723ca0cac5b842a7821208fc57c87bf077904ee0c7918924aa495c1e184170332449c279815f009a3fac28f958506e20eb40d983ab0a2604ec5b8832b23ca14a4153849910750a9e04d8ba924da282c1538bb489335d8cbf684988a53487492b90e3057e14761518b5a8933126401280ca893322d457c86630931144e8c492570786026c5d48bb1174a167c2c9926a8733054c1a8838b064e105c1cc837917a10a861478e3f1c86261213fc0d5212909c6c66925c835b15cc19c41a781ae41d4651409b8136144a068c23300c5026e0d39165009a186c7f48fe503420c241509189022606540c99095224e495406e81a511423b7404d90e314ea352404597e50156) (q (ReplayFast.packedGroup 6 0x6c08b90d903e2511c13586510322417c7ce8c83217a04cc8788423036a089c111806721f6002425a84bb21ea08fc802863721ed06d602890f321e211c4135804d218a052c05790e700da01c40298ad1097614fc87a90f7025e18dc39385c082670144879804f21ba014c32f90fb044e11dc56884b50265064600d811721b201bc00f81f1009e437405d82890012088c0718293009a43140a5805121e6014c019813321e211c49f64133804201c4224411780360134862814b00a243cc02790dd00da01bc01a8221026643c40c88c83217a3d7c08b826b110e06d41b690f48323013c86e801b009a431482f827d1ebe0a4a099c04f21ba088401a804d218a052c02890f300a611c4099905f1f3a09f442f8f5f1dba42f4b8b8193218d04ce09990bd0036320a099c04f21ba088401a804d218a052c02890f300da01ac03780711ebe045c135888719be0db426b90f48037013c86e804d218a01b4035806f00e204cc85e81911f3a038c6598009003643647af826b09ae337a00dc01b09ae2fa20c8c319009a431409990bd151a221c4838871110600cc0a580af21ce0144879804f21ba01b4035802100de01c4029910d21f6064486c8337037e217caf490f10846076c3289555087e04bc25a90f519be12ec82f41db809e43741118009015e439c00f806f03e6566c135905f016e08fcc28881121ed06fe02890f3004211c41634191863201348628133217a2a3444388b30066052c02890f3009e4374036806f00a608840df963b03b60db4432905f0ca243d4238982d21e104ce18c804d218a052c05790e700a243cc02790dd004201c419e90d90266067482f827d2c761b74458847110de43c4be780b08267038c004804d015e439c02790dd218a0e8420690ef06be275a057c04f009a431432780af050e04cc13790bc82670a1c057804f009a193c86e8225218a053409981970322435c863860719690a1e1c5801f00de0c6414390d903e20a9414490ed064e42f40cb841e854b04cc85e832721d904ce82f80af009e013432790c5029a0af486b818b21da431c1ea81070266223476e889914720a94004841121dd0af6057804f009a193c8628f9d1ae90a1e19290ec815f0134862805121e601b403885510ab6158487b90f9309202bc02690c500a243cc2ad90f70aa2013c32790dd044a05340368071060223a42de87f5073902be02690c500a243cc2ad90f70aa24afc14380af063201341c5804f00421fd43f2838519061e5c85e881506520af486c82c7abd243c2057c287058e0134862805121e6156c87b8551009e4374143830111d202bc3fa92be8603014487990f508e6013c026864f139243142b090f90ab643dc86e8225029a014c1b6886521ae18cc53c84fd14d90b1e02690c500a243cc2ad90f70aa243d495f805121e611cc026804f07160dfc86290dd044a053402987f50fca02bc1c288e9060a271c1638864857b43d4026804f07160dfc862805121e64374112814d00a600dc15e80af11d25f74163c36d0e62104486b42bd806e014487990f508e60134862838b009e0e1432790dd044a053400d802100a643b419290d926ea146468a87310512417a149cc8321790a1e02890f3009a43142ad90f700e201b42a88561309243e2137d3b5184108fe11090d90a7e43c426895ba825f14fc87b816f102218dcc2a411786562a3202fc27d0656017a081c349215a1e7c04894e9039503f630d8423006e01241168069122623f466884ff09ea09bcbd287f50aa2164a04dc047294d01ee522819e801300248d480fd22ca01ec93581030ab649842a8809b29be356a081c09b224e00248d480fd22ca268c44688831132063c0cd918924aa42540468ae5054a4d04925409b801206648d4407b8206492c00491a901fa45940cc912724aa0c9c578921d009e026c07c849300f5026e00491a9033642540c79189011a066489392550206492c572888710e203f48b283270a4e154404d87f515e248746488351111223ac0a6926707a65ea481f971524ba12d41cf89cd2f5e56ec10f82c2813700248d4816d0136656c2568cd6820700248d4816d01fa459404d818f0336462492a9095011a040ccad85c124ba124c93393412f5221ac1524103902200248d4819b212a063c8c4808d24aa03f48b28199224e05240b681b326820eb41dc82a51d12226c442888f31fe0a1c19584a92439031618b89d680f700248d4816d010e087c07e9165013605242e087f51462492c19397cb20f9002603d92670206462404d80090ba649b4310995e80133d6c1cc9165001249ac08191890326449c0b7807b24ce045c84a80dd0612026c0628621034a53042598b3f0b5e2fec039851a818b3d6c1cc9165001249ac08191890326449c0b78117212a0374184809b24da08fc062812f00e60694a6085af096508fe7ad839922ca040c8c48193224e045c84a80dd0612026c3098551093104be7ad839922ca0024935807b24ce045c84a80dd0612031427f80730aa233f2062c07b1eb60024935926d08aa1ddc937839922ca040c8c48193224e49547f48fe517de1494aac8953018a15442ba852724c219141968321181a19c44cd40c58136184203dc10323120024935807b22ca5d4c1a88163018a064c8938117212a037418494c71142228c76e88e72fca438c25e8399120a) (ReplayFast.packedGroup 6 0x29ac12b801b079a0be418180e506f50d4e29280150cce5ffc60987cb158617d45cc87b3051a0bd41a98a2d295501663df870729a2324c40f98a729de0ee4bd7805881630edc0588418866f0cdc3bb443f893e13fc3ab442985d6105c20d819b133d0fde135831907ca07542a6420d8e8a1ae41069530826b052c6cf813487ab0f5468e956d02be261c1d683f72ffe06cc201841718a2354a1ead56d1a3a0eb41fb830d07ba55ec1d8832d10350f4e1788308879f058c18d423f8dee64ca007c00f047d06fe00781be812f003c04b42df801e0b7a1dec00f1569028600780a0874b003c1d2403f801e00fa1d8c00f13310eae007875e818f003c06341e7801e079a0a7c00f029d0e9e0078ec08733003c61a4389801e439208ec00f02390e16007883286d7003c7d84367801e3e9a1a1c00f07550b7600782dc80ef003c03b41b1801e06c219ec00f14550cde00783428373003c0dc432d801e3f72190c00f19c50c6e0078b1c81e3003c0784317801e2a4a03ac00f00e90c2e0078a268613003c7a04301801e1de2179c00f1d3d0b6600784ae858f003c79f425f801e2a220edc00f30550626007825e82ff003c0bf40a3801e028a0a6c00f277503160078e788183003c7304087801e37da038c00f1b8501be0078db080db003c4cb406b801e35b2017c00f005d01460078086809f003c518404d801e24b2025d17f22b6188c8be404187f6211a010c5f91cc6260a00dc95f0c49003e00d800e803b48ac1ad9278803717a450340178e2a076a007ca07001e01ac03885eb0a2d003e00789fb13ca005c02685ef0096006c036806b00a201bc03882c700422824020801d05460d7c4e789d70612031497683a113fe0e2c4fb89d30f6a1a6476b404180da01bc0358071002e282401082c7009a17bc025801b001e01441f693cb137e25bc0208321029a0d6c54789d7001213c41fe83f708220bcc4f089cf239609ac2f080bb01823f84679818920dd0106036806f00d601c400b8a09009a17bc1f693cb137e25bc4e28021058e012c00d80510082103c20691cb001231e40a58223053e0b3c9f6871309f20c6c669401793ca003c00b91c300a2012c00d82c7003a10041ff8f9a809b2794028804b122d005e4fd804d07da005c8e1804f009601bc03883010da627dc16c89fe86030fb43ef830b238627dc4f289d704020b1a026c3ed002e273c77f8a9d0f4d005e8e18051009601bc038804d06021fd43698017146e28cc34c801b25ba4b8c2728a2e802f01bc8e1807106021fd4369804b13f6005c00d82a3058d0c0602689cf13ba0fb41f7830913fd005e8e180170d322b2a00bc3ed009e012c00b42d98d32005a026c3ed238601440378071153a3e843c787e90fbe1b4c4178b31165a2b4c5718b350d3251ca007c00f13c90086025801b00a2013416c400f801e008216cce9722f10086163804b0036014400e82a30602273a00ed2bb09ca4ada007c00f00a2012c2f78316801f007400791c300de01c401096a7140d003e59e8ad72d4e003a163c04b00360144027923709ca48ea010c0832171007616c83ed140e003c567951713764edc2f585e3154e25fc562400f8e3a559c99980710042113400e806d0256012c00d8051001e139453892cb0a7e2b3496c400f858e0084038844d288e4b3c0079210858f012c00d806d00a201bc03882c70e8a29a41de85bd06420cdc96f400f80a24b5c025801b009e01bc03886d125c60cb4007433780a2013c02692d722fa48ec2ad8a6e865b139433a923a86434a14272928085b3014402582d9062f245c4f242d990620c5c2f585e705b10c5e41883172d4e0b6218bc5e915a6000402889ef0bd20ec455d83ed0bba1cfca4e8af286170c341c4430993ae0eb40624301809e012ccd542d9967a01444f78b2d0fa62c1416c8ad30b4a178457942d98bde01444f78b2d27f226fc48d802100e22aec22486fb163e1df456942c780a2013c3a29856857b27c43e042a597ea178c60e42938e6a200a143c7db205509de3928c4c84df3bac60a40bd81ea02f211fc1091e4a1b5a110c7bb31b907ce39082d92886070c14841f196fa02dc5ba8b731d622dda0edc525093e536a0dfc3f9119a52920dac5f512aa26fc54585c6835b333c8df41918bbe15fca8f41338c1a01ca097cab1074d045ec4c8b5f092a64ac0d98a7e816f530400a8bfe81630edc56a818b2a5502be089951080cf122431585ce80bf0c2c1a4401f82160504c1c81ac803743b400d90d70336006c86b819920be006c86b80af21ce013c86e804d218a007c03790bd0292019c86c805f016207c4a23826b022e04ca058c04d218a013c86e90bd00ce436400d90d7015e439c00f802100de01c418c8a8d110e21c405b81f3089609ac25a80b1022f037c08b40b7a17a01348628319151a221c02790dd00ce436405790e70292006c86b805121e6014c32f90fb044e11dc830811680bf417c00d90d7015e439c02f8319016e09dc08bc4130011017e02690c5009e437403390d900be511a05bd0f1009a431482f8a8d1102221c4858871016e243431e805121e611c405790e7009e437409792f521f6154433a845a80cf09f47af405fa1e20134862801b21ae02bc873801f00de01c4328805f21b207c429f90f72f922044393401b80a243cc02790dd009a431400f806f0296))))) (q (q (q (ReplayFast.packedGroup 6 0x25ac4b98f2b08fe187449c93cd316e023457a812100ae004444e81d3043e13cc328826b03f2093c14b885d0e5e482cb2e8e91037e3a2a14bd8b704a205e2127d3cd316e127c411829680230384018892b10e2141c05584e709c62174212824f00210a5e273817904a22172125c1b703cd0816292843d15ea05542a241bf8e3a1dba0bec52504a20be41e888f512ae172a00cc015052e05f433389b507924ccc00c81bf0c36126c5f585c9201106fe30d849b0f661f2c39988210a4a127481d8a6b201226f43c4891916f900661e493330cce05f43998821002a26d46e88b831ae2006441a89bf137a26ec7d688c912de24d49db81bf0a4a29ac7ba95590b8e08ec17a82fd05f605cc25284a72a0256141f08e6b150a32fc6e4825d10aa311c45d8c7d132628a43508204837f00545f84019802a0f240be8bf10cce1f4c3eb80152666186c1df80190536100c68182d30e5206fa00cc6670f021e0c399801500325ffcac2957703de05cc1258be109462f5a00cc7d71cd600644ab996f1b510f2600a86672a4e3c441e48e6b094215ac0b9958a894300545f883c9a666549c788866702fa12844de861b09361f2c37283c889431f2c9cf8a7d0b7d0f2630d849b0f6624d44ae93e51ff60e2c56a811f0a92149473642d3a98217d42928733170635c411d8d9d270637220bec2d30c3626d42e482d3094212b41e493330bd6199c0be83ed09522eea0bec2d3095a4fcc3cb8795266617ac38e861b002a26d413283dd25f64e3c0be8181031e064c3849975005e106421886152df24b4a254ca990b461f2cb56861b2a2e26fc4de8fad126a25747fd84a91b7639b2250c2d3095a0f2499985eb2d5a045c00a8b831c7631ec76189591ce10f269f987af0f2e4ccc2f5861b0cce005424e801b14b63a344bf83ed12a60f7497d8c07126a063c20d90a304963dd40298a16803714949f987af0c361f2c2d18ac30b4e141400d8a23071624c44d280e50342055c20c83c90a8a4e841f6847904663a3425044ad85a6186c3338821002a304c25687cb0f66168c5f7852514d62b0c2d382f5071624c42a4811f063a0d245c044ad893a39dc75c449d8bea02da225c62f05bd10fe34a86991c210ec67008ded1366384a104c3b10b5e16c4408804f2d8a0c020f0c20903c10fce3c797f8860b1d4c49b8af485cf20ec2c84117ad2206d44da81b50bd2028408b85e30c2a1d4428a85c9177a4b820dac117036a0c1417383f30bd6178c71e85e90e223af400a84ff1d9e36f43e6849b1d92045c2f18a6119ea1cdc2f58e3d0bd23af427f8e75093a1d5c4b28cb087e706d418282e707e600542f18ece87e70b4c08b8305036a0b9c1d1c5eb0bc63b1cc9c8e3c85cf17ac1d18305036a045c395801505a639741738d090e6e3a3cb2b89b312aa10fc77642e785ce3a3a1d1c305036a0e8c2f481170e221fd4a6096a109fe3b343e683c1924a30ba1d1c305036a045c16996a10bd638a2182c72b022e293c2f4830507461c44a6084ff0f9a64e42f183c103520fccb508ecd0bde54145e943f3a6663afc2ec8db687830f046608dfc87835a849998de88747178c2f594c117765a845db43058bd6293c5c18bc50f76178c52785e92982045c27f83a31c02127c9998e1327060c142f78a408747045c2f18a4f0bd2530439583c10896293c2f494c10e560fcc1d18ef9105d10a6320843d1b961bb21f9c253022e1cdc24f8825149e17a4a6084ff0e2217ac3a88515208633bc3768955123a595c25f843d1cfd0f06412882f26661e3c761933519e21cdc12986ab1ce10b9e27f849f0e6a595c1738954874733fc4d98ce4860b1a4c02e42e792de246c38884c30eba029c165955e836b00541738bb105ce2e0c2f181170e661cac17c85e929822fc42fa8305093e1c4427f81b5123625bc21f84c3042635c405382cb052a092c67787870f020a32182d4c10bea0be43dd852526da3ad4a60830507e60e8ca928b68874736747288a6119b10c1600c89572cae17ac71242e78bc60b9c08b85e905a6126c182834d0bd6045c3728e20860b0b4c2fd8bcc85cf045c17383050a4a1ecc3e58733104217a4169849b207629ac2fa8a23003626f41818501126a0dec2a443058f96045c39982d31c6e17ac68f42e78a4a1ecc3e581170e6620842f482d3093640ec53589bd0f12246208bc11705a7005414b42bbad4e0a5e2f494c0852317bc28d87f11a0d095e9ac9029052d07ce18281092f2625dc1b98348822f07cc12b96a70c361cacb5695790bc617ac999878f0f2a0a4437f8116852310a41fe82eb3316186c1358ea7052202e4b80819b033a0d3c227841f06de0d0c6ab846f167e275415d8d0d1e72665c2e4992b148e30ec8848cc305a649a215dcb5f092a62620f9c2570e56209c15d883105d655e41738797078207ca15dc2570c360aecb4893330bd61d1c08b42bb8e56209c175957905ce199c0f9c40b0e9209643d08aff052222d415d81f283d30e8c0f48dcc8953350c54c8d3488b7209c4ce993d215911363f8899c86a7186c336425784ae178c5f742578c360d4c00a8c130936095c2f58baf03522e645e193331d0230142f793f688971f0cabc42578bd6186c00a8c1309360d4c2928bc30896386c3e58ac31d1a095c1c583ed16ce0684ccd444b893e1ecc30d849b0a4a208c60b87cb0bea) (q (ReplayFast.packedGroup 6 0x657426884db099a4a9c49390ed0f364e020b0d2ab08ea01248de81590c36519c0b0811303471344cae4161a8ce405c05383af32b9044e93c913d0066401407d92b1330a08cc430895b32ba640451086510ea21ab2045c07b01c615e42c292a30b0e022c30d94670f8e6572045d279227a00cc9558475009246f40dd925532ba13746b49279237a53040f3862d05be1d4495390ad2b92423c87690cd240101ee03d808b032a4632045c08b202e20ec03d80e30af24aac2c292a308ea01248de81590aa2035ccae84dd0226031c1b783712b924a5c91590ed05462872089c10930ee53044a5880d0f7e4ac4227871b2401022e03d80e30af24aac8de815928ce57248768195231a023c045800903064a5cbf5995d00561b12045c1bf32b901ee8538579202e20ec089946700f60584071913d006615e49558585254611d48de815901ae4f5ca599491252e0dc4876922b01165ddc0c1887b24aa026c05192b0822746f42bc92ab01c6429c0ac819f27ae52cc08981a3252e0dc487681d32455068e2e98e9908064e0420d40e38b0e16048de80d7202e042c0d1833901c5068e80b803524020cec9bc40d781ba035c74990a681c749e42bc92ab0b0a4a8c23a80490156427c8de40ab82ba042c80b8225046608ac91592b124022a0c42140a7a1da46f493c808b014e0024117815701c6068cbb088a111460a6c14f8edd11ce48ac055826b139a5b4cb2483190875044623d848308ea044494f92b1254613441cb980f200a233c28a4095a4f222cc853803101f2405c00480df045e034443292b108e211d494f92ab0c7a05b40ed8203048248ac90089cd03b256743288319284e2afc7698da70fc6215a049c0e301ae49548768f1301ae43b404980e324aa039495380d3202e132c26c824a8073047c93c8157202e0c64a13829d252e00e4445889f212e4da406980e501c6035c85392a724aa43b4144809505720abc45c429d8536055c14e922b06b6089471188a3212e038c06b92551e9a43b214ec29b2da60ac4135829c8387070cb69964926de09ac14d829d82ce0022103d279202e089411782332456495410392b08533537c9514297852e18c4953848108e64ac495185752f690a5e0b785b90b8215d440892a308ee4ac2142c18f23190596bfe90ec822311d423d92a3084e4a7a086c285062e4aac07b8a83047a405c0b2810b021a04447de80a322de4634b2592a3254e0acc2ad887f21d90a1618b843332b90a0e0238413081e00244e68f6b252d0956c20868d179d01be11e806e849f124c31e870c84971e6c0644207abd200ac142413586a204d2102d2f70b7107e60e18680837f090c0df41d3854635220dfc48d01f600ea0a6c245029905f60728d6a82ef124caf14175846e0c6a078c48f062e5e3418f8241005a07140788f532ef104864f1851528fa13542c5405999261ac41db8058820b14b4173969480070394271800280cb041c612400b808a08ac19487c9151a0194443800b31cd02a640a8817048216d40d88087083d00460088c1c80bb0cb4a75405790461a0a008c5eb183a045c0084043820a04042e5401180222e1c3dc864110460174292804315822af46328de30e2e075417c83e504a2048402b94510cb60a0c1188177015202b4091886f066a2aac45b88d911aa05d47d688ed11521964b26843910a2219c1b0829d037d015e1f282f903aa14943dc88bf11ae3fd419787f700ae39720bbc25107ca0be40ea87170a4a1ee4431886f02ee05f414188bf117a235c7fa88ed065e59343fb835907ad06fe339820682fb02a4056417784a20f9417c81d50e2e1ee45558f6702ee02b2090c6a30d2e1a7c72e8e551cb6270c72f40a987ca0234253817c808701742928011170e1ee421e81210c3606fc0ea8f2715d63ab40218973006202a449c82050bd2098c70f8b3b05f20d8c4b88557129d06fe650805d18ae004441181bf002a327a0dfc7150d221a7434a81a91936325c62587452bee06fc6158c6f09e6094c4fc4121824232244d98c6e82431c540ea8121048e41da02ecb871792199c02e8ca10243075438a82471dc501765aa8bc9036e2e1c0ea8f2715ce25cc0b9891d12720a62008cbc900222e1c3dc86411046127c292866f087a2bbc52c89a700ba3cac4b5897309fe4f3449c98b715ea023409081d30aaa155c21288a905f20bec69f8b090bd22cea0e9cb8700221d442928f2b0b2e074c125849a83a7149452c8f2b0f72127c02e84ff08fe269c4b98939040a13dc2d4894512021812008c0111791015e00a8e5e802314945c387b90c82208c24f843d0e2a2bbc52c89a71e5601744b5897308fe18749e68939316e2bd4102808d0242015c584801112962274c3b85572ae605e202bcb87134e25cc49c8af502422bbc4b593cd316e023421e85250f72081452c8f2b093e017430e847f01c200c438a86411046015c0e985e9167600447aa889d049d074e4d3897312722bbc4b593cd316e14943dc820514b23cac24f805d0c3a11fc07080312e2a21bc4318b3305762cea02bcb87134e25cc49c8af502422bbc4b593cd316e023421e852514b23cac24f87b900ba187423f80e100621c54320882300ae004444e81d32e2a21bc43a892f0a0e139c271817910ba109412a885083a7208c3208525093e10f438a8aef14b22e1c3dc805d134e) (ReplayFast.packedGroup 6 0x4a9cbcb84e32545033e06381e70bba10ac3f593dc819718dc055c0ab014e003c8de8025255e02dc310861f254e4aac24991132ede067a055c00f237a009495780ab2556187c05b40ab804a4abc80b857d2546138c27692a703ca43b204ac0e50129029e00791bd004a4abc80b80a70c3e0dd495540a7a02e5e4c01292af01564a9c06190ed09da4a8c2c180a681875e4c0ae800f237a03bcae4947d0196429c01380dd2e9602dc94f863703ce4aac12f820d02b2087cc078143254502aebc98551001e46f401292af09e6039427192a30afa4aac31f809582b211fc528400f833206dc00780ab004a025414292ab227a05542a892a708fe4abc30e9877128e220c76e98ff0632066ccae94c1214e09c43f180e1207e104cb8a84b5139a59b422786610cc902ae007819901565444015974b32b902ae0cc800f01f20d4405580ad068502ae00792ab033244f40aa819b20c6429c0c7918d24f2004c90080ab1e6e02b6246995c815749e49558235047a090491580092562661402380df090651e204ac1b7001e4aac01292af012a4a9c30e80b6812b5e4c007806981f2657401dc48d2bd9003e0db815f202e00ec2be857f0ae64a8c02480ad015e4634034849301f23cdc10f80c3005600a401181150216003c067913d253e43f423880ed24f2054c055841100120254bb39201046a17049158efb033607dc853826b03ad025600484710092221c432809501b23a4a055d2970156105a076d01702be00ec061811500d2124c3d485c0818702b4a8840aba546090c18b8ccb1aa601bcb689279256248aca1383551ab901a601292af007615f495192a709c611cc05680af009215cc2bf855102be405c4a88ecb0056045489e80330186104400480e7019e4a7c5708913081e49e4055815300d1033e24798af1df61702061d2af25464a9c27192971b820f743bf8cab17b60fc45d140ad833601ec89e803b06a215f49518049214e00c40c7918d015a4a9c2498f370752087c93c81530026480411e824100124ac406f847726ea1fd461640ad831e4634853808d007615f49518551004a4abc27180ad253e2b8433e97a8815b057c01d85730afa4a8c853807b227a11cc1a88049202e656c3fa80ad101e1f62056c0e1006249e4045944080f7405c1ba403b82be04fcabd918d02be009495790170046042c89e819b2a3e07ccbd890a7005643b401d979d09da1ba201dd0a721da0354029802910f621e401d8edd24f25c54209826b1c72273201dc0330716054c055886308de16e2012c03b004a01ec31985792ec6295401481151282185a055d279044a08bc119822b011648ac92a92b12402043494f407b8076405c03d80ab214e035407080df21da4a9c92a8635024101ee03d90a70157066c01d407b80f64a8c2c281aa8133537ccae407b80f646340468031004a49e4955815b0076057cbaa9017009211d404c8b0110ca2184437888712b65c54056826b096a029c89e995d2ece63fc90083190c5e56ec22796d309364ac4328922b0cea1aa2053d7931d9611349bc4099804a49e4055808b32b9009601d815f202e0264915840f004a4a5a04cc83b02121e5c3c7975506e208e45408a57057a00a4bdd4025804a43b403d918d011e00ec0538053202e20ec084879702be5d5415180cf018621ec04c835114aa3b2c15e92ab227a4ac40aa8483168d026601290ed0076405c41d809901c7066c85340a781b2029a067c03b0446029e209925481330a8c0848dd9306a09ac43d88b715b24804b588e390cba06f495882272c5501ee0c7803a804b00ec01296a500465ec2012c03b0af2161495592a30826103c23a8199033644f483181550012429c06f803b01d6405c41d8109019e5ec41508025004638e45408283245500ee8de807b0132038c9559467014e368cad2918d252e05d40ac90ed011e060c92a824301f600ecbb0829b0546058491540a7814e49e48de80990c36038ca3392ab0222056403d80d72f2644f40cf80332b92135c0298ed902264952053c09901c6519c30d807b278e06542e99491214e284c3098083014d038ebbe80e331126642071d77d231a01ec8de90ed011e03b49519889227a054407195a5252e060c92a814f254e13946ca40e3a37a03b49519889227a0544019977d231a43b4029816300f6035c93c80e3252e04fc52a802b06f2067c915977f044a4a7cbbd8471254e62fc4294175ab92194a04cc099254601ec0ba81aba9be5e4ccae417581324a8c076c07b02c65e5c015813e813305d493c80992efa4634c44913d237a054401981630092035c0d581a5284e227c451887711965dec95892a7092e0904239977500a23b6487680ed24a905d604c977d231a622489e91bd02a200cc0b1807b01ae069444f88a510ee5decbda92a725625dd41b6910d046243b410f922b24aa118c159816186e260fa071c08f237a49e40ab8d952ec2060c27282a324aa4a9c0ba922a813301ecbc992ab08ea46f4024807b01ae0264ad2807b2d3202dc1b981e70bba25e430c4099a27a00cc8de92ab02b26574b49808ba4f208ac0e9407ba37a035c2bc85850b0e4aac951804908ea038c89e803300f649e404590a702c206ec92a81bf24f244f40198049255646f4cae8d692982079c3168751033e4a9ca4990ed09ca56f404c81d3840e48020dfd017096a))) (q (ReplayFast.packedGroup 6 0x509c01c889f1116395c1a8835b2c9248aa007c00322de001c89e80ff2dd2222c44f94d8801b4aac001916f020e4abc86984e92f1e153a003c199000e000c8b791bd03264634006861b01ae5d5c1a8844a801b46f40c9918d000645bc0ce90a701ba332400f91bd000e17bc0068193231a0674853800f2556519c088800322de052c02285510ab64a8c24384650056009407d83851396145c93c92b1096a08cc50f4025a14e0374018800322de052c02280091db249e4b0a89cd051e31ca00fd1bd000e17bc0068193231a0674853800f2556519c08880dd0062000c8b7814b008a405c00f85510ab64a8cc2284870fc21194015842f067249e440d8ed91396495200fc0dd000633248b7400f811a0374018800322de041c955814b008a5bccc3498a52eae06942a9859b001e227cb49929f112e12e421a817b02f221342e3825105fe07f40e88868801f4aac001916f0aa2156c14c400d800e18ac0b4800322de46f40a5800d032606748c690a701ba62940d285511142369c0bb8edd253e29ec953400da37a035c0b48007000645bc0a58045202e019c951800d0b72369c2c9817708de125c94f92a7256200dc07e920100a6669c93c400da37a000c8b78193231a041c003816900ce4a8c2cb85ef0296154465a888d1122067476e8899121e429c0468a0d2e2e57340bc84b50e32170c12885ed2666650c94f8ae11b0a29ec2988cf6800f46f4001916f255e001c30d86210c3e4a9c9558493032605a42dc918d0aa256fc65a819d21da223485380ef1dba283425a88ee800f46f406b800322de0034bab8006801b00340078551255e000c8b78561254600948de814b01ae06944528045003e5a4c0b4800322de011480b820f003a4ac4119871b24f24804029c7932c290096018819d214d007e00e92b108fa120494f8a97254d00761a8800322de5ed49a4801c801f000c8b791bd01ae5e8c003400d800645bc8de90d3001a031c06b8134801b000c86992ab237a000c8b7814b00c232d4003c1932319001606b91bc8007003400791bd004a4abc00186210c3e4a9c955816302ed000e00680a7001e46f400192ab02c60014a609329223a16e458a846f091e124c24b92a3253e4a9c9588049006e039403d8c770282007c8c680291406069c118822721da495447d922a800b000c9558163001a029c00791bd010212241be87f500aa0d443f280052f6a5744405809324f24a7c9538157024e11e44539255097601dc853400580064aac00791bd01ae020402a837d0912058c9588cbd00ea4de489e803302a2069445088a31dba220c0558427253e11f4b49809b0c6e0014003805324564a9cbd4812506e2429ca13823501d102ae00697968103003c8de80d700064aac0b1800d014e4a8c02480c3254e11cc0408bcf18ee050400f913d231a00ac0d288a70066069c44f88a5096a5a4c876890b1256633410f8507253e108c25d8459214e1a6c07484972561020695184730092003c8de80d702c6003405380ab0b7a613424b929f256200dc21180752d26055c0a89279227a0dc40858a45245609542f3819d2c2a19d4853866b223212ec04040758466089c03a40ab86a2003c8de80d702c600343fa85b30fca01ecbda880b24f2055c09381a524aa227c725807710ee02ac853407b801e46f465e9379227a05440d2807b1145030e00186372555024e0b1800d308e1fd400791bd202e5ed4051870b24f200240a08351024d01ee9588cbd26f244f401988cb013601d693c83712455000e006800f004a4abc2cb80cf001e46f40ac8597001a029c01292af078e530403a995d29be4a8c23a855520fe25144a5890b1256117422b84212e96000c9534075979e558c9bc400d801e46f401292af202e01ec03a92ab0c3e003495185890b06024c1e3995d26f22ff408581090672205a055c0a72f3a43b2049c025255e003c8de80752556187c03d8551014e024c25a80ab09a24a9a055c15901ca0f1c8804093801a5ebc951400d801e46f403a92ab02b20094957861f00f61544053847530ee25144a3890b1dba2b8422b929f0842003404992a7091a11248de84b509a61bac85340938aa2029c03a92ab08ea003c8de815900f60094957861f30ee2514485845d08ae1084570929f129624ac001c0e50006141c281869b096a6324958407580f6058c00791bd004a4abc0558621254e124c2e0857d25461544053901706ea01d4ba98951231a00ac385974b25624a7c23b819f084604ec049827f21d901d680b857300f6058c00791bd004a4abc0558621254e124c2e080c324f20dd43fa857f0afa4a8c1a8844d00ea202c958812724aa0f3c07d8d532da208f491594270cea2dfa03ac3510fea058c00791bd00ea049c00440c3901e1f640c840ab816e01ee00791bd00f644f40a88025015618fc2be92a3254e186c2a88473014e003c8de8025255e05f4453889f096a242cbf097a5253e1084c66407b81560094007807b0c7d02ae30d800f237a009406b86372556031c0f381590fe204e42f3851104be59b410f929f006e11eccae80c300a65a4a00fc163001e46f480b815702a249e400f913c814f032c00780df014e03640558025018e079c3f885e70a2259b4cae40cb8196037e06c80ab001e009495792a70c7e138c2be92a281b302ac0078025255e033cc4f80cb0056) (q (ReplayFast.packedGroup 6 0x104402f83491d0e1e7c1e58fa100c652ea02fc2d500aa01141a8841300be0cac8f9805330a6488c014835f2a2245a2030c3171029017e16a841308220184418805f168209949ea9853031a47cc13e909a80c30b545c38407266e176c5b84055808a104c208835700aa0b54001832700c2019456a826527aa614c0c68b4122ba09f48364065882601540228003064e018416a82e106ae06dc032947f266e4cd43cf83491706176c6938d2b1a4601cca374065882601540228003064e018416a82db06ae0d440db877f00be0d241a28e87038e0f2c03180650f3e0b6c1a8841308223b8415a821b192606bca6a835322fd019602a82d500060114193805f05b6104c74383450692071c030835706a21044770821b035e030423086b30205018e1f88c1c80c30d440579595003e4f54a3f805f96e20fc45c34055808a0154193800280ab0d541ab83510826104402a8ad504ca2db410b8b872b0202bc8b0405586a2104c208805f07de2c5ca048b572672015202fc351082610445b8809100ab007c7704045808a0154209835522650116891841122820d440228413003e014c0038351008a02bc88283c3082644cc20881c907be0d14890832516e10156208914080a7592416a96d2808b10448a091030826371201dd57927e642fa00ec01d22e900e693e92c10ff24b1201bc3dd062a5442019cb5d216900c63c785cc80571e3c3cb998f0701007e765805f2a2100761ad9230801b1b0c40d4005a162000e0018005000f000c069800f000e65740cd90a701c24a9c31d803a8007003c955800322de001c89e80ff001a0074876801f254e519c2cc818f03364634853854f111a224476e887d207e13d4bce401f801a186c00792ab000e007c006861b09e6003c9558007227a657429f848d0f8e134428b81ed01f24ccc012ceab033d007e957861f00d246f200ec00d001e4aac2d0800d001e0074951801f254e519c075800f2556000c8b7855b000e44f4bd895932b92009c04490a732ba0094015821f011605ac028402b806660f4be840258536000c8b78007227a03fc0a48033008a12449588a7724aa104c15b82b301162a8c94b401f801e186c0039017015a201200ec00d0c36003c003801d28ce03bc24381a30a2d007607597b128b2564c04e9017003a051436f84db2f5d0076007800732b9003600792ab000645bc003913d01fe05240199015202200742a0853b003e4a8c23a800d110a223c4a4983d212257bc2d482f7164a2a7c1c9822d1f9d0036003913d000645bc0a488a3125200340d291bc801b003c955801f254611d4003913d003a000c8b780ff001a4a9c31d88f6801b0a1400792ab003a000c8b7800d0c5e247a006c00f2556007c9518475000e0074cae800322de44f407f814900660114957800d09c6019487685070a9e02cc448869910ca4ac43b3808a803f003c9558007227a0074cae800322de5ebc25a84d109ba4a9c853847f004a00ac8c6801f10de5f940b2401f801e4aac001916f000e44f40a48033111e2524c1e8c21003e16a2015c0ff2f4e50ac2a74025800e003ccae92ab2f5e134495391bd0bce025200fc351072649e42098009044608c4114922b256207e4900401d801e4aac001916f0ab64a8c2a880070131003e001916f000e44f40a490152022003c30d801f237a035c00e81a5113e228444588831346395c54685510a461eec17b838d2d3e49e446a97b5065e08b4958401d801e009400e8637254d0076007801f237a035c30d800322de001c89e814908e6120495192b1034a227c44589a31cae154400e4025801e007c8de80d70c36000c8b78007227a0524019834a803f06dc007c00f254e000c8b78007227a0524022801f010a11bc2478489092e4a7c95192b10056268c72b855106a2164c0128031031e46340cd90a704ea08b41139201058648aa018c00f237a0d4495892a3253e4a9c001916f000e44f40a48033008a00c491582c3240208b407e8df2806300cc02282271c5d00ae95892a7000645bc003913d029200cc448888b113e009403180d1046249e492a8413298e46f2012c0e501c2038c8de401f801e4a9c001916f000e44f407f8149003e05b438685c10aa204c4448802b004a149a015c00322de001c89e814900660114036881100124ac407384811e61009618c800322de001c89e81490066011493c942700de0024073822f10ca5f74240929f01e24ac200fc025231a003c95391bd01ca00ac00f800f254e000c8b78007227a03fc0a48033008a05bc8758455052e019c2a892b1254604c4448886501b6087c11890ed08c64952015c00f254e4abc31080b6804b46f4003913d001e4a9c072800322de03fc0a480250aa21ef40984025a37a003c95380e5000645bc8759617000645bc8de8007227a4a9c07292791b364a5c1a8835b24564c5418c81c3284d003e0038493001e00940d09113033d0096001916f0926003c8c68007227a46f412785510a4e066c853808d01fe0524098888d113205e417c889311d657340b685c10fea03e4028821f09e6165c80880b7009e18a493c8963073a0d74263400f801e063485380250aa2000c8b78007227a03fc0a48685096a04c44468edd2fca5244876400f804a15448de800f032a429a012c24f237a035c24990eb003f49e4001916f000e44f407f837b212e) (ReplayFast.packedGroup 6 0x11e11a82c2808b20b487f403f8e2a091a01dc25b03c10046008841680730a3c51240379042237a01ac2eb215d00c61ec811c8057208c53540278c9e439a00fca651e71007674386bf21910036038803e800b004c17782f1000e001403880c6800b0bc402786c7000a192486583bb081a003413292fb07be1e5c3cf87ab02320daca278181005d003600283b700020bac00a80070c2e0072002c3bb076e103406682ef05d60054003825f0ed61d941b389a1000a17b40c381851aa1000606682ef05d60bc400a800700020eac3f18399001a013c1dd86c706d63f5400f876b0eca0d9c24389a12646298c9bc8024803f1f8c17882ef073200341dd836b0f2e0b84009804f1db64ce43638fd5081a514c17583ab050200042a88015000e192497d81cd004e00ac88b81ad28ce098c00f83c31b1500ae3fa8bc1194a4a3c8da929123ea489494a815901ca00d41168047324d009ea5985910b1e117c0bf8614801b001c20c82f105de0e6440d876d0002001c006801300023adc01381850c29009e00982f105de0e6440d83093026009c75b81370a1a1f8c00083e12c3a1c241338615005e10c42f08d68804f0bbc178839910361da4066876305c2027c184814700266004b7586c70eda0bac00085510fea001c2c2817108ce5174013802d142209a41ec86150b86067405b9117070e012c57689952b9a023482d401da1621a2405b401385d60f54178801305d600540024013b0b21f940668109075604ba008c0070831003679c80b680170a940088c0a800f007441481af001a1fac7408031006e25dcbaa844d006e4de407b81af003a00344fe86fd1d0200dcbaa8413105210443f580310de25fb43bd86ff031e371c0cd80a5058e10c40a6897732a21e6442180611356662c377802b080a5024003800b036e53042f68441088a134404394710092004c01c8b831826327427d83e51bdd00de006801d0826104463180f280631044209800d003a26accc589fd0dde50240188237331e066c12b40139bf6464c9428013170500ae08b802b105d007e6248d8f07ca346a00ec053003a003463180f7035e01442088413003e0dfc1f98007001606dc0cc818f00760b54159821105565b4c8588015105e066c2f186f5014a00dc2c9848f1d120e0c0628430806f0a4401b403b831e06dc0cc8053003a003463180f7035e1044209801f07e6001c005803b21620154022801f078a307202ac05106fe0fcc1a7828920520a2c35993130fde111c24284430bda1a1c86084b11b8e5fd2029c00d0332147a006c41300a6016c02a81990019016e2f1801880ab014c02a800700162dbc5c483e51491015608b805380162e7200fc265080630da00ec413003a016c00f401d803a014a024d379231e49f48a0804502020c9cb0d96d3044a48c200ec18f000e012400e800b0826104416a805480b70664856405584d630741e2927d231e06640cd914121562b941939993110e21c402d4053800e0124858801d82be03dc209841104ca0074ac284032cf20c34abd94c9070208dc6a9998f1db60862024c413001606640069333036e045ca38818f0bc6172401bc615006d004e1e18bad087e45440099216808b450493e92050026463a01cca1b007244cc8f9918b1a620cac1f34039807246643fc919480730f0c5d6843f1fae004c8a84037a32e453c944801324290036665800c80170664005403381460c6c40d400da6665a44743400b808a0d44209841100aa003456a8265003a001c93e8f7b22ea3ca40e482170566014c1ef90ef240a0634855989301aa002a00ec0af006d003601c805f035e030416d8055008a0d4407b84130822001c93e8153064e00cc0068b83003e45d400e907d0396222435988eb258a08cc1cf400da4fa40841a886c30f7e00340c8848f1d120074161866a80670154209800700be0b6c16a803900663a1c8584033882610449998015006500e602f81af01820b6c02a804501ee104c20880630072123c744831b24fa4aec95992b702a60e4c024818f0336463c13a90aa80c701540db8411062e126c960403383be3a1c0198b8280bf018c00a933300be01541a881b70826104416581af022e17ac0ef834500662e0c60187d1049a01a403580650d221adc2db8d1680cb018c2088413036e0d4402a9333002a045c2f581df068a00cc6018069033606bc03585e317060194036848f185a019a036d0670b924d0a034c1df217e3144829824508a2066c1a28067b126133a032c015266606dc20984112812621436581170bd6066c85f8c5103be414c2288ccb0066133cc498c0280c70154209841124fa000c02a804506a2104c208806300ca0c9c5b84063808a0c9c0a9805f00aa0d44208806300ce01a4b248217240a00a40de822b2a2245d483e8887111222cc4759629073e09ac05f826280d30c9c0a983512462007411280af231e2b9444488eb072a0e7a033c35128124ce4918820116fd018e02a835108261044032405f80aa01141a884130822017c001806300cb024400f801c80c70c9c5ab405f80aa104c208927c80ab0d4407b84130822015402f80630006019405795110046045406483dd2446462c87383c30a390196208841300aa017c031806480c31f7c0308fcc80cb415c8b4406386a2085c99c8265281236842fe405f80060b5416d829b0826)))) (q (q (ReplayFast.packedGroup 6 0x64e46ff8c271cde20943554057822e199c00b85e31b0e310403089e88087199c02183cb06222e5400b85e32065010e33381170bc64ccc6fe80651ab100ce34886a48033199c00c8c810bd600cc08b93331a7201946ed4033802e0f2c2f583111b2e06a46ed40198cce00642f58ba0803317ac33385e3179200cc2f48018806717ac00a998b149500662f58bc30bd6005c24d8015298206a408b86510d3a1c3c00c83111d0200cc2f783f71fee316200ccd932d42364200bc0150bd22ff400b80191825005e00a80431706005c0308751002a17ac2f48bfd022e015c630404380860054b568c130bd22ff42f185eb00ae38ea021c0150bd22ff499985eb0085015e27f8015182617a45fe80170bc6045c2f5851500ad010e5e28c0713662f5a00bc015002e17a45fe4017802a016c9998e130f6e17ac6ef811718a61c6421e85e31c02127c01f81d500062e0c1f4826d04fa5ab447c957d1826221448a84ff060a4f3400b80432121015e412933303de005430d80571c4a39c46358e7f093e09449c194dd085217bc6478e650e5e4f6202bc015266607bc39a806300ae385463d4057904a094439a9333002a3234761904300ad018e71d8c611c9217cc25187ff287d00662f180152d5a2e0c00c81172666018c0338e7118d639fc0ea803e80cf4ccc08b80152d5a2e0c0338ec312b231ea033c11726660054b568b83136601960308b4c80c717ac52d4019803200542f58ddf26660ec200dc5f5003501861f2800280bf0ed41d9805080bb126c3fe405386121dda025c5250bea169c4d289310f66126c0d48ac3274200ac2a4823305f20c0cb0d404584ca07d201ad5c9057d00b612c82950de60a8200fc19b04ba01147a9801f00a600d402a802d0c7217b2016c25d1ea6011471a828f00ba017c01695e5127a021405485ec805b097441683e10dae046c02585ad0b6614dc054802d15f1017e407841e80bb202420f4055830a0b62029c25d1c6a0a3c02e893d00aa097471a828f00ba24f41f0999d1ea601140f3805280bb107c00f825d0a1a553a02ac40f25f5012e2ea85ec806b007c156801f3006062cc45401f803e012c56a825d006a1e7c02e404b84ba00d43cf83e1003e015412e80350f3e5404bff828f1c6a0d3c1f0801f0096107c05796c1000600240308185036e17248a7805f23010186001909b24462fdc873405f9d66490201ac035003e066420f405d87c201560c5841e806b5ffc12e999d1c6a0a3c71f801f15aa0d3c2ce86cb006a0bb402a95110006460c004928b24863acc8a84055851e38d471f825d333a007c56a834f0b3a01147054035883e007e025825d333a3d4c0228e35051e20b4be0893d25f60f841f697ff081e007c0c2818100aa393c0f1833f018a00d200fc28f1c6a38fc022825d1ea6667402597c1127a4bec1f097ff00ba4f5c3f9801f072e650c2c6401faffe012c1478e351c7e390c022825d1ea66674be0893d25f60f8402e87f30f3a1e3c207882d030a0bb40c0805f1c9e15ec0f1801e80bf031c2f6405d927a5404b24840f0b3a1fb402a816f2aea083c3454055818e014a025ce3f07f6012a029c1850bd9012ec2d95088073179c01acbc717ca30745f99001182900ce08b933300b6347c3fa8a4d1a7634e434e8c310066329c63e82cd13222634004895d136e314498b8cf9309e2ee46a0932725c620646a3403380061a741fe89ab002235041c587cb0e661ec458589ac805f06e400e80c680471f7c86d401d803a008c3a4821507fa616400083ad074a66cc19682730eee2a6c236820b1209007600e801516d500961d68010804703341fe864a803f10c4017401d87aa0eb4c2c80130002001400a841f03720cb43bb94eb15362cfc00e801f21624f3c762401f9d4e42c200ec41f0eee06cc14d819b11de13442f095930c2a172401c834f2149004e1d283b70002107c0088b37000a0a6c205830700ba0f82002c005065a1d1c0008785000a50cc20780010eee1a1440d400d92361df2002d98b002a2e74000841f0e8e000400a933705e63f7ca1983ed002600cc3ef93dd003a1a444f68777003e0e2c1db83b9001a097c17f82e311e2235c01180250f5e0012012cb850662047c0124023876e0034a1983ed266e1d1c00089ed05c623c446b87770772097c1c580150fbe662c17980f5017a013c0118493090e04f47ea859103e230244f98b528067007c3a38fdf00020054156841f21623ba44f68035006303d4185401f80020eec20f401d98122f1c5d98b6b134e66f4469401380021d1c38f87750a1e1e14363804f083d00367ef842c800b1f7c6048b85176616545a940018002020ca19400185c2004c002800108160042000c2ef05c2004c0008053147e087400382f1000a003417586170062007405b8689003e547c2f0851b251249048c08a91229d007601882f105c20004003801305de00140068617003a0bac05b801f02d2064c1e9804a80630334029800100260bbc0028a3f05d60b84c14836709a2132428580332186206c3b9846b02c63fbc018801080a7000400382f100260bbc00680150bda015475b818500a501560028010806760a4490803280a7185c16c404b92421924095810f07c1007600982ef000a00740948193002200cc1e98eb70c92648200ec2ef000a0bac00e40499056041201ac3b70069) (q (ReplayFast.packedGroup 6 0x1ad402b870f0d220014019882100d61f5c1f8939f137e26f44e08fad14ce216432a85250a7201a42ee80b72bd601ba002c00500ae010405b8047002a01bc057809912de001402b802300de2aa40594023800a015c02080b700de13ec023802307fe0264491807f00da1cdc348808d0c8a583422985ef09de36d4041c4a300c201ce2f08068808f008c1ff8024804702644bd88c9000a015c03f806d0e6e01ac011804700ca012c3ed968530e219e4143801500ba1a4422987df2d2e55243df881500ce0fb4037951d04a60aa42768dbe808f5414011c047015201ac02080b7013225ec002805700fe01b439b806500961f6cb4298710cf2005402e86910046165c099806f143201a2023c06b008202644bd800500ae01fc036873710520fec041883f00120274055806500961f6cb4298710cf20a1c00a805d0d221d5422987bf152a008c3938deb102a011c91d8073014615dc099852f081e02d40cf40ab800a020c420883f0bde010405b809900ae02ac034806f13a202ce2f080608157001403f8009013a17bc03780991246001402b807f00da1cdc27d89d10946018427780bb279e114c14781c52999029e2f38060813302ac05b8041836e001402b80a707fe010421b80c68083010404c40ab800a015c05584fb00dd02ae4d680b30bde02fc202806b015600141fd96971096583400a808d018502fe05988f3017e01a42f9806e8187623c03140bf8bde02fc00280570bc2018438883ff2a92583400a87cd00c902fe033807f00da01ac4c4817300de17dc6a78074816702cc03489552cae01ba059c61b12ca1894059849b002902ce2cb80050b3201d4234860d1d02353ca828a1480ff26ac03f400581660014cc5809880ff10043a7807e812b025403440a98e9601fa02dc1b71592147c1d095530fca02a40ee979300b502a63f283ad02122b24ab185b30151010e12c8042817b1f841d3881480171c8417582590e9207043fd8f190592002ccc340b3815650a2057d6a100d101fe05388450fbe01fc04c40a7815e50cc3a3994b12f2029c04c40af80ae06dc461807303cd02b6a5983e3296101060558041080a112a055c3fb014f1e7c97d807f0fd61bfc225884880ff1fa43cf83fb07ba0614308807e814b02e475340a381ea124c0274017836e031a001c003002d027e00194548073000c01c409d800609ba04dc003098102660018a42812b000c3264093800642c2048c0030789023600188dc8117000c8464089800652ea042c003103902060018ea080f7000c50240778006280203ac00317c901be0018bd880db000c5b5406b80062e72034c00317e5019e0018bb280cb000c608406380062e12030c003178d017e0018b5280bb000c60440319e3207040188ce680b70c3cc87403b861e00ea02bc0031829012e00198bc80871d2467386f91e3100fe3a4830905ba1dc2019c003183900863cf88090691006e27d84088033398c4e0852b0faa1ccc2fa87bb0476189a001c5e90005005e5f986011839005600b8c188017002c99f83a106861b041a7400b8d6e1abc02f834e8007016c00d8003002a008400c8d2b20ee002c00b8a7d137a257400a87cb093614949f286d91a5100662f580210036000c83b800b002e00cc6ee8733003100ce00b87b520ee002c00185f50f96127c24d802b15860c741e64021802e002c3e590770096000a00dc75120ee002c00180170bd6006a001c015036a178c0018b79174e0f945a44015a0ee002c41880170bc6005401080330b920d32019c5eb1775008624d8032802b00542f183a1215a047cb568017001641dc3e5802100965ab45f74021893600840198df50f1637fa00ac01500b6005c00585eb1c09005600b800b00b60f1c41880151532389a010c7cb0bf235944988939136e24ec4d7883500424c949d0872f0fde53c2019c7b30f9617d4015852515860bd42d3838b069224c4c79401989361ed43e588210bea149481d8c710f0e1e24146400b80660064999800a80335ab40198c170cce00cc00a80190a3e2e7a00cc5e9006600643338017002a530401f80433272018470b4043807e00542f494c100660e8c00b403f803200542f494c109fe005c08f81090066199c39185e3007e010c02b8e9b0f9e182402e405789fe17c46fc8ecd03520c8a021c0170cce006401980150bd2530427f85e3007e010c02b87ed002a53040198667002e36f43d9849b0742116c2e4893280af00cc00a80170cce00642f494c1007e13fc76696a10781010e7648bad1d9a06a44928dce807f13fc38887cc806717a40198019096a005c00a8827022e4ccc01f96ad0e3a1d1c2f29885010620fc35287752cbe268424d8b07169a2d3c64a8646807f015c00c80330bd24ccc00a94c1022e005c01f804300c313fc38899391d9a1f340d48925172900fe24d8c05007e653c9fb403f89361494602803f1e562e040ea8c8a80af0c44333801700ae2a845cc4057862200542f480192982005c021993926663e32021c0150bd20064a6080172666199cc9c8baa806717a42f18043002a530402b8063002e1f44030811700321c5433389e93272126c0d48391189e37fc0ea98851002020c01940638032199c00b96ad0bc664e40d48dfe80af01840218019002e015cb5685e3327236e2030c117008600643338017331627f44d585e30e5e) (ReplayFast.packedGroup 6 0x5274053400d800600340588063002e20440084017800a00cc00b806d0e82009400683d5004601d403587d7005602dc2fc883d137e25bc01682cb0002015c96182130166184a016c0230056003418c8017004a000c016805713ce0024008809d0772028c022402d967e43ac386841c805700ac00083368057001401180250bba00e200bc003005616d400b402b801a00940118075000a00cc05b85f925864fec3094025801a0f5403583bf000a00cc1fa808900c6000c011859705ee001401983f500da01d43eb882100de027c9d389bd0a4615b449f8a670ace0194124805c80470014019800d07aa01ac3eb882d000615443f18209009a16b42d7805700c602dc008804f05ee1eec408880f047e034cb62802b032201a401183f527f601b2011d14113ce45d40918007093246fa006c003000a00cc033802500d61f5c1f88011076e0ee41dd881100c600340368023041216bc1cc8057146a024c04396c513cd008e01180b700ce0094035800500660fc403a85f90c2e4b0a011c00d00da00441db806300060ee4033802500d6001401985ad036e01c4011809305d2106a011c7d7013e26a200bc1b70b66030420d400d80220edc03180031012203c033802500d6005c02f80930019005e001801110220eec1db8067000a00cc012806b07e200c416a802d00ae028c4f3400d800a00cc1f893850b2a015c868805c8007008c00683ed0006001401983ad00d60fc41fa806700da098400b80470081005e1d6800d000a00cc03583f100ce02b41fa806d002e0fb40018035008f0994b6b4035aa0209841dd83b9075a54f43f187970f560c4c409859109162ce4a5780c1058a0b0401a807901d610540a294c4802f00340018005006601d400b80b70bf2008c1d6969900d60fc41fa806700da54049ea83690b8a174c309404180024f6a011c00d07da004200bc00d07da00441d68016801b010454d801700822a6c035881b076e018c17b838b000a00cc00180650fa602dc3738069008e01d43f188130f7e0174011812d06ca17844718061001a01ba011c0410fc6204c3df805d1faa008c0018065000a00cc5318fc5090e1a4c02b80010eed011e41085f90442446a020c023000a00cc34886c70d86015c02e870f0082005c046404180461b1c361805d092a1a440028033000601943e983d5075a558c72c806700c61ebc41c805f00ae1c3c002803300220ff40368047008258cc9cf404780ae001401981e7008e02da020c00703360a3a011c003004601ac00e83d5075a558c72c8a9b00ce018c3df805d0d9e512c41c824100be3e54147402fa61a0d1c094824100a20304a1a402380060194011804100ea0014019881b0d22012401786da8093001404f80328083206c3489813000a00cc00180650e721f4c3f1953d1f8a205c031812d0f7e0bdc472805d00da4e7400280330fa6190c4df89bd1f5a25bc2638969134e01a402f80610bba12ac05b806f1636015a011c351000a00cc00180650e721f4c32183b700c60bdc0118691100e2034020807f137e26f44bd867708a60124263806880ff0eec00280330006019439c87d3273e20f402b85ef019a1eb473d40418d220014019800300ca1ce403a802f013e16ea017c9bf12f626e40374023876e018c17b80050066000c03287d31042008c3df88130fc601d40178057273e08844de4023876e018c17b838b000a00cc00180650e721f4c410805d0f72008c03a802f00ae4e7c34989bf137a25ec47095890cee157c1b2402f809e0eec0018065000a00cc0178301016e143c2fc8061005301bc36d85350d99008e02e8fd5076e018c17b804f07760e2c0018065000a00cc3f188130052015c000802f060202dc07a850f00c201bc011895900ce422402f40298fa64e7c34989bd2cb23f12011c351076e018c02e883900be1f8c1dd800300ca01740028033017206cc4cf828f0836015c153869300525fac7e24003800a00cc3f0802310262a6c3df806b00ba1f5c001806707e2010429280690bba01bc05b873f0bf620f44df891b0efa02ca001c023153601ac00280330fc2204c3cb800300ea148c05480408007024402f80231536206c7ea8005006601bc39f80ab1c1202b404c85fb00fe000a056c06b000a00cc1f683f5015a098403640ab8046024402f8a9b00d61f844098797000a00cc2f7809901530fd4a80806c8133550c03187e10046204c3df805d03aa2a6c03582f7000a00cc3eb881b07161ebc020883d137e26f47d688d725fe14f419940918fc2008c40987972a120fb40208525331201a2020c7e10046204c3df805d0c82550c0318a9b00d60bdc00280330fae206c1c587af104225b4c2589bd03f64e7ca1c80568047550c031800500661a4435a86b100ae0174320870f00460f5403587d705ee01049cf89bd098e01a42ee808d816e006e00d806e8083008c1ea806b0d76001401983ed07ea01b43a680410776013c060939901d6106a020c02307aa01ac002803307ea0c8403640238d620174aa18063000a00cc0338023075a3964020805f10720fb4825809080ff177405b40418d6a015c358805d00462984002803301221c3c35d86bd0081011e17c87b90e1e3ce41c385ef26ca0e6c48889be8083015c3488005006601bc00d80b70362079a00dc5fb0035008eaa1806300ce0be4358805d0f72))) (q (ReplayFast.packedGroup 5 0x2dc00683ed001200740358007000a00cc373807280230024000872128220194066801d001602dc006800500ea0044030804301350046002803307da17e40144009801602dc002803300ae002403a80110cfe0182008c0090016015c00380b7000a00cc03a801900e5002600580030b6216bc0438009000e1eec3f1801300ae0c6405b800d07da165c00b806b075a107c19e803b03d60174387801b0eaa004200dc05d000a00cc02b87330036018405d828f1c7e073cb6686570d26019200dc4b5087a609cca192ce802f0c6405b83ed000a00cc1a886e7081601a4050818500c20b6427f85ef0989004e001800b000a015c1358007016e00341f6859700660a6c1fe82d500d600243eb82f72d6626fc4de89c112de238442c952500c2594427f82310c52059cc4682ce8023001400d8032800f0014031800700da004c1db8109000600cc008841f001205b40d98017013a02f454a80650d22125c4b3833d03d201aa008c063000e01b400980570006002c002800f016e00341f6859700660b2c008826b05ca0ba41f5839911f201d444287d50bf2148c731867f137e26f4030896f126a24fc0c485690ace017454687b70e1e152c26f829300f900460058005000e01b40098057016e00341f680030066017c3718c510e26081454a86910035001e1db800b001a0fb4001800500660a6c1fe808900d61f5c55c89510022015c9cf89bb2606001c156884f056e0ac402f802717da0d040478f4f2ec1001e00183b7000e05b40d98017152a125c01780970f4a1eac19d8197139a0a3c02f401783320082008c10900022cfc156816d040a0ef2005c00d002e000c2d985b50022021c2d6807507da001401981b73292213c005806100ae40040ff4017800616cc2da8011010e005c1d6901c802f000c2d985b50022021c00680050816005c00f838900c5007e0018005001a102c035803300da1d042d680750a461eec01b8065003e17bc02a842a803f01ac17b80030b5a01d4291800500661f5400683ed104220f44de893f14ce538c02e40178c66007a008c011000616b40068005002e008c320864300ba01943df80590fc21c1c13b8a9508160ddca774023802e004403380030b5a01d4291800500661f5400683ed00460ff465e806d00c6024c86f402380be00440338251000616b403a85230b6616d40068005006601ac20580c11efa018c04987bb07b5005e00185ad00ea148c00280330b2e1a4400b86b100ca180c037401780062044348801100ce017c2d985b5001a0fb4002805d2d12018c02d901d0182102a008c0030b5a01d400280330faa00341f683f900da1d042ee80690102) (q (ReplayFast.packedGroup 4 0xc04a400780c2178400080950009000e00180b7000a000400a8a9900dd001600280328007170c0ff4001800a00cc001800d07da002c05b80070632002402f800100ae1c4c007809307aa0fe4035809d2d6626fc4b7829300dd0006004805f000e002c00683ed000a00cc00e806b0fae00440368741049a004c41e89bf000239f40fd94390095004e002840b006617bc02a80848003002402f800d000e0044036824d000a00cc3a0801d00020fb4410801304f2005c02e8641130201bc0028033104262b4041401792f62324002803300da1d040358821119e01940258643050e0aa403784eb1301004e4bd88c90012017c0068007002201b4126800500661d0400e806b00020c6400583ed10424044009805d119e3b4437d803d00ca012c3e396d3050e0aa4037908509d609ec9be4013a02223047d6800900be0034003801100da093400280330e82208438b92ff1a4a260425c806100de2a940394011803a01ac17b875100be0fb4002803300ee01ec14d83f921a2019c045805d04a2618cb4481d50e2e23cc4788fad1182235c97f94510cb627cc23e8231071e0b42004c003001200740008b3f0e42504400885b10026339c3a482d7007d004e00580030022004c0068009003a00142d88001167e102c12e90891d8a029402940138016) (ReplayFast.packedGroup 0 0x28001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39503 : (runProg 6 (evenMask 217) (s39503,get4 s39503 0) p39503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h62 h64 h78 h79 h94 h96 h103 h106 h110 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39503 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3076,(R (R Z6532 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z935,(R (R (R Z4113 u15 15) u62 62) u79 79),(R (R (R Z7530 u64 64) u94 94) u128 128),Z935⟩,⟨(R u96 Z1588 96),(R (R Z5041 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2415,Z5563,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z171 68),Z3412,Z6803,(R u68 Z171 68)⟩,⟨Z1098,Z4354,(R (R Z7717 u64 64) u128 128),Z1098⟩,⟨(R u4 Z1837 4),Z5172,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,(R (R Z5741 u62 62) u103 103),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z392 1),Z3629,Z7048,(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),Z4660,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2050,(R Z5301 u62 62),Z2050,Z2050⟩,⟨(R u117 Z2747 117),Z5966,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3799,(R (R Z7291 u64 64) u128 128),(R u78 Z633 78)⟩,⟨Z1389,(R (R Z4948 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2228,Z5414,Z2228,Z2228⟩,⟨(R u57 Z2920 57),Z6286,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 (R u53 Z3116 53) 57),(R (R Z6600 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R Z4182 u62 62),Z7586,(R u4 Z973 4)⟩,⟨Z1659,Z5061,Z1659,Z1659⟩,⟨Z2463,(R Z5655 u103 103),Z2463,Z2463⟩⟩,⟨⟨(R u65 Z218 65),Z3470,(R Z6843 u94 94),(R u65 Z218 65)⟩,⟨Z1137,(R Z4416 u62 62),(R Z7748 u94 94),Z1137⟩,⟨(R u53 Z1881 53),(R Z5192 u62 62),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2679,(R Z5800 u62 62),Z2679,Z2679⟩⟩,⟨⟨(R u42 Z450 42),Z3683,(R (R Z7094 u64 64) u128 128),(R u42 Z450 42)⟩,⟨Z1294,Z4690,Z1294,Z1294⟩,⟨Z2083,(R Z5329 u103 103),Z2083,Z2083⟩,⟨(R u117 Z2783 117),Z6034,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z758,Z3841,Z7420,Z758⟩,⟨(R u96 Z1421 96),(R (R Z4967 u15 15) u79 79),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u42 Z2253 42),Z5453,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z2939 121),(R (R Z6345 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨Z88,Z3257,Z6666,Z88⟩,⟨(R u68 Z1012 68),(R Z4248 u62 62),(R (R Z7631 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z1739,Z5094,Z1739,Z1739⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5689,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z291,Z3531,Z6910,Z291⟩,⟨Z1177,Z4511,(R (R Z7790 u64 64) u128 128),Z1177⟩,⟨(R Z1946 u46 46),(R Z5220 u62 62),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2704,Z5824,Z2704,Z2704⟩⟩,⟨⟨Z543,Z3721,(R (R Z7144 u64 64) u128 128),Z543⟩,⟨Z1330,(R (R Z4905 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u42 Z2152 42),Z5362,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u53 Z2821 53),Z6114,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z833,Z3885,Z7461,Z833⟩,⟨Z1448,(R (R Z4997 u15 15) u79 79),Z1448,Z1448⟩,⟨(R Z2294 u106 106),Z5490,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2976 121),Z6406,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3352,Z6736,(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z4303,(R (R Z7672 u64 64) u128 128),(R u117 Z1064 117)⟩,⟨Z1799,Z5135,Z1799,Z1799⟩,⟨Z2605,(R Z5717 u103 103),Z2605,Z2605⟩⟩,⟨⟨(R u4 Z347 4),Z3575,Z6977,(R u4 Z347 4)⟩,⟨(R u96 Z1217 96),Z4610,(R (R Z7841 u64 64) u128 128),(R u96 Z1217 96)⟩,⟨Z1973,(R Z5263 u103 103),Z1973,Z1973⟩,⟨(R u53 Z2727 53),Z5849,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3759,(R (R Z7226 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1359,(R (R Z4929 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2207,Z5396,Z2207,Z2207⟩,⟨Z2891,Z6182,Z2891,Z2891⟩⟩,⟨⟨Z891,(R (R Z4076 u15 15) u79 79),Z7509,Z891⟩,⟨(R Z1498 u94 94),(R (R Z5023 u15 15) u79 79),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z5530 u62 62),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R u121 Z3027 121),Z6484,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3088,(R Z6549 u94 94),(R u1 Z12 1)⟩,⟨Z945,(R (R Z4118 u15 15) u79 79),Z7544,Z945⟩,⟨Z1597,(R (R (R Z5045 u15 15) u62 62) u79 79),Z1597,Z1597⟩,⟨Z2430,Z5567,Z2430,Z2430⟩⟩,⟨⟨Z175,Z3418,(R (R Z6817 u64 64) u128 128),Z175⟩,⟨Z1114,(R Z4364 u62 62),(R (R Z7731 u64 64) u128 128),Z1114⟩,⟨(R u68 Z1853 68),Z5177,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2661,(R (R Z5748 u62 62) u103 103),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z404 1),Z3641,Z7075,(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),Z4671,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2056,Z5311,Z2056,Z2056⟩,⟨(R u117 Z2751 117),Z5982,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z651 u79 79),Z3808,(R (R Z7342 u64 64) u128 128),(R Z651 u79 79)⟩,⟨Z1393,(R (R Z4952 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2235,Z5424,Z2235,Z2235⟩,⟨(R u57 Z2927 57),Z6302,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u117 Z3142 117) 121),(R (R Z6626 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),Z4194,(R Z7594 u94 94),(R u4 Z982 4)⟩,⟨(R u65 Z1692 65),(R Z5071 u62 62),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5662 u103 103),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z244,Z3477,Z6853,Z244⟩,⟨Z1155,Z4480,(R Z7760 u94 94),Z1155⟩,⟨(R u117 Z1903 117),Z5200,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,Z5806,Z2690,Z2690⟩⟩,⟨⟨(R u78 Z478 78),Z3691,Z7119,(R u78 Z478 78)⟩,⟨Z1302,(R Z4701 u62 62),Z1302,Z1302⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5334,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u117 Z2787 117),Z6054,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z3860,(R (R Z7433 u64 64) u128 128),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1425 96),(R (R Z4972 u15 15) u79 79),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2267,(R Z5461 u103 103),Z2267,Z2267⟩,⟨(R u121 Z2943 121),Z6358,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3261 u128 128),Z6682,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,Z4268,Z7641,Z1018⟩,⟨(R Z1760 u106 106),(R Z5100 u62 62),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5695,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z328 u79 79),Z3540,Z6933,(R Z328 u79 79)⟩,⟨Z1181,(R Z4527 u103 103),Z7801,Z1181⟩,⟨(R u110 Z1952 110),Z5228,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2710,Z5831,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z548 4),Z3727,Z7160,(R u4 Z548 4)⟩,⟨(R Z1337 u94 94),(R (R Z4913 u15 15) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z5370 u103 103),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u117 Z2836 117),(R Z6130 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z849 65),Z3914,Z7468,(R u65 Z849 65)⟩,⟨Z1459,(R (R Z5001 u15 15) u79 79),Z1459,Z1459⟩,⟨(R Z2318 u46 46),Z5496,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z2999,Z6422,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3359,(R (R Z6747 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1070,Z4322,Z7679,Z1070⟩,⟨Z1815,(R Z5141 u103 103),Z1815,Z1815⟩,⟨Z2609,(R Z5724 u103 103),Z2609,Z2609⟩⟩,⟨⟨(R u68 Z361 68),Z3585,(R Z6995 u94 94),(R u68 Z361 68)⟩,⟨(R u96 Z1222 96),Z4633,(R (R Z7852 u64 64) u128 128),(R u96 Z1222 96)⟩,⟨Z1986,Z5278,Z1986,Z1986⟩,⟨(R u53 Z2732 53),Z5859,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3763,(R (R Z7247 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1369,(R (R Z4934 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2212,(R Z5401 u62 62),Z2212,Z2212⟩,⟨Z2898,Z6214,Z2898,Z2898⟩⟩,⟨⟨Z901,(R (R Z4090 u15 15) u79 79),Z7513,Z901⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R Z5029 u15 15) u79 79),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨(R u110 (R u78 Z2390 78) 110),(R Z5536 u103 103),(R u110 (R u78 Z2390 78) 110),(R u110 (R u78 Z2390 78) 110)⟩,⟨(R u121 Z3037 121),(R (R Z6491 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3098,(R (R (R Z6565 u64 64) u94 94) u128 128),(R u1 Z18 1)⟩,⟨Z954,Z4130,(R (R Z7556 u64 64) u128 128),Z954⟩,⟨(R u96 Z1640 96),(R (R (R Z5049 u15 15) u62 62) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5573,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩⟩,⟨⟨(R u1 Z192 1),Z3427,Z6826,(R u1 Z192 1)⟩,⟨(R Z1124 u94 94),Z4386,(R Z7736 u94 94),(R Z1124 u94 94)⟩,⟨(R u68 Z1860 68),Z5183,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2666,(R (R Z5752 u62 62) u103 103),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z422 65),Z3649,(R (R Z7081 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z4679,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2073,Z5319,Z2073,Z2073⟩,⟨(R u53 Z2756 53),Z6002,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3828,Z7385,(R u78 Z683 78)⟩,⟨Z1398,(R (R Z4958 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2239,(R Z5443 u103 103),Z2239,Z2239⟩,⟨(R u121 Z2931 121),Z6314,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3211,Z6642,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z4230,(R (R Z7604 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1706,Z5076,Z1706,Z1706⟩,⟨Z2485,(R Z5678 u62 62),Z2485,Z2485⟩⟩,⟨⟨(R Z254 u14 14),Z3491,Z6871,(R Z254 u14 14)⟩,⟨Z1160,Z4491,(R (R (R Z7768 u64 64) u94 94) u128 128),Z1160⟩,⟨(R u117 Z1917 117),Z5207,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2694,Z5813,Z2694,Z2694⟩⟩,⟨⟨(R Z515 u15 15),Z3707,Z7125,(R Z515 u15 15)⟩,⟨Z1311,(R Z4716 u62 62),Z1311,Z1311⟩,⟨(R u121 Z2125 121),Z5339,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2807 53),Z6082,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z797 78),Z3866,Z7441,(R u78 Z797 78)⟩,⟨Z1430,(R (R Z4976 u15 15) u79 79),Z1430,Z1430⟩,⟨Z2278,Z5478,Z2278,Z2278⟩,⟨(R u57 Z2948 57),Z6374,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3321,(R (R Z6706 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),Z4286,(R Z7649 u94 94),(R u53 Z1032 53)⟩,⟨(R Z1764 u106 106),Z5111,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2560,Z5699,Z2560,Z2560⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3548,Z6940,(R (R Z333 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),(R (R Z4546 u62 62) u103 103),(R (R Z7811 u64 64) u128 128),(R Z1207 u32 32)⟩,⟨(R u110 Z1961 110),Z5250,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2716,(R Z5837 u62 62),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z557 4),Z3735,(R (R Z7172 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1341,(R (R Z4918 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2189,Z5384,Z2189,Z2189⟩,⟨Z2859,Z6150,Z2859,Z2859⟩⟩,⟨⟨Z865,(R (R Z4058 u15 15) u79 79),(R (R Z7482 u64 64) u128 128),Z865⟩,⟨Z1472,(R (R (R Z5006 u15 15) u79 79) u103 103),Z1472,Z1472⟩,⟨(R u110 Z2323 110),(R Z5504 u62 62),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨(R u57 Z3003 57),Z6442,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3376,Z6779,(R u68 Z163 68)⟩,⟨Z1084,Z4338,(R Z7688 u94 94),Z1084⟩,⟨(R u4 Z1822 4),Z5158,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2621,(R Z5729 u103 103),Z2621,Z2621⟩⟩,⟨⟨(R u68 Z371 68),Z3593,(R (R Z7015 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u96 Z1228 96),(R Z4642 u62 62),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2001,Z5289,Z2001,Z2001⟩,⟨(R u117 Z2738 117),(R Z5864 u62 62),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z595,Z3780,Z7259,Z595⟩,⟨Z1375,(R (R Z4938 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2217,Z5405,Z2217,Z2217⟩,⟨(R Z2907 u128 128),(R (R Z6230 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z911,(R (R Z4095 u15 15) u79 79),Z7520,Z911⟩,⟨Z1566,(R (R Z5033 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2402,(R Z5541 u103 103),Z2402,Z2402⟩,⟨(R u121 Z3041 121),Z6502,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3102,Z6581,(R u65 Z23 65)⟩,⟨Z966,Z4162,Z7567,Z966⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R (R Z5054 u15 15) u62 62) u79 79),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5582 u62 62),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩⟩,⟨⟨(R u65 Z208 65),Z3443,Z6834,(R u65 Z208 65)⟩,⟨(R Z1128 u94 94),Z4402,(R Z7742 u94 94),(R Z1128 u94 94)⟩,⟨Z1865,(R Z5188 u62 62),Z1865,Z1865⟩,⟨Z2671,(R Z5794 u62 62),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z430 65),Z3674,Z7089,(R u65 Z430 65)⟩,⟨Z1288,Z4684,Z1288,Z1288⟩,⟨(R Z2079 u103 103),Z5323,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2763 53),Z6020,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z3835,(R (R Z7397 u64 64) u128 128),(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1415 u32 32),(R (R Z4962 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u42 Z2243 42),Z5449,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2935 121),Z6330,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3234 u64 64),(R (R Z6650 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z4242,Z7620,(R u68 Z1004 68)⟩,⟨(R u42 Z1720 42),(R Z5086 u62 62),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u110 Z2493 110),Z5683,(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u78 Z268 78),Z3503,(R (R Z6883 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1165,(R Z4506 u62 62),Z7784,Z1165⟩,⟨Z1931,Z5214,Z1931,Z1931⟩,⟨Z2699,Z5819,Z2699,Z2699⟩⟩,⟨⟨Z529,Z3713,(R Z7134 u94 94),Z529⟩,⟨Z1317,(R Z4730 u62 62),Z1317,Z1317⟩,⟨(R u42 Z2138 42),Z5357,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u53 Z2817 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u96 Z803 96),Z3881,(R Z7446 u94 94),(R u96 Z803 96)⟩,⟨(R u96 Z1438 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2290 u106 106),Z5484,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2955 57),Z6394,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3337,Z6716,(R u4 Z147 4)⟩,⟨(R u117 Z1053 117),Z4294,Z7661,(R u117 Z1053 117)⟩,⟨Z1788,(R Z5127 u103 103),Z1788,Z1788⟩,⟨Z2585,(R Z5703 u62 62),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z340 4),Z3568,(R (R Z6958 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1212,Z4599,(R (R Z7826 u64 64) u128 128),Z1212⟩,⟨Z1966,Z5255,Z1966,Z1966⟩,⟨(R u53 Z2722 53),Z5842,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3741,Z7199,(R u4 Z564 4)⟩,⟨Z1348,(R (R Z4922 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2196,Z5391,Z2196,Z2196⟩,⟨(R Z2881 u64 64),(R (R Z6166 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z887,(R (R Z4065 u15 15) u79 79),Z7496,Z887⟩,⟨Z1487,(R (R (R (R Z5010 u15 15) u62 62) u79 79) u103 103),Z1487,Z1487⟩,⟨(R u110 Z2376 110),Z5525,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u57 Z3013 57),(R Z6454 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3384,Z6790,(R u68 Z167 68)⟩,⟨Z1091,Z4344,(R (R (R Z7696 u64 64) u94 94) u128 128),Z1091⟩,⟨(R u4 Z1831 4),Z5168,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,(R Z5734 u103 103),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z378 68),Z3601,(R (R Z7035 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),Z4651,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2036,Z5294,Z2036,Z2036⟩,⟨(R u117 Z2742 117),(R Z5871 u62 62),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3787,(R (R Z7277 u64 64) u128 128),(R (R Z620 u14 14) u15 15)⟩,⟨Z1384,(R (R Z4944 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2222,Z5409,Z2222,Z2222⟩,⟨(R Z2911 u128 128),(R Z6254 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z916,(R (R Z4106 u15 15) u79 79),(R Z7525 u94 94),Z916⟩,⟨(R u96 Z1581 96),(R (R Z5037 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2407,Z5558,Z2407,Z2407⟩,⟨Z3072,Z6522,Z3072,Z3072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3078 u64 64),(R Z6538 u94 94),(R u1 Z7 1)⟩,⟨Z938,(R (R (R Z4114 u15 15) u62 62) u79 79),Z7536,Z938⟩,⟨Z1590,(R (R Z5042 u15 15) u79 79),Z1590,Z1590⟩,⟨Z2418,(R Z5564 u62 62),Z2418,Z2418⟩⟩,⟨⟨(R u68 Z172 68),Z3413,(R (R Z6805 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1101,Z4358,Z7720,Z1101⟩,⟨(R u4 Z1838 4),Z5173,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,(R Z5742 u103 103),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z395 1),Z3633,(R (R Z7052 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u57 Z1254 57),(R Z4666 u62 62),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2052,Z5304,Z2052,Z2052⟩,⟨(R u117 Z2748 117),Z5970,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3801,(R (R Z7292 u64 64) u128 128),(R u78 Z634 78)⟩,⟨Z1390,(R (R Z4949 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2230,(R Z5417 u62 62),Z2230,Z2230⟩,⟨(R u57 Z2921 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 (R u53 Z3122 53) 57),Z6602,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z4184 u62 62),(R (R Z7587 u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R u1 Z1663 1),Z5065,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,(R Z5657 u103 103),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z219 65),Z3471,(R Z6845 u94 94),(R u65 Z219 65)⟩,⟨Z1146,Z4418,(R (R (R Z7753 u64 64) u94 94) u128 128),Z1146⟩,⟨(R u53 Z1885 53),Z5193,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2680,Z5801,Z2680,Z2680⟩⟩,⟨⟨(R u42 Z456 42),Z3684,(R (R Z7106 u64 64) u128 128),(R u42 Z456 42)⟩,⟨Z1296,Z4696,Z1296,Z1296⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5331,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2784 117),Z6042,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3854,(R (R Z7422 u64 64) u128 128),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1422,(R (R (R Z4968 u15 15) u79 79) u103 103),Z1422,Z1422⟩,⟨(R u42 Z2254 42),(R Z5457 u103 103),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2940 121),(R (R Z6346 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3258 u128 128),(R (R Z6669 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z4254,(R (R Z7632 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1741,Z5095,Z1741,Z1741⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5692,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z302 u15 15),Z3536,Z6911,(R Z302 u15 15)⟩,⟨Z1178,Z4512,(R (R Z7795 u64 64) u128 128),Z1178⟩,⟨(R Z1948 u46 46),Z5221,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2706,Z5825,Z2706,Z2706⟩⟩,⟨⟨(R Z544 u79 79),Z3722,Z7149,(R Z544 u79 79)⟩,⟨Z1334,(R (R Z4906 u15 15) u79 79),Z1334,Z1334⟩,⟨(R u42 Z2156 42),(R Z5365 u103 103),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u53 Z2822 53),Z6118,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z840 65),Z3886,Z7462,(R u65 Z840 65)⟩,⟨Z1450,(R (R Z4998 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2295,(R Z5492 u62 62),Z2295,Z2295⟩,⟨(R u121 Z2977 121),(R Z6410 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3353,(R Z6738 u94 94),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),(R Z4306 u62 62),Z7675,(R u117 Z1065 117)⟩,⟨Z1805,(R Z5136 u62 62),Z1805,Z1805⟩,⟨Z2606,(R Z5718 u103 103),Z2606,Z2606⟩⟩,⟨⟨(R u4 Z351 4),Z3577,(R (R Z6981 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1218,(R Z4616 u62 62),(R (R Z7842 u64 64) u128 128),Z1218⟩,⟨Z1982,(R Z5264 u103 103),Z1982,Z1982⟩,⟨(R u53 Z2728 53),(R Z5852 u62 62),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3760,Z7232,(R u68 Z581 68)⟩,⟨Z1363,(R (R Z4930 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2208,Z5397,Z2208,Z2208⟩,⟨Z2892,Z6190,Z2892,Z2892⟩⟩,⟨⟨Z895,(R (R (R Z4078 u15 15) u79 79) u103 103),Z7510,Z895⟩,⟨Z1499,(R (R Z5026 u15 15) u79 79),Z1499,Z1499⟩,⟨(R u110 (R u78 Z2384 78) 110),Z5531,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R u121 Z3028 121),Z6486,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3092,(R Z6550 u94 94),(R u1 Z13 1)⟩,⟨Z948,(R (R Z4120 u15 15) u79 79),(R (R Z7545 u64 64) u128 128),Z948⟩,⟨(R Z1605 u79 79),(R (R Z5046 u15 15) u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2433,Z5568,Z2433,Z2433⟩⟩,⟨⟨(R u1 Z176 1),Z3422,Z6818,(R u1 Z176 1)⟩,⟨Z1115,Z4366,(R (R Z7732 u64 64) u128 128),Z1115⟩,⟨(R u68 Z1854 68),Z5179,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2662,(R Z5749 u103 103),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z415 65),Z3642,Z7076,(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z4674,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2068,(R Z5312 u62 62),Z2068,Z2068⟩,⟨(R u117 Z2752 117),Z5986,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3823,(R (R Z7352 u64 64) u128 128),(R u78 Z679 78)⟩,⟨Z1394,(R (R Z4954 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2236,Z5425,Z2236,Z2236⟩,⟨(R u57 Z2928 57),Z6306,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u117 Z3148 117) 121),(R (R Z6628 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),Z4198,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u4 Z984 4)⟩,⟨(R u65 Z1694 65),Z5072,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u110 Z2481 110),Z5672,(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨(R Z249 u14 14),Z3479,(R (R Z6855 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1156,Z4486,(R (R (R Z7762 u64 64) u94 94) u128 128),Z1156⟩,⟨(R u117 Z1905 117),Z5201,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2691,Z5808,Z2691,Z2691⟩⟩,⟨⟨(R Z490 u106 106),Z3692,Z7120,(R Z490 u106 106)⟩,⟨Z1305,(R Z4702 u62 62),Z1305,Z1305⟩,⟨(R u57 Z2095 57),Z5336,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2788 117),Z6058,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z3861,Z7437,(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1426 96),(R (R Z4973 u15 15) u79 79),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2273,(R (R Z5462 u62 62) u103 103),Z2273,Z2273⟩,⟨(R u121 Z2944 121),(R Z6362 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3263,(R (R Z6685 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z4272 u103 103),(R (R Z7642 u64 64) u128 128),Z1023⟩,⟨Z1761,Z5101,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5696 u62 62),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3543,Z6934,(R (R Z329 u79 79) u103 103)⟩,⟨Z1182,(R Z4536 u103 103),(R (R Z7802 u64 64) u128 128),Z1182⟩,⟨Z1954,Z5229,Z1954,Z1954⟩,⟨Z2713,(R Z5833 u62 62),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z551 4),Z3729,(R (R Z7162 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1338,(R (R Z4914 u15 15) u79 79),Z1338,Z1338⟩,⟨(R u42 Z2160 42),(R (R Z5371 u62 62) u103 103),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u117 Z2843 117),Z6134,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z851 65),Z3963,(R (R Z7473 u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1461,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1461,Z1461⟩,⟨(R Z2320 u46 46),Z5498,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3000 57),Z6426,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3372,Z6759,(R u68 Z160 68)⟩,⟨Z1076,(R Z4326 u103 103),(R (R Z7681 u64 64) u128 128),Z1076⟩,⟨(R Z1816 u103 103),(R Z5145 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2610,(R Z5725 u103 103),Z2610,Z2610⟩⟩,⟨⟨(R u68 Z365 68),Z3586,(R Z6998 u94 94),(R u68 Z365 68)⟩,⟨(R u96 Z1223 96),Z4634,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1990,(R Z5283 u62 62),Z1990,Z1990⟩,⟨(R u53 Z2735 53),(R Z5860 u62 62),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3775,(R Z7251 u94 94),(R u68 Z589 68)⟩,⟨Z1370,(R (R (R Z4935 u15 15) u62 62) u79 79),Z1370,Z1370⟩,⟨Z2213,Z5402,Z2213,Z2213⟩,⟨Z2901,Z6222,Z2901,Z2901⟩⟩,⟨⟨Z903,(R (R Z4092 u15 15) u79 79),Z7514,Z903⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R Z5030 u15 15) u79 79),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z5538 u103 103),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R u121 Z3038 121),(R (R Z6492 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3099 u128 128),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u65 Z20 65)⟩,⟨Z956,Z4134,(R (R Z7560 u64 64) u128 128),Z956⟩,⟨(R u96 Z1649 96),(R (R Z5051 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2450 u79 79),Z5574,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u65 Z202 65),Z3428,Z6827,(R u65 Z202 65)⟩,⟨Z1125,Z4390,(R Z7738 u94 94),Z1125⟩,⟨(R u68 Z1862 68),Z5184,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2667,Z5789,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z424 65),Z3651,(R Z7085 u94 94),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z4680,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,Z5320,Z2076,Z2076⟩,⟨(R u53 Z2757 53),Z6006,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z3829,(R (R Z7387 u64 64) u128 128),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1403,(R (R Z4959 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2240,Z5446,Z2240,Z2240⟩,⟨(R u121 Z2932 121),Z6318,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3231,Z6644,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),Z4236,Z7607,(R u4 Z990 4)⟩,⟨Z1712,Z5080,Z1712,Z1712⟩,⟨Z2487,Z5679,Z2487,Z2487⟩⟩,⟨⟨(R u78 Z262 78),Z3493,(R (R Z6873 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1161,Z4498,(R (R Z7775 u64 64) u128 128),Z1161⟩,⟨(R Z1919 u103 103),Z5208,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2695,(R Z5816 u62 62),Z2695,Z2695⟩⟩,⟨⟨Z517,Z3708,(R (R Z7127 u64 64) u128 128),Z517⟩,⟨Z1312,Z4719,Z1312,Z1312⟩,⟨(R u121 Z2126 121),(R Z5352 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2808 53),Z6090,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z3868,(R (R Z7443 u64 64) u128 128),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1431 96),(R (R (R Z4977 u15 15) u62 62) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2285,Z5480,Z2285,Z2285⟩,⟨(R u57 (R u42 Z2949 42) 57),Z6378,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3323,(R (R Z6708 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),Z4288,(R Z7650 u94 94),(R u53 Z1038 53)⟩,⟨Z1765,Z5112,Z1765,Z1765⟩,⟨Z2576,(R Z5700 u62 62),Z2576,Z2576⟩⟩,⟨⟨Z334,Z3550,Z6941,Z334⟩,⟨(R Z1208 u32 32),(R (R Z4548 u62 62) u103 103),(R (R Z7816 u64 64) u128 128),(R Z1208 u32 32)⟩,⟨Z1963,Z5251,Z1963,Z1963⟩,⟨Z2717,Z5838,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z560 4),Z3737,Z7191,(R u4 Z560 4)⟩,⟨Z1342,(R (R (R Z4919 u15 15) u62 62) u79 79),Z1342,Z1342⟩,⟨Z2193,Z5386,Z2193,Z2193⟩,⟨Z2865,Z6158,Z2865,Z2865⟩⟩,⟨⟨Z879,(R (R Z4060 u15 15) u79 79),(R (R Z7487 u64 64) u128 128),Z879⟩,⟨Z1473,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1473,Z1473⟩,⟨(R u110 Z2325 110),Z5505,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨(R u57 Z3010 57),(R (R Z6446 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3378,Z6781,(R u68 Z164 68)⟩,⟨Z1087,Z4341,(R Z7689 u94 94),Z1087⟩,⟨(R u4 Z1825 4),Z5162,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2622,(R (R Z5730 u62 62) u103 103),Z2622,Z2622⟩⟩,⟨⟨(R u68 Z372 68),Z3594,(R (R Z7021 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1231,(R Z4644 u62 62),Z1231,Z1231⟩,⟨Z2030,(R Z5290 u62 62),Z2030,Z2030⟩,⟨(R u117 Z2739 117),(R Z5866 u62 62),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z599,Z3782,Z7262,Z599⟩,⟨Z1377,(R (R Z4940 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2219,(R Z5406 u62 62),Z2219,Z2219⟩,⟨Z2908,Z6234,Z2908,Z2908⟩⟩,⟨⟨Z913,(R (R Z4098 u15 15) u79 79),(R (R Z7521 u64 64) u128 128),Z913⟩,⟨Z1568,(R (R (R Z5034 u15 15) u62 62) u79 79),Z1568,Z1568⟩,⟨Z2403,Z5551,Z2403,Z2403⟩,⟨Z3050,Z6506,Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3103 u128 128),Z6582,(R u65 Z24 65)⟩,⟨Z967,Z4166,Z7576,Z967⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5055 u15 15) u79 79),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2454,Z5583,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z212 65),Z3445,(R (R Z6838 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1129,Z4406,(R Z7745 u94 94),Z1129⟩,⟨Z1871,Z5189,Z1871,Z1871⟩,⟨Z2673,Z5795,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z431 65),Z3675,Z7090,(R u65 Z431 65)⟩,⟨Z1290,(R Z4685 u62 62),Z1290,Z1290⟩,⟨(R Z2080 u103 103),(R Z5325 u62 62),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2780 117),Z6022,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z3837,Z7408,(R u110 (R u78 Z693 78) 110)⟩,⟨Z1418,(R (R Z4963 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u42 Z2244 42),Z5450,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u121 Z2936 121),Z6338,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3235 u64 64),(R (R Z6652 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z4243,(R (R Z7622 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨(R u42 Z1726 42),Z5087,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u110 Z2495 110),Z5684,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u78 Z274 78),Z3505,Z6886,(R u78 Z274 78)⟩,⟨Z1169,(R Z4508 u62 62),(R (R Z7786 u64 64) u128 128),Z1169⟩,⟨Z1937,Z5215,Z1937,Z1937⟩,⟨Z2700,(R Z5821 u62 62),Z2700,Z2700⟩⟩,⟨⟨Z535,Z3716,(R Z7135 u94 94),Z535⟩,⟨Z1322,(R Z4731 u62 62),Z1322,Z1322⟩,⟨(R u42 Z2140 42),Z5359,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u53 Z2818 53),Z6102,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u96 Z804 96),Z3882,(R Z7447 u94 94),(R u96 Z804 96)⟩,⟨(R u96 Z1439 96),(R (R Z4994 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2291 u106 106),(R Z5486 u62 62),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z6398 u64 64) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3339,Z6718,(R u4 Z150 4)⟩,⟨(R u117 Z1056 117),Z4296,Z7665,(R u117 Z1056 117)⟩,⟨Z1789,Z5130,Z1789,Z1789⟩,⟨Z2600,Z5704,Z2600,Z2600⟩⟩,⟨⟨(R u4 Z341 4),Z3570,Z6965,(R u4 Z341 4)⟩,⟨(R u96 Z1213 96),Z4600,(R (R Z7831 u64 64) u128 128),(R u96 Z1213 96)⟩,⟨(R u110 Z1967 110),(R Z5256 u62 62),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u53 Z2724 53),Z5843,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3750,(R (R Z7201 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1349,(R (R Z4923 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2198,Z5392,Z2198,Z2198⟩,⟨Z2882,(R (R Z6168 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z888,(R (R Z4067 u15 15) u79 79),(R (R Z7500 u64 64) u128 128),Z888⟩,⟨(R Z1495 u94 94),(R (R (R Z5011 u15 15) u79 79) u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u110 Z2377 110),Z5526,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u57 Z3014 57),(R Z6456 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3385,(R (R Z6792 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1092,Z4346,Z7699,Z1092⟩,⟨(R u4 Z1833 4),Z5169,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,(R (R Z5736 u62 62) u103 103),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z379 68),Z3603,(R (R Z7036 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u57 Z1244 57),Z4652,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2038,(R Z5296 u62 62),Z2038,Z2038⟩,⟨(R u117 Z2743 117),Z5954,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3789,Z7280,(R (R Z621 u14 14) u15 15)⟩,⟨Z1386,(R (R Z4945 u15 15) u79 79),Z1386,Z1386⟩,⟨Z2223,(R Z5410 u62 62),Z2223,Z2223⟩,⟨(R u57 Z2914 57),Z6266,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z917,(R (R Z4108 u15 15) u79 79),(R Z7526 u94 94),Z917⟩,⟨(R u96 Z1583 96),(R (R Z5038 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2409,Z5559,Z2409,Z2409⟩,⟨(R Z3073 u64 64),Z6524,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3086,(R Z6545 u94 94),(R u1 Z8 1)⟩,⟨Z941,(R (R (R Z4115 u15 15) u62 62) u79 79),(R (R Z7538 u64 64) u128 128),Z941⟩,⟨Z1592,(R (R Z5043 u15 15) u79 79),Z1592,Z1592⟩,⟨(R Z2426 u15 15),Z5565,(R Z2426 u15 15),(R Z2426 u15 15)⟩⟩,⟨⟨(R u68 Z173 68),Z3415,(R Z6808 u94 94),(R u68 Z173 68)⟩,⟨Z1103,Z4359,(R (R Z7722 u64 64) u128 128),Z1103⟩,⟨(R u68 Z1848 68),Z5174,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2659,(R Z5743 u103 103),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z396 1),Z3635,(R (R Z7067 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R u121 Z1265 121),(R Z4668 u62 62),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2053,(R Z5305 u62 62),Z2053,Z2053⟩,⟨(R u117 Z2749 117),Z5974,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3803,(R (R Z7306 u64 64) u128 128),(R u78 Z635 78)⟩,⟨Z1391,(R (R (R Z4950 u15 15) u62 62) u79 79),Z1391,Z1391⟩,⟨Z2233,Z5419,Z2233,Z2233⟩,⟨(R u57 Z2922 57),Z6294,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 (R u53 Z3123 53) 57),Z6606,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z4186,(R Z7588 u94 94),(R u4 Z978 4)⟩,⟨Z1680,Z5066,Z1680,Z1680⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5660 u103 103),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z225,Z3472,(R Z6846 u94 94),Z225⟩,⟨Z1151,(R Z4471 u103 103),(R Z7756 u94 94),Z1151⟩,⟨(R u53 Z1888 53),Z5194,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2681,Z5802,Z2681,Z2681⟩⟩,⟨⟨(R Z461 u14 14),Z3686,Z7112,(R Z461 u14 14)⟩,⟨Z1299,Z4698,Z1299,Z1299⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5332,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 Z2785 117),Z6046,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3858,Z7428,(R (R Z780 u14 14) u15 15)⟩,⟨Z1423,(R (R Z4970 u15 15) u79 79),Z1423,Z1423⟩,⟨(R u42 Z2256 42),(R Z5458 u103 103),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z2941 121),Z6350,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3259 u128 128),(R (R Z6670 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),Z4258,(R Z7633 u94 94),(R u68 Z1015 68)⟩,⟨Z1744,Z5098,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5693,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),Z3538,(R (R Z6916 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1179,(R Z4524 u103 103),(R (R Z7796 u64 64) u128 128),Z1179⟩,⟨(R Z1949 u46 46),Z5223,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2707,(R Z5826 u62 62),Z2707,Z2707⟩⟩,⟨⟨(R Z545 u79 79),Z3725,(R (R Z7151 u64 64) u128 128),(R Z545 u79 79)⟩,⟨(R Z1335 u94 94),(R (R Z4907 u15 15) u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z5366 u103 103),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u117 Z2833 117),Z6122,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z3898 u15 15) u79 79),Z7465,(R u65 Z843 65)⟩,⟨Z1453,(R (R Z4999 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2310,Z5493,Z2310,Z2310⟩,⟨(R u121 Z2979 121),Z6416,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3355,Z6740,(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R Z4308 u62 62),Z7676,(R u117 Z1067 117)⟩,⟨(R Z1813 u103 103),Z5137,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2607,(R Z5722 u103 103),Z2607,Z2607⟩⟩,⟨⟨(R u4 Z352 4),Z3579,Z6986,(R u4 Z352 4)⟩,⟨(R u96 Z1219 96),Z4626,Z7846,(R u96 Z1219 96)⟩,⟨Z1984,(R Z5265 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2729 53),(R Z5855 u62 62),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3761,(R (R Z7237 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1364,(R (R Z4931 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2209,Z5398,Z2209,Z2209⟩,⟨Z2895,Z6206,Z2895,Z2895⟩⟩,⟨⟨Z897,(R (R (R Z4080 u15 15) u79 79) u103 103),(R (R Z7511 u64 64) u128 128),Z897⟩,⟨Z1505,(R (R (R Z5027 u15 15) u62 62) u79 79),Z1505,Z1505⟩,⟨(R u110 Z2388 110),(R Z5534 u103 103),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u121 Z3029 121),(R (R Z6489 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3093,(R Z6558 u94 94),(R u1 Z14 1)⟩,⟨Z950,Z4122,(R (R Z7551 u64 64) u128 128),Z950⟩,⟨(R u96 Z1637 96),(R (R Z5047 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2439,(R Z5570 u62 62),Z2439,Z2439⟩⟩,⟨⟨(R u1 Z180 1),Z3424,Z6823,(R u1 Z180 1)⟩,⟨Z1118,Z4374,(R Z7733 u94 94),Z1118⟩,⟨(R u68 Z1857 68),(R Z5181 u62 62),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2663,(R (R Z5750 u62 62) u103 103),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z418 65),Z3645,Z7077,(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z4676,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2070,Z5313,Z2070,Z2070⟩,⟨Z2753,(R Z5990 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z680 78),Z3826,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u78 Z680 78)⟩,⟨Z1396,(R (R (R Z4955 u15 15) u79 79) u103 103),Z1396,Z1396⟩,⟨Z2237,Z5427,Z2237,Z2237⟩,⟨(R u57 Z2929 57),(R Z6309 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u117 Z3149 117) 121),Z6630,(R u65 Z33 65)⟩,⟨(R u4 Z986 4),Z4206,Z7599,(R u4 Z986 4)⟩,⟨(R u65 Z1698 65),Z5073,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u110 Z2482 110),Z5673,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R Z250 u14 14),Z3485,Z6857,(R Z250 u14 14)⟩,⟨Z1157,Z4488,(R Z7766 u94 94),Z1157⟩,⟨(R u117 Z1907 117),Z5204,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2692,(R Z5809 u62 62),Z2692,Z2692⟩⟩,⟨⟨Z493,Z3694,Z7122,Z493⟩,⟨Z1307,(R Z4704 u62 62),Z1307,Z1307⟩,⟨(R u121 Z2121 121),Z5337,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2789 117),Z6074,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z3862,Z7438,(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1427 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2274,(R Z5463 u103 103),Z2274,Z2274⟩,⟨(R u121 Z2945 121),(R Z6364 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3317,(R (R Z6686 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),Z4280,(R Z7644 u94 94),(R u53 Z1027 53)⟩,⟨(R Z1762 u106 106),Z5103,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5697,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z330 u103 103),Z3546,Z6935,(R Z330 u103 103)⟩,⟨Z1186,(R Z4542 u103 103),Z7806,Z1186⟩,⟨(R u110 Z1955 110),(R Z5233 u62 62),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2714,Z5834,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z554 4),Z3732,Z7170,(R u4 Z554 4)⟩,⟨(R Z1339 u94 94),(R (R Z4915 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z5372 u103 103),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u117 Z2845 117),Z6142,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z859,(R (R Z4050 u15 15) u79 79),Z7476,Z859⟩,⟨Z1469,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1469,Z1469⟩,⟨Z2321,Z5500,Z2321,Z2321⟩,⟨(R u57 Z3001 57),Z6430,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3373,(R (R Z6763 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1081,(R Z4328 u103 103),(R (R Z7686 u64 64) u128 128),Z1081⟩,⟨(R Z1817 u103 103),(R (R Z5146 u62 62) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2611,(R Z5726 u103 103),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z366 68),Z3589,(R (R (R Z7000 u64 64) u94 94) u128 128),(R u68 Z366 68)⟩,⟨Z1224,Z4635,Z1224,Z1224⟩,⟨Z1995,Z5285,Z1995,Z1995⟩,⟨(R u53 Z2736 53),Z5861,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3776,(R Z7252 u94 94),(R u68 Z590 68)⟩,⟨Z1372,(R (R Z4936 u15 15) u79 79),Z1372,Z1372⟩,⟨Z2215,Z5403,Z2215,Z2215⟩,⟨Z2904,Z6224,Z2904,Z2904⟩⟩,⟨⟨Z905,(R (R Z4093 u15 15) u79 79),Z7516,Z905⟩,⟨Z1553,(R (R Z5031 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u110 (R Z2395 u106 106) 110),(R Z5539 u103 103),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨(R u121 Z3039 121),(R Z6494 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3100 u128 128),(R (R (R Z6567 u64 64) u94 94) u128 128),(R u65 Z21 65)⟩,⟨Z961,Z4142,(R (R Z7565 u64 64) u128 128),Z961⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5052 u15 15) u62 62) u79 79),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5575 u62 62),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩⟩,⟨⟨(R u65 Z206 65),Z3430,(R (R Z6828 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R Z1126 u94 94),Z4398,(R Z7739 u94 94),(R Z1126 u94 94)⟩,⟨(R u68 Z1863 68),(R Z5185 u62 62),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2668,Z5790,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z427 65),Z3671,Z7086,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z4682,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2077 u103 103),Z5321,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2759 53),Z6010,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z3830,(R (R Z7391 u64 64) u128 128),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1404,(R (R Z4960 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2241,Z5447,Z2241,Z2241⟩,⟨(R u121 Z2933 121),Z6322,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3232 u64 64),Z6646,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),Z4238,Z7613,(R u68 Z999 68)⟩,⟨(R u42 Z1717 42),Z5081,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2489,Z5680,Z2489,Z2489⟩⟩,⟨⟨(R u78 Z263 78),Z3495,(R (R Z6877 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1162,Z4500,Z7777,Z1162⟩,⟨Z1924,Z5210,Z1924,Z1924⟩,⟨Z2697,Z5817,Z2697,Z2697⟩⟩,⟨⟨(R Z518 u15 15),Z3710,(R Z7128 u94 94),(R Z518 u15 15)⟩,⟨Z1313,(R Z4724 u62 62),Z1313,Z1313⟩,⟨(R u121 Z2128 121),Z5355,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2809 53),Z6094,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z799 78),Z3875,(R Z7444 u94 94),(R u78 Z799 78)⟩,⟨(R u96 Z1432 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2287,Z5481,Z2287,Z2287⟩,⟨(R u57 Z2950 57),Z6382,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3325,(R (R Z6710 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),Z4290,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u53 Z1041 53)⟩,⟨Z1782,(R Z5113 u62 62),Z1782,Z1782⟩,⟨Z2581,Z5701,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z335 4),Z3563,Z6943,(R u4 Z335 4)⟩,⟨(R u96 Z1210 96),(R Z4550 u103 103),Z7821,(R u96 Z1210 96)⟩,⟨(R u110 Z1964 110),Z5252,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z2718,Z5839,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z561 4),Z3738,Z7196,(R u4 Z561 4)⟩,⟨Z1346,(R (R Z4920 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2194,(R Z5388 u62 62),Z2194,Z2194⟩,⟨Z2878,Z6160,Z2878,Z2878⟩⟩,⟨⟨Z882,(R (R Z4062 u15 15) u79 79),(R (R Z7488 u64 64) u128 128),Z882⟩,⟨Z1484,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1484,Z1484⟩,⟨(R u110 Z2328 110),Z5507,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u57 Z3011 57),(R (R Z6448 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3380,(R Z6783 u94 94),(R u68 Z165 68)⟩,⟨Z1088,Z4342,(R Z7691 u94 94),Z1088⟩,⟨(R u4 Z1827 4),(R Z5163 u62 62),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,(R Z5731 u103 103),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z373 68),Z3595,(R (R Z7026 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1235,Z4646,Z1235,Z1235⟩,⟨Z2032,Z5291,Z2032,Z2032⟩,⟨(R u117 Z2740 117),(R Z5868 u62 62),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z618,Z3784,(R (R Z7264 u64 64) u128 128),Z618⟩,⟨Z1379,(R (R (R Z4941 u15 15) u79 79) u103 103),Z1379,Z1379⟩,⟨Z2220,Z5407,Z2220,Z2220⟩,⟨(R Z2909 u128 128),Z6238,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z914,(R (R Z4100 u15 15) u79 79),(R Z7522 u94 94),Z914⟩,⟨Z1571,(R (R Z5035 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2404,Z5555,Z2404,Z2404⟩,⟨Z3052,Z6510,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3104 u128 128),Z6589,(R u65 Z25 65)⟩,⟨Z968,Z4174,(R (R Z7577 u64 64) u128 128),Z968⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5056 u15 15) u62 62) u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2459,(R Z5584 u62 62),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z213 65),Z3446,(R Z6839 u94 94),(R u65 Z213 65)⟩,⟨Z1134,Z4410,(R Z7746 u94 94),Z1134⟩,⟨(R u53 Z1874 53),(R Z5190 u62 62),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2677,Z5796,Z2677,Z2677⟩⟩,⟨⟨Z436,Z3677,Z7092,Z436⟩,⟨Z1291,(R Z4686 u62 62),Z1291,Z1291⟩,⟨(R Z2081 u103 103),Z5326,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2781 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z3839,(R (R Z7410 u64 64) u128 128),(R u110 (R u78 Z696 78) 110)⟩,⟨(R Z1419 u32 32),(R (R (R Z4964 u15 15) u62 62) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u42 Z2245 42),Z5451,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2937 121),Z6340,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3237,Z6654,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z4244,Z7625,(R u68 Z1008 68)⟩,⟨(R u42 Z1729 42),Z5088,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2498,Z5686,Z2498,Z2498⟩⟩,⟨⟨Z277,Z3527,(R (R Z6900 u64 64) u128 128),Z277⟩,⟨Z1172,Z4509,Z7788,Z1172⟩,⟨Z1940,Z5216,Z1940,Z1940⟩,⟨Z2701,Z5822,Z2701,Z2701⟩⟩,⟨⟨(R Z540 u79 79),Z3718,(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z540 u79 79)⟩,⟨Z1328,(R Z4732 u62 62),Z1328,Z1328⟩,⟨(R u42 Z2145 42),Z5360,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u53 Z2819 53),Z6106,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z811,Z3883,(R (R (R Z7452 u64 64) u94 94) u128 128),Z811⟩,⟨Z1444,(R (R Z4995 u15 15) u79 79),Z1444,Z1444⟩,⟨(R Z2292 u106 106),Z5487,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2973 121),(R (R Z6400 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3341,Z6725,(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),Z4298,(R (R Z7666 u64 64) u128 128),(R u117 Z1058 117)⟩,⟨Z1790,Z5131,Z1790,Z1790⟩,⟨Z2601,Z5706,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z345 4),Z3572,(R (R Z6970 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1215,Z4604,(R (R Z7832 u64 64) u128 128),Z1215⟩,⟨(R u110 Z1968 110),Z5257,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2725 53),(R Z5845 u62 62),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3756,(R (R Z7214 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1351,(R (R Z4925 u15 15) u79 79),Z1351,Z1351⟩,⟨Z2202,Z5393,Z2202,Z2202⟩,⟨(R Z2883 u64 64),Z6174,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z889,(R (R Z4068 u15 15) u79 79),Z7501,Z889⟩,⟨(R Z1496 u94 94),(R (R Z5021 u15 15) u79 79),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u110 (R u78 Z2378 78) 110),Z5528,(R u110 (R u78 Z2378 78) 110),(R u110 (R u78 Z2378 78) 110)⟩,⟨(R u57 Z3015 57),Z6462,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3386,Z6795,(R u68 Z169 68)⟩,⟨Z1093,Z4350,(R (R Z7704 u64 64) u128 128),Z1093⟩,⟨(R u4 Z1834 4),(R Z5170 u62 62),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,(R Z5737 u103 103),Z2646,Z2646⟩⟩,⟨⟨Z384,Z3613,Z7038,Z384⟩,⟨(R u57 Z1245 57),Z4657,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2039,Z5297,Z2039,Z2039⟩,⟨(R u117 Z2744 117),Z5958,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3792,(R (R Z7282 u64 64) u128 128),(R u78 Z631 78)⟩,⟨Z1387,(R (R Z4946 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2224,Z5412,Z2224,Z2224⟩,⟨(R u57 Z2916 57),Z6270,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z919,(R (R Z4110 u15 15) u79 79),(R Z7528 u94 94),Z919⟩,⟨(R u96 Z1584 96),(R (R Z5039 u15 15) u79 79),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2412,Z5560,Z2412,Z2412⟩,⟨(R Z3074 u64 64),Z6526,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3087,(R Z6546 u94 94),(R u1 Z9 1)⟩,⟨Z942,(R (R (R Z4116 u15 15) u62 62) u79 79),Z7540,Z942⟩,⟨Z1594,(R (R Z5044 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2428,Z5566,Z2428,Z2428⟩⟩,⟨⟨(R u68 Z174 68),Z3417,Z6813,(R u68 Z174 68)⟩,⟨Z1105,(R Z4362 u62 62),(R (R Z7726 u64 64) u128 128),Z1105⟩,⟨(R u68 Z1851 68),(R Z5176 u62 62),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2660,(R (R Z5745 u62 62) u103 103),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z398 1),Z3637,Z7071,(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z4670,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2055,Z5309,Z2055,Z2055⟩,⟨(R u117 Z2750 117),Z5978,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z644,Z3806,(R (R Z7319 u64 64) u128 128),Z644⟩,⟨Z1392,(R (R Z4951 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2234,Z5423,Z2234,Z2234⟩,⟨(R u57 Z2926 57),Z6298,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 (R u117 Z3136 117) 121),Z6622,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z4190,(R Z7592 u94 94),(R u4 Z980 4)⟩,⟨(R u65 Z1689 65),Z5069,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5661 u62 62) u103 103),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z228,Z3475,(R (R (R Z6847 u64 64) u94 94) u128 128),Z228⟩,⟨Z1153,(R Z4472 u103 103),(R (R (R Z7758 u64 64) u94 94) u128 128),Z1153⟩,⟨(R u53 Z1891 53),Z5196,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2684,(R Z5805 u62 62),Z2684,Z2684⟩⟩,⟨⟨(R u78 Z472 78),Z3690,(R (R Z7117 u64 64) u128 128),(R u78 Z472 78)⟩,⟨Z1300,Z4700,Z1300,Z1300⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5333,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u117 Z2786 117),Z6050,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3859,Z7429,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1424,(R (R Z4971 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u42 Z2258 42),(R Z5460 u103 103),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2942 121),Z6354,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3260 u128 128),Z6678,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),Z4266,Z7635,(R u68 Z1016 68)⟩,⟨Z1750,Z5099,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5694,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z310,Z3539,(R (R Z6931 u64 64) u128 128),Z310⟩,⟨Z1180,(R Z4525 u103 103),Z7797,Z1180⟩,⟨(R Z1950 u46 46),(R Z5224 u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2709,Z5827,Z2709,Z2709⟩⟩,⟨⟨Z546,Z3726,(R (R Z7157 u64 64) u128 128),Z546⟩,⟨(R Z1336 u94 94),(R (R Z4909 u15 15) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z5369 u103 103),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u117 Z2834 117),Z6126,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z845 65),Z3910,(R (R Z7467 u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1458,(R (R (R Z5000 u15 15) u62 62) u79 79),Z1458,Z1458⟩,⟨(R Z2316 u46 46),Z5494,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z2981 121),Z6418,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3357,Z6745,(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z4310,(R (R Z7677 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨(R Z1814 u103 103),(R Z5140 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2608,(R (R Z5723 u62 62) u103 103),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z353 4),Z3583,(R (R Z6991 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1221,Z4628,(R (R Z7847 u64 64) u128 128),Z1221⟩,⟨Z1985,(R (R Z5266 u62 62) u103 103),Z1985,Z1985⟩,⟨(R u53 Z2731 53),(R Z5858 u62 62),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3762,Z7242,(R u68 Z586 68)⟩,⟨Z1367,(R (R Z4933 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2210,Z5399,Z2210,Z2210⟩,⟨Z2897,Z6210,Z2897,Z2897⟩⟩,⟨⟨Z899,(R (R Z4088 u15 15) u79 79),(R Z7512 u94 94),Z899⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5028 u15 15) u79 79),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u110 (R u78 Z2389 78) 110),(R Z5535 u103 103),(R u110 (R u78 Z2389 78) 110),(R u110 (R u78 Z2389 78) 110)⟩,⟨(R u121 Z3036 121),(R (R Z6490 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3094,(R Z6562 u94 94),(R u1 Z15 1)⟩,⟨Z952,Z4126,Z7554,Z952⟩,⟨(R u96 Z1638 96),(R (R Z5048 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2448 u103 103),Z5571,(R Z2448 u103 103),(R Z2448 u103 103)⟩⟩,⟨⟨(R u1 Z186 1),Z3425,Z6824,(R u1 Z186 1)⟩,⟨(R Z1123 u94 94),(R Z4378 u103 103),(R Z7735 u94 94),(R Z1123 u94 94)⟩,⟨(R u68 Z1859 68),Z5182,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2665,(R Z5751 u103 103),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z3647,Z7079,(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z4678,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2072,Z5315,Z2072,Z2072⟩,⟨(R u53 Z2754 53),Z5994,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z3827,(R (R Z7369 u64 64) u128 128),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1397,(R (R Z4957 u15 15) u79 79),Z1397,Z1397⟩,⟨Z2238,(R Z5429 u62 62),Z2238,Z2238⟩,⟨(R u121 Z2930 121),(R Z6310 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3206 u94 94) u128 128),Z6634,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z4212 u103 103),Z7602,(R u4 Z987 4)⟩,⟨(R u65 Z1700 65),Z5074,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u110 Z2484 110),Z5676,(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨Z251,Z3489,Z6861,Z251⟩,⟨Z1158,Z4490,(R (R (R Z7767 u64 64) u94 94) u128 128),Z1158⟩,⟨(R u117 Z1914 117),(R Z5206 u62 62),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2693,(R Z5812 u62 62),Z2693,Z2693⟩⟩,⟨⟨(R Z514 u15 15),Z3696,Z7123,(R Z514 u15 15)⟩,⟨Z1310,(R Z4714 u62 62),Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R Z5338 u62 62),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,Z6078,Z2806,Z2806⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z3863,Z7439,(R u96 (R u78 Z796 78) 96)⟩,⟨Z1429,(R (R Z4975 u15 15) u79 79),Z1429,Z1429⟩,⟨Z2276,Z5476,Z2276,Z2276⟩,⟨Z2946,Z6370,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3319,Z6702,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1030 53),Z4282,(R Z7647 u94 94),(R u53 Z1030 53)⟩,⟨(R Z1763 u106 106),Z5107,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5698,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3547,(R Z6936 u94 94),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1203 u32 32),(R Z4544 u103 103),(R (R Z7807 u64 64) u128 128),(R Z1203 u32 32)⟩,⟨(R u110 Z1959 110),Z5249,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2715,Z5836,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z555 4),Z3733,(R (R Z7171 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R Z1340 u94 94),(R (R Z4917 u15 15) u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R u42 Z2162 42) u46 46),Z5383,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u117 Z2847 117),Z6146,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z864,(R (R Z4056 u15 15) u79 79),(R (R Z7478 u64 64) u128 128),Z864⟩,⟨Z1471,(R (R (R Z5005 u15 15) u79 79) u103 103),Z1471,Z1471⟩,⟨(R u110 Z2322 110),Z5502,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R u57 Z3002 57),Z6440,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3375,(R (R Z6778 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1082,Z4336,(R (R Z7687 u64 64) u128 128),Z1082⟩,⟨Z1818,(R Z5147 u103 103),Z1818,Z1818⟩,⟨Z2613,(R Z5728 u103 103),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z367 68),Z3591,(R (R Z7008 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u96 Z1226 96),Z4638,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1998,Z5288,Z1998,Z1998⟩,⟨(R u117 Z2737 117),(R Z5862 u62 62),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3778,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u68 Z592 68)⟩,⟨Z1373,(R (R Z4937 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2216,Z5404,Z2216,Z2216⟩,⟨(R Z2906 u128 128),Z6226,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z908,(R (R Z4094 u15 15) u79 79),Z7517,Z908⟩,⟨Z1564,(R (R Z5032 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2401,(R (R Z5540 u62 62) u103 103),Z2401,Z2401⟩,⟨(R u121 Z3040 121),Z6498,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3101 u128 128),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u65 Z22 65)⟩,⟨Z964,Z4158,(R (R Z7566 u64 64) u128 128),Z964⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5053 u15 15) u79 79),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2452 u79 79) u103 103),Z5576,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩⟩,⟨⟨(R u65 Z207 65),Z3441,Z6831,(R u65 Z207 65)⟩,⟨(R Z1127 u94 94),Z4400,(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z1127 u94 94)⟩,⟨(R u68 Z1864 68),Z5186,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2669,Z5792,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z428 65),Z3672,Z7087,(R u65 Z428 65)⟩,⟨Z1282,Z4683,Z1282,Z1282⟩,⟨(R Z2078 u103 103),Z5322,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2760 53),Z6018,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3833,(R (R Z7396 u64 64) u128 128),(R u78 Z689 78)⟩,⟨Z1410,(R (R Z4961 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2242,Z5448,Z2242,Z2242⟩,⟨(R u121 Z2934 121),Z6326,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3233 u64 64),(R (R Z6649 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4240,(R (R Z7617 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z1718,Z5085,Z1718,Z1718⟩,⟨(R u110 Z2491 110),Z5681,(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨Z264,Z3501,(R (R Z6882 u64 64) u128 128),Z264⟩,⟨Z1163,Z4502,(R (R Z7781 u64 64) u128 128),Z1163⟩,⟨Z1928,(R Z5211 u103 103),Z1928,Z1928⟩,⟨Z2698,Z5818,Z2698,Z2698⟩⟩,⟨⟨Z523,Z3712,(R Z7131 u94 94),Z523⟩,⟨Z1316,Z4726,Z1316,Z1316⟩,⟨(R Z2131 u106 106),Z5356,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2810 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z3880,(R Z7445 u94 94),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1433 96),(R (R (R Z4991 u15 15) u79 79) u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2289 u106 106),Z5482,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z6390,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3331,(R (R Z6712 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u53 Z1043 53),Z4291,(R (R Z7659 u64 64) u128 128),(R u53 Z1043 53)⟩,⟨Z1787,Z5114,Z1787,Z1787⟩,⟨Z2582,Z5702,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z339 4),Z3566,(R (R Z6945 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1211,(R Z4552 u103 103),(R (R Z7822 u64 64) u128 128),Z1211⟩,⟨(R u110 Z1965 110),Z5253,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2721 53),(R Z5841 u62 62),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3739,Z7197,(R u4 Z563 4)⟩,⟨Z1347,(R (R Z4921 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2195,Z5390,Z2195,Z2195⟩,⟨(R Z2880 u64 64),Z6162,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z885,(R (R Z4064 u15 15) u79 79),Z7495,Z885⟩,⟨Z1485,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1485,Z1485⟩,⟨Z2347,(R Z5508 u62 62),Z2347,Z2347⟩,⟨(R u57 Z3012 57),Z6450,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3382,Z6787,(R u68 Z166 68)⟩,⟨Z1090,Z4343,(R Z7692 u94 94),Z1090⟩,⟨(R u4 Z1828 4),Z5165,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,(R Z5732 u103 103),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z377 68),Z3596,(R (R Z7030 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),Z4650,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,Z5292,Z2033,Z2033⟩,⟨(R u117 Z2741 117),(R Z5869 u62 62),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z619,Z3786,Z7273,Z619⟩,⟨Z1381,(R (R Z4943 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2221,Z5408,Z2221,Z2221⟩,⟨(R Z2910 u128 128),Z6242,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z915,(R (R Z4104 u15 15) u79 79),(R Z7523 u94 94),Z915⟩,⟨(R u96 Z1580 96),(R (R Z5036 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2406,Z5556,Z2406,Z2406⟩,⟨Z3061,Z6514,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3105,(R (R Z6598 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z970,Z4178,Z7582,Z970⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5058,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2461,(R Z5586 u62 62),Z2461,Z2461⟩⟩,⟨⟨(R u65 Z214 65),Z3469,(R Z6840 u94 94),(R u65 Z214 65)⟩,⟨Z1135,(R Z4414 u62 62),(R (R (R Z7747 u64 64) u94 94) u128 128),Z1135⟩,⟨(R u53 Z1879 53),Z5191,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2678,Z5798,Z2678,Z2678⟩⟩,⟨⟨Z440,Z3682,Z7093,Z440⟩,⟨Z1293,(R Z4688 u62 62),Z1293,Z1293⟩,⟨Z2082,Z5328,Z2082,Z2082⟩,⟨(R u117 Z2782 117),Z6030,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z3840,Z7417,(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1420 u32 32),(R (R Z4965 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2248,(R Z5452 u62 62),Z2248,Z2248⟩,⟨(R u121 Z2938 121),Z6342,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3256,Z6662,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4246 u62 62),(R (R Z7626 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨Z1735,Z5090,Z1735,Z1735⟩,⟨(R Z2505 u128 128),Z5688,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z281,Z3530,Z6904,Z281⟩,⟨Z1176,Z4510,Z7789,Z1176⟩,⟨(R Z1945 u46 46),Z5219,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2703,Z5823,Z2703,Z2703⟩⟩,⟨⟨(R Z541 u79 79),Z3719,Z7142,(R Z541 u79 79)⟩,⟨Z1329,(R (R Z4904 u15 15) u79 79),Z1329,Z1329⟩,⟨(R u42 Z2151 42),(R Z5361 u62 62),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u53 Z2820 53),Z6110,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z814 1),Z3884,(R (R Z7460 u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1447,(R (R Z4996 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2293,Z5488,Z2293,Z2293⟩,⟨(R u121 Z2974 121),Z6402,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3351,(R (R Z6730 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),Z4302,Z7667,(R u117 Z1059 117)⟩,⟨Z1793,Z5134,Z1793,Z1793⟩,⟨Z2602,(R Z5707 u62 62),Z2602,Z2602⟩⟩,⟨⟨(R u4 Z346 4),Z3574,Z6976,(R u4 Z346 4)⟩,⟨(R u96 Z1216 96),Z4608,(R (R Z7836 u64 64) u128 128),(R u96 Z1216 96)⟩,⟨(R u110 Z1970 110),(R Z5261 u103 103),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u53 Z2726 53),Z5846,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3758,Z7221,(R u68 Z577 68)⟩,⟨Z1358,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1358,Z1358⟩,⟨Z2204,(R Z5395 u62 62),Z2204,Z2204⟩,⟨(R Z2885 u64 64),Z6178,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z890,(R (R Z4074 u15 15) u79 79),Z7507,Z890⟩,⟨(R Z1497 u94 94),(R (R Z5022 u15 15) u79 79),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u110 Z2382 110),Z5529,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u121 Z3026 121),Z6474,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3390,Z6801,(R u68 Z170 68)⟩,⟨Z1096,Z4352,(R (R Z7711 u64 64) u128 128),Z1096⟩,⟨(R u4 Z1836 4),Z5171,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2648,(R Z5740 u103 103),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z389 1),Z3620,Z7042,(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z4659,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,Z5300,Z2044,Z2044⟩,⟨(R u117 Z2745 117),Z5962,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3795,(R (R Z7286 u64 64) u128 128),(R u78 Z632 78)⟩,⟨Z1388,(R (R Z4947 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2225,(R Z5413 u62 62),Z2225,Z2225⟩,⟨(R u57 Z2917 57),Z6274,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z932,(R (R Z4112 u15 15) u79 79),(R Z7529 u94 94),Z932⟩,⟨(R u96 Z1586 96),(R (R (R Z5040 u15 15) u62 62) u79 79),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2413,Z5562,Z2413,Z2413⟩,⟨(R Z3075 u64 64),(R (R Z6530 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39503 ok39503)
