import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s23441 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 124807724097604) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945487) (lf 846777889176649784) (lf 122609573945487) (lf 122609573945487)) (lf 15906676941)) (node (node (lf 3288473613) (lf 136351656640566) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 1022407285701640218) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9076798002144061472918) (lf 7986798647)) (node (node (lf 10268893333) (lf 102266124582956) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 1022439173552586808) (lf 1548349) (lf 1548349)) (lf 69825364451415) (lf 211114555015264)) (node (node (lf 99517413499043) (lf 138550948364346) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 8117414150532183326740) (lf 5436416071) (lf 5436416071)) (lf 107598678076773038304280644) (lf 3424567))) (node (node (node (lf 1253521) (lf 3441021) (lf 1253521) (lf 1253521)) (node (lf 34637904994319) (lf 1022438071088152588) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573265) (lf 8191345275000580702288) (lf 123709085573265) (lf 123709085573265)) (lf 17114718383)) (node (node (lf 1204243) (lf 125358016593996) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 124805307678752) (lf 31339772698647) (lf 31339772698647)) (lf 1117015867454570696) (lf 8120901689)) (node (node (lf 12550627475) (lf 139649654702126) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705583) (lf 1022435875822960708) (lf 69823216705583) (lf 69823216705583)) (lf 14967070927) (lf 3244301)) (node (node (lf 127005338427555) (lf 8412679181188222074958) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 936831191234363414) (lf 15638012101) (lf 15638012101)) (lf 66527500755045) (lf 3359043))) (node (node (node (lf 11476787339) (lf 123156845821996) (lf 11476787339) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 1022439170734014478) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14698569923) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 1753174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 1022435873675477028) (lf 66524279136309) (lf 66524279136309)) (lf 122610245066907) (lf 1040507)) (node (node (lf 87971266216078) (lf 9372062981116543303732) (lf 87971266216078) (lf 87971266216078)) (node (lf 14161584323) (lf 1044959922616074328) (lf 14161584323) (lf 14161584323)) (lf 53332555800609) (lf 3293463)) (node (node (lf 3825606697) (lf 8412724221582542372950) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 6936723459416915230756) (lf 14698504387) (lf 14698504387)) (lf 1117020816129196200) (lf 3408215))) (node (node (node (lf 1216014781417381898) (lf 119858847760436) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 12148170915) (lf 1044959918052671508) (lf 12148170915) (lf 12148170915)) (lf 47834326425623) (lf 958517)) (node (node (lf 12282159251) (lf 136354743648356) (lf 12282159251) (lf 12282159251)) (node (lf 16711622809) (lf 1022418282294476848) (lf 16711622809) (lf 16711622809)) (lf 139103322218715) (lf 2089087)) (node (node (lf 1843361) (lf 123157516910646) (lf 1843361) (lf 1843361)) (node (lf 56629748359235) (lf 8117504218126684389388) (lf 56629748359235) (lf 56629748359235)) (lf 123709890896033) (lf 3227943)) (node (node (lf 3959808043) (lf 125359358771296) (lf 3959808043) (lf 3959808043)) (node (lf 8117504253868195217548) (lf 6936768496512700645414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056431) (lf 3391845)))) (node (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 130304007577765) (lf 1022401787203895308) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781587041621250719886) (lf 8191327247407931654200) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 15906480301)) (node (node (lf 5436219409) (lf 113262180548666) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 1022424877887946778) (lf 103916265447573) (lf 103916265447573)) (lf 8120901719) (lf 16712130775)) (node (node (lf 10805780629) (lf 123156845821996) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 1022431477239513148) (lf 68723570810925) (lf 68723570810925)) (lf 123710025195735) (lf 3326211)) (node (node (lf 125906229502117) (lf 8265123241897275113548) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 6125039690877872898070) (lf 5973286981) (lf 5973286981)) (lf 9003074085041039229092) (lf 3227961))) (node (node (node (lf 1646745) (lf 3408255) (lf 1646745) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 1022399588314824718) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 8265082710607389065360) (lf 974947)) (node (node (lf 5570207763) (lf 138552156323916) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730988573316399126) (lf 1022435873407041568) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 9150593986187843141784) (lf 136905775456441)) (node (node (lf 14698373275) (lf 102266661453876) (lf 14698373275) (lf 14698373275)) (node (lf 12685090977) (lf 1022431477910601798) (lf 12685090977) (lf 12685090977)) (lf 17114587343) (lf 3211535)) (node (node (lf 1035923583082487970) (lf 8265123242996786741326) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1663051) (lf 747685503234785312) (lf 1663051) (lf 1663051)) (lf 108807751456828358694338600) (lf 3293511))) (node (node (node (lf 1155085) (lf 139649520484396) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 1022407285298987028) (lf 11879702701) (lf 11879702701)) (lf 6241804309) (lf 1859795)) (node (node (lf 10201768082) (lf 123159932829786) (lf 10201768082) (lf 10201768082)) (node (lf 11511308765289750265880) (lf 1044959919126413348) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 9224362949183415074970) (lf 2089211)) (node (node (lf 122056529330318) (lf 112162400469046) (lf 122056529330318) (lf 122056529330318)) (node (lf 5167947843) (lf 6051171644292049518604) (lf 5167947843) (lf 5167947843)) (lf 6510288977) (lf 3277083)) (node (node (lf 11879653543) (lf 9150611998930776129622) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 828752495550857252) (lf 44535388872717) (lf 44535388872717)) (lf 893003) (lf 3277145))) (node (node (node (lf 13892722831) (lf 1474612) (lf 13892722831) (lf 13892722831)) (node (lf 12282388627) (lf 1022408384944848918) (lf 12282388627) (lf 12282388627)) (lf 103367511432038389123694614) (lf 16980549861)) (node (node (lf 963870386017198226) (lf 138553901154406) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 94905178124558541550665770) (lf 1022431476434206768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 138553499295962) (lf 8523604031)) (node (node (lf 11476967587) (lf 126456051843126) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504451858498) (lf 6936768483318561112078) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1013431976446263456) (lf 3440943)) (node (node (lf 12550791339) (lf 138553498501216) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 8117396146029278461990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1859755) (lf 3408231)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 1022413881831981068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 7969930291925018607676) (lf 1712209) (lf 1712209)) (lf 7449927727)) (node (node (lf 14026940559) (lf 125356808634426) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 1022439171539320858) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 103972048137830297584074776) (lf 17114783927)) (node (node (lf 14563942553) (lf 8264961095818015064110) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021037) (lf 124807723647038) (lf 139100906021037) (lf 139100906021037)) (lf 123710025162959) (lf 3383707)) (node (node (lf 1026919682631049378) (lf 123158993305676) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047159881) (lf 6936723451720333836310) (lf 7047159881) (lf 7047159881)) (lf 108203214782563847118798886) (lf 3391803))) (node (node (node (lf 1006739467) (lf 95669054717996) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 1022413881966198798) (lf 96218744414351) (lf 96218744414351)) (lf 1008921229187940496) (lf 111830139851395718072385586)) (node (node (lf 10403094675) (lf 125358150811726) (lf 10403094675) (lf 10403094675)) (node (lf 828762948696850582) (lf 1022408385884373028) (lf 828762948696850582) (lf 828762948696850582)) (lf 51133398278171) (lf 136904835801273)) (node (node (lf 14966595739) (lf 117659824472116) (lf 14966595739) (lf 14966595739)) (node (lf 12617973920) (lf 1044959921408114758) (lf 12617973920) (lf 12617973920)) (lf 53332690051105) (lf 3195157)) (node (node (lf 1384489) (lf 9371954909019137376334) (lf 1384489) (lf 1384489)) (node (lf 6107521091) (lf 8117414157129253093408) (lf 6107521091) (lf 6107521091)) (lf 136904835915977) (lf 3490125))) (node (node (node (lf 112711552835723) (lf 1425454) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686289) (lf 1022420479438716948) (lf 11879686289) (lf 11879686289)) (lf 6241689621) (lf 2007157)) (node (node (lf 1237015) (lf 136354072559706) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 124805710331942) (lf 12416639145) (lf 12416639145)) (lf 68725987057755) (lf 8389369917)) (node (node (lf 1297089471455625232) (lf 8265105215404137693238) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 112713432342723) (lf 6936651388628737638412) (lf 112713432342723) (lf 112713432342723)) (lf 123710025212121) (lf 3277089)) (node (node (lf 12416524453) (lf 136353804124246) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 7305757420083579682852) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 811051) (lf 3440987))) (node (node (node (lf 13892968591) (lf 102266795671606) (lf 13892968591) (lf 13892968591)) (node (lf 1482805) (lf 1022424877619511318) (lf 1482805) (lf 1482805)) (lf 122610110881943) (lf 8523817079)) (node (node (lf 3825410071) (lf 2080894) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 1044959919931719728) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1826911) (lf 140204511772910)) (node (node (lf 8338730055520019054755) (lf 9298276005921082507318) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 738671706910261268) (lf 127008023109831) (lf 127008023109831)) (lf 843875) (lf 3244337)) (node (node (lf 1417261) (lf 9298194966416557129828) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 990883183661137958) (lf 52232104501263) (lf 52232104501263)) (lf 1941613) (lf 3539303)))) (node (node (node (node (lf 335889) (lf 3219847) (lf 335889) (lf 335889)) (node (lf 8707709976289488437388) (lf 1022424876948422668) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858317001) (lf 990906273405468734) (lf 114912858317001) (lf 114912858317001)) (lf 17114718439)) (node (node (lf 11879587985) (lf 139650460008506) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 1022413883174158368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 136903762043081) (lf 2039929)) (node (node (lf 50031738707979) (lf 102266258800686) (lf 50031738707979) (lf 50031738707979)) (node (lf 139100905971885) (lf 124809334456382) (lf 139100905971885) (lf 139100905971885)) (lf 17114603743) (lf 3260681)) (node (node (lf 10846928735012546469922) (lf 138552156323916) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14564270279) (lf 6936804516513626652694) (lf 14564270279) (lf 14564270279)) (lf 9076870068535266394278) (lf 3522875))) (node (node (node (lf 10403029131) (lf 112161729380396) (lf 10403029131) (lf 10403029131)) (node (lf 1071953480082866318) (lf 1022425976594284558) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 6107619411) (lf 2007251)) (node (node (lf 12013723795) (lf 139651802185806) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685179542) (lf 124805576114212) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 104576584825608357357895706) (lf 9187586568371679461560)) (node (node (lf 10403111055) (lf 126455917625396) (lf 10403111055) (lf 10403111055)) (node (lf 4765294659) (lf 1022439175163199568) (lf 4765294659) (lf 4765294659)) (lf 6510338129) (lf 3162391)) (node (node (lf 7046766631) (lf 8265123247394833252438) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 8117504229121800667168) (lf 13758980235) (lf 13758980235)) (lf 1117020816129425608) (lf 3375445))) (node (node (node (lf 112161729912970) (lf 100067638165556) (lf 112161729912970) (lf 112161729912970)) (node (lf 3959857203) (lf 1022431474555158548) (lf 3959857203) (lf 3959857203)) (lf 1761367) (lf 1024117)) (node (node (lf 118207768879251) (lf 1835104) (lf 118207768879251) (lf 118207768879251)) (node (lf 136901614297241) (lf 1022435873809694758) (lf 136901614297241) (lf 136901614297241)) (lf 6510321741) (lf 1139548161054703804)) (node (node (lf 1319065) (lf 9298122883533751631926) (lf 1319065) (lf 1319065)) (node (lf 125357748953282) (lf 7674692288364302270476) (lf 125357748953282) (lf 125357748953282)) (lf 123710025179297) (lf 3260709)) (node (node (lf 15637881001) (lf 126458467762266) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301325) (lf 999889283538468900) (lf 121510062301325) (lf 121510062301325)) (lf 1941731) (lf 3318163))) (node (node (node (lf 2214731791) (lf 119858981978166) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 1022438071759241238) (lf 33538930286629) (lf 33538930286629)) (lf 9076798002144061571270) (lf 8523800679)) (node (node (lf 5972893717) (lf 6715398563727063498796) (lf 5972893717) (lf 5972893717)) (node (lf 1126003273486450842) (lf 1022425979412856888) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 53332690001999) (lf 8523849849)) (node (node (lf 10773132750418941878306) (lf 123157785346106) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1035945575865450695) (lf 6936768486617095995412) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1892579) (lf 3424565)) (node (node (lf 33538124849165) (lf 9298276032309361573990) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609573945547) (lf 7969840213335401267248) (lf 122609573945547) (lf 122609573945547)) (lf 8389501005) (lf 3441003))))) (node (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 103915460059277) (lf 1022395190134030348) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439662223) (lf 8117414170323392626744) (lf 122609439662223) (lf 122609439662223)) (lf 15906676909)) (node (node (lf 5435957261) (lf 138550679928886) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 1022408385213284378) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9076798001593970114710) (lf 7986667575)) (node (node (lf 10805780631) (lf 112161729380396) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 1044959920468590648) (lf 33539064504365) (lf 33539064504365)) (lf 69825364451407) (lf 3162371)) (node (node (lf 125906229436579) (lf 139650460008506) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286983) (lf 8191201126827155750932) (lf 5973286983) (lf 5973286983)) (lf 107598678076773038304280612) (lf 3473719))) (node (node (node (lf 1384593) (lf 3506557) (lf 1384593) (lf 1384593)) (node (lf 34637770743823) (lf 1022439170599796748) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085556937) (lf 8191345279398627213400) (lf 123709085556937) (lf 123709085556937)) (lf 16040714415)) (node (node (lf 1543675923) (lf 126457528238156) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 1022424878290599968) (lf 34638307581975) (lf 34638307581975)) (lf 1008925627905540248) (lf 66527500640313)) (node (node (lf 14698111123) (lf 8486322028001467220020) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672815) (lf 1022438074846249028) (lf 69823216672815) (lf 69823216672815)) (lf 17114587355) (lf 3260685)) (node (node (lf 127005875298467) (lf 117661569302606) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564335817) (lf 990874387568115734) (lf 14564335817) (lf 14564335817)) (lf 57731273498697) (lf 3293509))) (node (node (node (lf 11476885643) (lf 1409068) (lf 11476885643) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 1044959917650018318) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14698569875) (lf 2056419)) (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 990882084619517988) (lf 66524279119897) (lf 66524279119897)) (lf 9224371956933029675210) (lf 1007707)) (node (node (lf 999887088542466190) (lf 9372080995515052818484) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14161600707) (lf 1022439175968505948) (lf 14161600707) (lf 14161600707)) (lf 6510321745) (lf 3326231)) (node (node (lf 7046832169) (lf 9371954913417183887446) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 6789194542823244169252) (lf 14698504331) (lf 14698504331)) (lf 1117020815994978472) (lf 3424599))) (node (node (node (lf 1216014783430656015) (lf 123157382692916) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12148170899) (lf 1022401787874983958) (lf 12148170899) (lf 12148170899)) (lf 52232641372183) (lf 16980582645)) (node (node (lf 14429642899) (lf 138553766936676) (lf 14429642899) (lf 14429642899)) (node (lf 9150418326558640242840) (lf 1022420481317765168) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 139103053766861) (lf 8523800639)) (node (node (lf 1335331) (lf 9371954895824997842998) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 6493974567954688507918) (lf 56630687948871) (lf 56630687948871)) (lf 123709622460577) (lf 3260711)) (node (node (lf 11745468587) (lf 126458870415456) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 8560081975002093977638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1958091) (lf 3424613)))) (node (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 1022405085738827788) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125297806) (lf 8560289150480558047288) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1957999)) (node (node (lf 9731956877) (lf 117660227125306) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 1022425977399590938) (lf 101716973625493) (lf 101716973625493)) (lf 8120967257) (lf 16712130743)) (node (node (lf 12416393365) (lf 125355869110316) (lf 12416393365) (lf 12416393365)) (node (lf 12685107381) (lf 1022435875286089788) (lf 12685107381) (lf 12685107381)) (lf 123710025195727) (lf 3416479)) (node (node (lf 810742502202319010) (lf 8412697194487219961932) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7047028805) (lf 6789122477532624715798) (lf 7047028805) (lf 7047028805)) (lf 9003056068993060733092) (lf 3277113))) (node (node (node (lf 1646761) (lf 3441023) (lf 1646761) (lf 1646761)) (node (lf 97318524510375) (lf 1022405085873045518) (lf 97318524510375) (lf 97318524510375)) (lf 941365585509941392) (lf 974931)) (node (node (lf 1812127763) (lf 139651667968076) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 1022438072430329888) (lf 101717107957911) (lf 101717107957911)) (lf 1117015867454455960) (lf 136905775325369)) (node (node (lf 981886983751221386) (lf 9371783757939645825076) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685025441) (lf 1022435875957178438) (lf 12685025441) (lf 12685025441)) (lf 9371954918371161194702) (lf 3244303)) (node (node (lf 1035927981128999074) (lf 119860592590926) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302231115) (lf 7674638256163890004000) (lf 5302231115) (lf 5302231115)) (lf 13282196222757367775272) (lf 3342663))) (node (node (node (lf 1206988890464952330) (lf 98967723868206) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 11879702697) (lf 1022408384810631188) (lf 11879702697) (lf 11879702697)) (lf 6241853509) (lf 1859763)) (node (node (lf 98966248267922) (lf 125358956118106) (lf 98966248267922) (lf 98966248267922)) (node (lf 11511308765289616048152) (lf 1022413883576811558) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 9224371956382669815962) (lf 2056411)) (node (node (lf 122056126677134) (lf 9371864823832450269238) (lf 122056126677134) (lf 122056126677134)) (node (lf 6778593349) (lf 6936615359831718608908) (lf 6778593349) (lf 6778593349)) (lf 53332287299617) (lf 3178785)) (node (node (lf 12416524455) (lf 9371972927815693402198) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140365) (lf 8117396144929766834212) (lf 51132727140365) (lf 51132727140365)) (lf 892971) (lf 3342681))) (node (node (node (lf 113811198713999) (lf 136351522422836) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550824099) (lf 1022413882503069718) (lf 12550824099) (lf 12550824099)) (lf 119311441748167) (lf 16980549813)) (node (node (lf 1253401) (lf 139653412798566) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 1022435874480783408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1135030266232520908) (lf 69826975227999)) (node (node (lf 12013838499) (lf 9150620988537844842550) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 7674638246268285353998) (lf 118211393151171) (lf 118211393151171)) (lf 1013430876934635680) (lf 3457327)) (node (node (lf 11745452171) (lf 139653010145376) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 8560118003799113007142) (lf 1695823) (lf 1695823)) (lf 2056395) (lf 3424615)))) (node (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 1022418279878557708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 8117504244514963456060) (lf 53331750412365) (lf 53331750412365)) (lf 8523735119)) (node (node (lf 10805715085) (lf 1523770) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 1044959918455324698) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123709622509769) (lf 16577781975)) (node (node (lf 14564139161) (lf 8486322024702932336686) (lf 14564139161) (lf 14564139161)) (node (lf 12685058221) (lf 124807857881150) (lf 12685058221) (lf 12685058221)) (lf 140202833862871) (lf 3178761)) (node (node (lf 1026919682631073957) (lf 9298167931624653324364) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485877828) (lf 7674593214670058078230) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 108203214782563297027211302) (lf 3440955))) (node (node (node (lf 1812045835) (lf 98967589650476) (lf 1812045835) (lf 1812045835)) (node (lf 792729753094504590) (lf 1022418280012775438) (lf 792729753094504590) (lf 792729753094504590)) (lf 1728595) (lf 2023669)) (node (node (lf 12013707411) (lf 126457662455886) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685277862) (lf 1022413883442593828) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 51133398212635) (lf 1121531563521933528)) (node (node (lf 10805764239) (lf 119858847760436) (lf 10805764239) (lf 10805764239)) (node (lf 12617908384) (lf 1022435876628267088) (lf 12617908384) (lf 12617908384)) (lf 53332690018385) (lf 3227925)) (node (node (lf 2751782949) (lf 9150611994532729618510) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 882793492458749984) (lf 13893214411) (lf 13893214411)) (lf 136904835915945) (lf 3408207))) (node (node (node (lf 112711552868493) (lf 136351119769646) (lf 112711552868493) (lf 112711552868493)) (node (lf 797232803100295312) (lf 124804502372372) (lf 797232803100295312) (lf 797232803100295312)) (lf 12544308438262711205956) (lf 8121131109)) (node (node (lf 1252030384833749010) (lf 138553095848026) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12416639129) (lf 1022424878693253158) (lf 12416639129) (lf 12416639129)) (lf 6241869901) (lf 114852565098911132447113276)) (node (node (lf 158336117121048) (lf 8486466144289054965814) (lf 158336117121048) (lf 158336117121048)) (node (lf 125907840311491) (lf 7674584201973245181964) (lf 125907840311491) (lf 125907840311491)) (lf 123710025212113) (lf 3293473)) (node (node (lf 15637749925) (lf 138552827412566) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301381) (lf 7674692301558441803812) (lf 121510062301381) (lf 121510062301381)) (lf 614443) (lf 3473755))) (node (node (node (lf 927837190414786698) (lf 112162400469046) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 33538661834789) (lf 1022425977131155478) (lf 33538661834789) (lf 33538661834789)) (lf 119311441649815) (lf 8121147495)) (node (node (lf 5972893719) (lf 138555109113976) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648923) (lf 1022420481854636088) (lf 103916399648923) (lf 103916399648923)) (lf 53332690034775) (lf 140204511772894)) (node (node (lf 1351717) (lf 112162668904506) (lf 1351717) (lf 1351717)) (node (lf 963883583378350274) (lf 7231862348601457147924) (lf 963883583378350274) (lf 963883583378350274)) (lf 811075) (lf 3260721)) (node (node (lf 33538393350181) (lf 138553766936676) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 8560118009296671146032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389501029) (lf 3309929)))) (node (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 1022425976460066828) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 990910671452045374) (lf 123709085573325) (lf 123709085573325)) (lf 16040911055)) (node (node (lf 14027071633) (lf 117661435084876) (lf 14027071633) (lf 14027071633)) (node (lf 1499191) (lf 1022418281220735008) (lf 1499191) (lf 1499191)) (lf 136903762043033) (lf 8121147497)) (node (node (lf 1270064574753816586) (lf 9371954891426951331886) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1135011022429913260) (lf 127558583386174) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 122610245099727) (lf 3293449)) (node (node (lf 10847144907794660253730) (lf 139651667968076) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15638012103) (lf 7674674279463350894614) (lf 15638012103) (lf 15638012103)) (lf 9076843046387410583718) (lf 3309887))) (node (node (node (lf 11476770955) (lf 113261241024556) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082833550) (lf 1022431474152505358) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14698602707) (lf 2007219)) (node (node (lf 14161207443) (lf 119861129461846) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 1022424878559035428) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 104576584816600607743361050) (lf 1121531562716496056)) (node (node (lf 14966546583) (lf 138550545711156) (lf 14966546583) (lf 14966546583)) (node (lf 97322144410151951708749891) (lf 1044959922079203408) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 53332689952801) (lf 3211543)) (node (node (lf 3288670245) (lf 8412697199984778100822) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 8117540257918819696672) (lf 13893198019) (lf 13893198019)) (lf 1117020816129425576) (lf 3424597))) (node (node (node (lf 112161729937549) (lf 102266661453876) (lf 112161729937549) (lf 112161729937549)) (node (lf 3959873587) (lf 1022435872601735188) (lf 3959873587) (lf 3959873587)) (lf 52232775721031) (lf 8389566517)) (node (node (lf 12282175639) (lf 138553498501216) (lf 12282175639) (lf 12282175639)) (node (lf 12416622761) (lf 1022438072832983078) (lf 12416622761) (lf 12416622761)) (lf 8389402717) (lf 1139548161054572732)) (node (node (lf 15100813465) (lf 119858981978166) (lf 15100813465) (lf 15100813465)) (node (lf 125358017388738) (lf 8191201122429109239820) (lf 125358017388738) (lf 125358017388738)) (lf 123710025113761) (lf 3309861)) (node (node (lf 1400875) (lf 138553095848026) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 7969876235535350530084) (lf 130306155323533) (lf 130306155323533)) (lf 1941707) (lf 3342687))) (node (node (node (lf 3288473615) (lf 125356540198966) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 1022439171270885398) (lf 33538930286613) (lf 33538930286613)) (lf 8191327264458147414166) (lf 8523800663)) (node (node (lf 3825475609) (lf 95669054717996) (lf 3825475609) (lf 3825475609)) (node (lf 1126003273486385306) (lf 1022431476971077688) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 69825498701911) (lf 8523849825)) (node (node (lf 10773348923201055662114) (lf 9371954898024021098554) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1035945575865442498) (lf 828743699457835028) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1859779) (lf 3473717)) (node (node (lf 90673421238059478307651620) (lf 138555109113976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609573945543) (lf 8191201142220318539824) (lf 122609573945543) (lf 122609573945543)) (lf 8389500973) (lf 3457387))))) (node (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 1022398488668962828) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297862) (lf 936849882932035640) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980484301)) (node (node (lf 3288604689) (lf 139650191573046) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 1022413882771505178) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1777753) (lf 17114800375)) (node (node (lf 12416393367) (lf 113261241024556) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 1022424880169648188) (lf 68723570860085) (lf 68723570860085)) (lf 69825364418639) (lf 3195139)) (node (node (lf 99517413531813) (lf 8486466156383682871372) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028807) (lf 882786895388983316) (lf 7047028807) (lf 7047028807)) (lf 107598678076771388835266596) (lf 3522871))) (node (node (node (lf 1646737) (lf 3359103) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 1044959917515800588) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556881) (lf 8560289168072744091736) (lf 123709085556881) (lf 123709085556881)) (lf 958563)) (node (node (lf 1812111379) (lf 1671244) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 1022425977802244128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1117015867454570648) (lf 113643491687329514818043960)) (node (node (lf 12550627467) (lf 100067638165556) (lf 12550627467) (lf 12550627467)) (node (lf 1432179320012849198) (lf 1022439174357893188) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 14967038159) (lf 3326221)) (node (node (lf 127005875364007) (lf 9298122896727891165262) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077641) (lf 6936768489915630878746) (lf 15638077641) (lf 15638077641)) (lf 66527500738633) (lf 3211591))) (node (node (node (lf 13624369291) (lf 136350985551916) (lf 13624369291) (lf 13624369291)) (node (lf 1369121227842846736) (lf 1022399588717477908) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 981902380672499858) (lf 2056403)) (node (node (lf 1243022086067363858) (lf 138552827412566) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 11511025036863824265240) (lf 1022438072698765348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 9224371956933029675162) (lf 1007675)) (node (node (lf 122056529363094) (lf 8264979114614571089974) (lf 122056529363094) (lf 122056529363094)) (node (lf 8338874188302428700867) (lf 1044959922884509788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 53332555735073) (lf 3162395)) (node (node (lf 7046897705) (lf 8486529212276024311894) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 6936768495413189017636) (lf 1679437) (lf 1679437)) (lf 893027) (lf 3490135))) (node (node (node (lf 96216999387275) (lf 125356405981236) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550856883) (lf 1022405086409916438) (lf 12550856883) (lf 12550856883)) (lf 103367511432038939215151174) (lf 16712114405)) (node (node (lf 118209782145171) (lf 139653278580836) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 1022424879364341808) (lf 1531963) (lf 1531963)) (lf 139103322218701) (lf 8523735135)) (node (node (lf 2617548835) (lf 8486529194683838267446) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512367419458) (lf 7674566188674247294990) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1013431976714764448) (lf 3309863)) (node (node (lf 12550774955) (lf 9371981940512506298464) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 6936804525309719674918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1958059) (lf 3457381)))) (node (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 1022407284762116108) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 999902477678002236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523735143)) (node (node (lf 10805715087) (lf 119859250413626) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 1022431474957811738) (lf 103915996881045) (lf 103915996881045)) (lf 8120901705) (lf 17114783975)) (node (node (lf 14563877013) (lf 6862999539014284247086) (lf 14563877013) (lf 14563877013)) (node (lf 12685107373) (lf 1022439173821022268) (lf 12685107373) (lf 12685107373)) (lf 140202833862875) (lf 3514795)) (node (node (lf 1026915284316102818) (lf 9150566957436944203852) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5973352521) (lf 720658407912374294) (lf 5973352521) (lf 5973352521)) (lf 9003074083391570215076) (lf 3309881))) (node (node (node (lf 109962438312080) (lf 3506559) (lf 109962438312080) (lf 109962438312080)) (node (lf 97318524510351) (lf 1022407284896333838) (lf 97318524510351) (lf 97318524510351)) (lf 1008921229322190992) (lf 811091)) (node (node (lf 5570224147) (lf 117661569302606) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 1022439171941974048) (lf 101717107859607) (lf 101717107859607)) (lf 1794139) (lf 136905641238745)) (node (node (lf 10805797015) (lf 112162266251316) (lf 10805797015) (lf 10805797015)) (node (lf 12416589985) (lf 1022438074980466758) (lf 12416589985) (lf 12416589985)) (lf 1843297) (lf 3260687)) (node (node (lf 1035927981531660455) (lf 9298140911126400680014) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 6107537483) (lf 828750296527601696) (lf 6107537483) (lf 6107537483)) (lf 13282196222757233557544) (lf 3375433))) (node (node (node (lf 1207006482650996746) (lf 112161863598126) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11879702673) (lf 1022413882368851988) (lf 11879702673) (lf 11879702673)) (lf 6241853461) (lf 1728691)) (node (node (lf 12080816274) (lf 126458467762266) (lf 12080816274) (lf 12080816274)) (node (lf 12416639157) (lf 1022418281623388198) (lf 12416639157) (lf 12416639157)) (lf 1810525) (lf 2056379)) (node (node (lf 1318945) (lf 8265069186607118663734) (lf 1318945) (lf 1318945)) (node (lf 6778626117) (lf 5903624713299868942348) (lf 6778626117) (lf 6778626117)) (lf 6510288929) (lf 3211553)) (node (node (lf 15637749927) (lf 126458199326806) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 8560118002699601379364) (lf 51132458639373) (lf 51132458639373)) (lf 909387) (lf 3359067))) (node (node (node (lf 11745222795) (lf 138550545711156) (lf 11745222795) (lf 11745222795)) (node (lf 12550824083) (lf 1022418280549646358) (lf 12550824083) (lf 12550824083)) (lf 119311441748119) (lf 16443547829)) (node (node (lf 1677910037) (lf 2031736) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 1022438073504071728) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 138553297944780) (lf 115457101795695841518534718)) (node (node (lf 11476983971) (lf 138550679928886) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 8117504219226196017166) (lf 127007486173379) (lf 127007486173379)) (lf 1859683) (lf 3522863)) (node (node (lf 12550758563) (lf 126459138850916) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 846767993571999782) (lf 52232238784583) (lf 52232238784583)) (lf 1663147) (lf 3457383)))) (node (node (node (node (lf 106663500726410) (lf 3449251) (lf 106663500726410) (lf 106663500726410)) (node (lf 8707709976289488486540) (lf 1022420478901846028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 8117540273311982485564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8523735087)) (node (node (lf 11879456909) (lf 136351925076026) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 1022407286104293408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 136904298930391) (lf 16577781943)) (node (node (lf 7969822190145161576596) (lf 100067235512366) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 124808529051710) (lf 16980091061) (lf 16980091061)) (lf 15101321431) (lf 3211529)) (node (node (lf 1368103) (lf 126457528238156) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 8117315072439892623382) (lf 13490512069) (lf 13490512069)) (lf 128108608413863) (lf 3473723))) (node (node (node (lf 1812062219) (lf 100067101294636) (lf 1812062219) (lf 1812062219)) (node (lf 1071953480082866342) (lf 1022420479036063758) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 712787) (lf 2056437)) (node (node (lf 14161191059) (lf 1687630) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277846) (lf 1022418281489170468) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 104576584825608357357961290) (lf 1121531563521933496)) (node (node (lf 14966595735) (lf 123157382692916) (lf 14966595735) (lf 14966595735)) (node (lf 12349472928) (lf 990906273875329104) (lf 12349472928) (lf 12349472928)) (lf 6510338137) (lf 3277077)) (node (node (lf 3288670247) (lf 126457662455886) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 990879885126254624) (lf 13758980291) (lf 13758980291)) (lf 136904835899593) (lf 3457359))) (node (node (node (lf 94567664820362) (lf 138550143057966) (lf 94567664820362) (lf 94567664820362)) (node (lf 1466419) (lf 1022424877485293588) (lf 1466419) (lf 1466419)) (lf 12544308438262711205908) (lf 991349)) (node (node (lf 1252047977019793426) (lf 139652607492186) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 16711622839) (lf 1022425978204897318) (lf 16711622839) (lf 16711622839)) (lf 8389369947) (lf 139104127525053)) (node (node (lf 158336117121040) (lf 117659958689846) (lf 158336117121040) (lf 158336117121040)) (node (lf 112163609419970) (lf 6936723446222775697420) (lf 112163609419970) (lf 112163609419970)) (lf 123710025212065) (lf 3178789)) (node (node (lf 12416589993) (lf 9298167939321234718810) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 8117414159328276348964) (lf 114912724033677) (lf 114912724033677)) (lf 109412288176133264657432618) (lf 3490139))) (node (node (node (lf 1187857) (lf 113261912113206) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 1022431474689376278) (lf 33538661834773) (lf 33538661834773)) (lf 135804250415255) (lf 8121147479)) (node (node (lf 2214797333) (lf 139654620758136) (lf 2214797333) (lf 2214797333)) (node (lf 103916399583387) (lf 124806918291512) (lf 103916399583387) (lf 103916399583387)) (lf 53332690034767) (lf 140204511707358)) (node (node (lf 55528357404707) (lf 113262180548666) (lf 55528357404707) (lf 55528357404707)) (node (lf 1035941177416278210) (lf 8117306064141126238228) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 811043) (lf 3309873)) (node (node (lf 26941055082509) (lf 139653278580836) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 7305757426680649449520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7315693645) (lf 3359083)))) (node (node (node (node (lf 335897) (lf 3391869) (lf 335897) (lf 335897)) (node (lf 34637904994343) (lf 1022431474018287628) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858316945) (lf 8560280149878373056580) (lf 114912858316945) (lf 114912858316945)) (lf 16040911023)) (node (node (lf 14027202705) (lf 119860458373196) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 846764697520144416) (lf 34638441930791) (lf 34638441930791)) (lf 136904298930377) (lf 8121032793)) (node (node (lf 1270064576834265106) (lf 8486529190285791756334) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638576148527) (lf 1022425980218163268) (lf 34638576148527) (lf 34638576148527)) (lf 140202699612375) (lf 3326217)) (node (node (lf 10847144912192706764834) (lf 8043744299713359953998) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14027399365) (lf 8117396137233185439766) (lf 14027399365) (lf 14027399365)) (lf 9076870067985174806694) (lf 3350935))) (node (node (node (lf 13624254603) (lf 117659287601196) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 1022435872199081998) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14430134467) (lf 2023651)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 1022425978070679588) (lf 1515577) (lf 1515577)) (lf 122610379350227) (lf 1121530463204868280)) (node (node (lf 14966546575) (lf 139650057355316) (lf 14966546575) (lf 14966546575)) (node (lf 13356277955) (lf 1022438076188426328) (lf 13356277955) (lf 13356277955)) (lf 6510338081) (lf 3227927)) (node (node (lf 3825541157) (lf 119861129461846) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 8191327234213792120864) (lf 14698537163) (lf 14698537163)) (lf 1049465172316979368) (lf 3473749))) (node (node (node (lf 1171471) (lf 112162266251316) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 1022438071625023508) (lf 12282405043) (lf 12282405043)) (lf 52232775720983) (lf 958565)) (node (node (lf 14429659287) (lf 126459138850916) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 1022439172344627238) (lf 16711622837) (lf 16711622837)) (lf 8389369933) (lf 1139548160517701820)) (node (node (lf 1319057) (lf 8412724203990356328502) (lf 1319057) (lf 1319057)) (node (lf 125358017413317) (lf 990868890009976844) (lf 125358017413317) (lf 125358017413317)) (lf 123709890961617) (lf 3162407)) (node (node (lf 3154485291) (lf 9372081016405773746266) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 8117450188125295378468) (lf 121509793800333) (lf 121509793800333)) (lf 1941675) (lf 3514795))) (node (node (node (lf 5435957263) (lf 126456051843126) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 1044959918186889238) (lf 31339638464533) (lf 31339638464533)) (lf 9076798002144061571222) (lf 8523800631)) (node (node (lf 5972959257) (lf 9371729710346070769708) (lf 5972959257) (lf 5972959257)) (node (lf 9224218816401005428890) (lf 1022435875017654328) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 69825498701903) (lf 8523817057)) (node (node (lf 10773348927599102173218) (lf 8486529196882861523002) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1646665) (lf 8117396136133673811988) (lf 1646665) (lf 1646665)) (lf 1859747) (lf 3522869)) (node (node (lf 90673421238057828838834188) (lf 139654620758136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858267791) (lf 882802288551772208) (lf 114912858267791) (lf 114912858267791)) (lf 7315497005) (lf 3506539))))) (node (node (node (node (node (lf 1161964990027153418) (lf 3424627) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 97318390243469) (lf 1022399588180606988) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 990893079265787960) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980484269)) (node (node (lf 5436088337) (lf 112162668904506) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 124804905025562) (lf 103916265447589) (lf 103916265447589)) (lf 6510288983) (lf 16712130791)) (node (node (lf 14563877015) (lf 119858310889516) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860077) (lf 1022425979681292348) (lf 68723570860077) (lf 68723570860077)) (lf 12913153249393756520526) (lf 3260675)) (node (node (lf 125906229469349) (lf 117661435084876) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416069) (lf 999880487445446676) (lf 5436416069) (lf 5436416069)) (lf 9003074085041039229124) (lf 3178809))) (node (node (node (lf 1384601) (lf 3383707) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 1022398488803180558) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1008921229322191048) (lf 958515)) (node (node (lf 3422724115) (lf 136353133035596) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 1022431475360464928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1117012018962432152) (lf 136905775456473)) (node (node (lf 14698111115) (lf 9297978767246163886132) (lf 14698111115) (lf 14698111115)) (node (lf 12685090993) (lf 1044959921273897028) (lf 12685090993) (lf 12685090993)) (lf 17114587351) (lf 3162383)) (node (node (lf 819750800968704162) (lf 9371909873022863589454) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 15638143177) (lf 6789149504627947126816) (lf 15638143177) (lf 15638143177)) (lf 66527500738601) (lf 3260743))) (node (node (node (lf 7453250302387237781643) (lf 138550008840236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369121227708629008) (lf 1022405086275698708) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 5973368853) (lf 2056371)) (node (node (lf 98966248267922) (lf 139652339056726) (lf 98966248267922) (lf 98966248267922)) (node (lf 94300641405253634983526424) (lf 1022439172210409508) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 9224371956933029609626) (lf 2072827)) (node (node (lf 122056529363086) (lf 102266795671606) (lf 122056529363086) (lf 122056529363086)) (node (lf 1613893) (lf 1044959923018727518) (lf 1613893) (lf 1613893)) (lf 6510321697) (lf 3195163)) (node (node (lf 11342766245) (lf 125358687682646) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 8560081973902582349860) (lf 51132727140421) (lf 51132727140421)) (lf 1007725) (lf 3178841))) (node (node (node (lf 11745239183) (lf 126455917625396) (lf 11745239183) (lf 11745239183)) (node (lf 12282388643) (lf 1022407285433204758) (lf 12282388643) (lf 12282388643)) (lf 103367511432038939215151126) (lf 16712114357)) (node (node (lf 14429905047) (lf 1884262) (lf 14429905047) (lf 14429905047)) (node (lf 34638710399003) (lf 1022425978875985968) (lf 34638710399003) (lf 34638710399003)) (lf 123160135155916) (lf 8523735103)) (node (node (lf 11208532131) (lf 9150611981338590085174) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347394) (lf 6936714440123032567822) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1013431976714698912) (lf 3457325)) (node (node (lf 11745452195) (lf 136354475212896) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 7674674288259443916838) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1859787) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 1022408384273760268) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 7674728343549600366652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7449927759)) (node (node (lf 11879456911) (lf 123157785346106) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 1022435873004388378) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8120901657) (lf 17114783959)) (node (node (lf 12416458905) (lf 9371756733043346669614) (lf 12416458905) (lf 12416458905)) (node (lf 16980091067) (lf 1044959920737026108) (lf 16980091067) (lf 16980091067)) (lf 15101321435) (lf 3547567)) (node (node (lf 1026919682362613922) (lf 9298140910026889052236) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7047094345) (lf 6936714444521079078934) (lf 7047094345) (lf 7047094345)) (lf 57731273252903) (lf 3359035))) (node (node (node (lf 1138699) (lf 3309953) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 1022408384407977998) (lf 97318524477583) (lf 97318524477583)) (lf 1008921229322158224) (lf 811059)) (node (node (lf 10134659219) (lf 119860592590926) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 1044959918857977888) (lf 135802102669463) (lf 135802102669463)) (lf 52233044189211) (lf 136905641107641)) (node (node (lf 10805797007) (lf 113261777895476) (lf 10805797007) (lf 10805797007)) (node (lf 12617973936) (lf 1022439174492110918) (lf 12617973936) (lf 12617973936)) (lf 6510338141) (lf 3178773)) (node (node (lf 1035927981531652258) (lf 8412724217184495861838) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6107553867) (lf 7969840204539308245024) (lf 6107553867) (lf 6107553867)) (lf 136904835916005) (lf 3457357))) (node (node (node (lf 1207006484530069517) (lf 119858445107246) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879686313) (lf 1022418280415428628) (lf 11879686313) (lf 11879686313)) (lf 5973254165) (lf 9224480056518695862450)) (node (node (lf 12080840853) (lf 1785946) (lf 12080840853) (lf 12080840853)) (node (lf 136901614297269) (lf 1022420480646676518) (lf 136901614297269) (lf 136901614297269)) (lf 6510321755) (lf 2072701)) (node (node (lf 158331889188880) (lf 113261912113206) (lf 158331889188880) (lf 158331889188880)) (node (lf 11953940561512800755778) (lf 7674512144379207122956) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 6510223393) (lf 3244321)) (node (node (lf 11879653541) (lf 9150621006130030886998) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 846766894060372004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 811083) (lf 3391835))) (node (node (node (lf 13892706443) (lf 139650057355316) (lf 13892706443) (lf 13892706443)) (node (lf 6863008549520194945170) (lf 124804636590102) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 122610110881991) (lf 2023543)) (node (node (lf 2214797335) (lf 2064508) (lf 2214797335) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 1022439173015715888) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 138553499295948) (lf 1148555360443678942)) (node (node (lf 12013854883) (lf 139650191573046) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 7674566191972782178324) (lf 127008023044291) (lf 127008023044291)) (lf 827491) (lf 3211569)) (node (node (lf 12550758539) (lf 9150621013826612281444) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 936839987327385638) (lf 44535523106831) (lf 44535523106831)) (lf 9224444023323630321834) (lf 3506535)))) (node (node (node (node (lf 204817) (lf 3187075) (lf 204817) (lf 204817)) (node (lf 8707709974640019669132) (lf 124803965501452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632368042000) (lf 990899676335603774) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7449731119)) (node (node (lf 14026940557) (lf 138550948364346) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1022408385615937568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709622509721) (lf 16577650871)) (node (node (lf 1269787) (lf 8264979110216524578862) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 124809065988158) (lf 16980091053) (lf 16980091053)) (lf 15101321423) (lf 3227913)) (node (node (lf 56628540203047) (lf 136353133035596) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 6936768487716607623190) (lf 14027399367) (lf 14027399367)) (lf 9076870068535266394310) (lf 3506491))) (node (node (node (lf 9597722763) (lf 102266124582956) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1022424877082640398) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 745555) (lf 2007267)) (node (node (lf 10403111059) (lf 138552290541646) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 1022420480512458788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 104576584825608357357961242) (lf 1121531563521802424)) (node (node (lf 14966595727) (lf 125356405981236) (lf 14966595727) (lf 14966595727)) (node (lf 103366442483872) (lf 1022438075651555408) (lf 103366442483872) (lf 103366442483872)) (lf 53332690018337) (lf 3293461)) (node (node (lf 3825541159) (lf 138552290541646) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 7969930276531855818784) (lf 14698520779) (lf 14698520779)) (lf 136904835899561) (lf 3342673))) (node (node (node (lf 112159850864778) (lf 139649654702126) (lf 112159850864778) (lf 112159850864778)) (node (lf 3691421747) (lf 1022425976996937748) (lf 3691421747) (lf 3691421747)) (lf 12544308438262308438036) (lf 8121131061)) (node (node (lf 10256777044238889312274) (lf 125359358771296) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 136901614297257) (lf 1022431475763118118) (lf 136901614297257) (lf 136901614297257)) (lf 68725718605901) (lf 1139548161054703836)) (node (node (lf 1297089471455625232) (lf 9150548930943806783542) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878649893058) (lf 6936768482219049484300) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 123710025179345) (lf 3195173)) (node (node (lf 15637815465) (lf 8486529214475047567450) (lf 15637815465) (lf 15637815465)) (node (lf 130306960662733) (lf 8191201135623248773156) (lf 130306960662733) (lf 130306960662733)) (lf 1958125) (lf 3539291))) (node (node (node (lf 1140973581) (lf 117659958689846) (lf 1140973581) (lf 1140973581)) (node (lf 29140480991253) (lf 1022435872735952918) (lf 29140480991253) (lf 29140480991253)) (lf 122609976533143) (lf 8121147447)) (node (node (lf 3825410069) (lf 139654889193596) (lf 3825410069) (lf 3825410069)) (node (lf 1126003273486450858) (lf 1022424879901212728) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 69825498701915) (lf 1148555360443678942)) (node (node (lf 55528894341157) (lf 9298122885732774887482) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575462789314) (lf 8191093040436098662420) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1876195) (lf 3375413)) (node (node (lf 33538393350157) (lf 138553901154406) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644899552838074382) (lf 7674692308155511570480) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7315693613) (lf 3391851)))) (node (node (node (node (lf 1188989886728962064) (lf 3416479) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 26941189316623) (lf 1022435872064864268) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573321) (lf 8117540284307098763344) (lf 123709085573321) (lf 123709085573321)) (lf 17114718415)) (node (node (lf 7674638256168252850316) (lf 123158993305676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 1022420480244023328) (lf 34638441930775) (lf 34638441930775)) (lf 136904298930329) (lf 8121032761)) (node (node (lf 1270064576834265098) (lf 138550143057966) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 69823216705591) (lf 1022431477776384068) (lf 69823216705591) (lf 69823216705591)) (lf 14967070935) (lf 3195149)) (node (node (lf 10847144912193109426215) (lf 8265105228598277226574) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14564270277) (lf 846759197478977558) (lf 14564270277) (lf 14564270277)) (lf 1908841) (lf 3547567))) (node (node (node (lf 10403045515) (lf 119858310889516) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 1022438071222370318) (lf 1450033) (lf 1450033)) (lf 14430134419) (lf 2023635)) (node (node (lf 14161240211) (lf 125358687682646) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 1022431475628900388) (lf 31339772813337) (lf 31339772813337)) (lf 122610379350171) (lf 1024123)) (node (node (lf 14966513807) (lf 9298276004821570879540) (lf 14966513807) (lf 14966513807)) (node (lf 13624713411) (lf 1022439175700070488) (lf 13624713411) (lf 13624713411)) (lf 6510321753) (lf 3277079)) (node (node (lf 7046766629) (lf 9298140915524447191126) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 8191345248612301635616) (lf 13893197963) (lf 13893197963)) (lf 9150634525732254580904) (lf 3490133))) (node (node (node (lf 1215997189231337482) (lf 113261777895476) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 12550840499) (lf 1022439171136667668) (lf 12550840499) (lf 12550840499)) (lf 48934106488855) (lf 7852564533)) (node (node (lf 118209782161559) (lf 1867876) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622825) (lf 1044959919260631078) (lf 16711622825) (lf 16711622825)) (lf 123709890977997) (lf 9335178535360133824700)) (node (node (lf 15100813457) (lf 8486511180285328752694) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 999876089398935564) (lf 1630279) (lf 1630279)) (lf 123709890961569) (lf 3211559)) (node (node (lf 3959791659) (lf 8486529217773582450784) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132676) (lf 6789194543922755797030) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1958115) (lf 3375461))) (node (node (node (lf 2214731789) (lf 1490998) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 1022405086678351898) (lf 33538661720085) (lf 33538661720085)) (lf 9076770979996205891734) (lf 7986798679)) (node (node (lf 5973155865) (lf 9371765739143089799212) (lf 5973155865) (lf 5973155865)) (node (lf 1126002723126591642) (lf 1022438074040942648) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 52232909938767) (lf 8389599329)) (node (node (lf 10773348927599370633253) (lf 126456320278586) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 4899528773) (lf 846758097967349780) (lf 4899528773) (lf 4899528773)) (lf 57731139018789) (lf 3408183)) (node (node (lf 97318390292645) (lf 139654889193596) (lf 97318390292645) (lf 97318390292645)) (node (lf 131406606508239) (lf 8191291214212866113584) (lf 131406606508239) (lf 131406606508239)) (lf 16980484325) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p23441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12d636184b4896f1b0c25b44bb8d8612ea2c1c56f0b0516162b785849a1b15ec68646ef8d921bba649c1c71925323e04a8c8e996315dc6584c418d8e3102653c6cb194d047e365811e990f1b346434c7d838e31f2637c03918dd1bce36486f28de31b2437846f78d921bda2ddc6c90b75131e36584c6898b1b2c26244cb8d96132a261c6cb0985132636584c88db71b1c36d41718afa05c21a2c57b068916762bc859c8b1315dc2c4458b8aee162a2cdc5790b3516662bc85988b2f15e42cb42f78d9a0bda17cc6cd05f10bee36682fa85fb1b3417e458d8aee163236fc6c70dbd1b7636386dc8db31b1c36c46d78d8e1b5a16cc6bf05b1333e3658cce8e071c0c0034d1586ee15ec1a1864e9a27193c06080469a2310f421f8014808f17a42f380471951277630685908d7b18dc31e86b283f717dc0bb81fa8903099424042d98d861b044ee42d785b20b5a2c3c665187a161a35dc6bb0c661af2687c9ad0ad534361cc839f068926b624e89ac9a133424454447b893611ea685c00f016e06a415d42d785ae00b2684c4d311a5341e34582d901b60ad2681c5710c221a046814d0582c20cd2681c1970b211dde2b787df0eee160c140859f057a1ad23bdc77b0ecf20043b34d01875e30ba67fc363165d30d60f08c3499fb10e428084b68f6b20043da4cfb8d8a078418e82e899f30a043f2c7e510021dea67bc76b0f29316662c8630935306cc56f42ff845a0bfa027c01f1352013a67ac2d5056533ce16a833499e31a2424a86b299df0b5434586b4991720043f24717901e1c5c00f49d58fc6205441049b9820a00b23e3c7c70e73205c39c49ad893e00b2402c81f100a18c239ec151135a1cf2398c8190e6126a66748714934f1d3c0ab498989ba26224cfc0a301a926764ce84f309ea13dc4d3499d933a26c427f89c2933b1404281899e932726a428289b889f713ec27e899c931f263c26784d31325263e4ea84d9131d1c7e645871e8f0320543c04ced8cbe201e40a88070c6126fe3a58727902e1c9a4d6c80f0e9d26964d689a5137d26b62808505135933ae3f6879499d3206438f4ce7822202640164ce587461aca671c09b005926ee27b89ba9343140428189a099c31e443bf4cdf812200b266ec1130059269628189a499b7077c18382ec98c71b2463147998f321e7c3eb4cd98d921a3430c86f0998f331c37847c3902a1f0a66bc09d005933563cf87988f071e0c3f6c8010fd9334e28c86f499371b1418f8c9a99a3314440d4ccd8d9a3332650c5711941333e2f386490991333617b863b0db1332e366826505fd32b61d983de985b1b3461582fd185a09ac1368cac8e8b205c3a24cc98ea21c6638c801e98571b342f681ed03de30aa3c4c80f0f111e363ec878c998f190417b47d5861e1f523fdc7fb0ba91f5636686dd0db617743ea4cab89c21b6c31c84c2903b1b34326826b04da32ac265470b8e162072662c2650ed9330e36681e905f53306038840a8f9b209c3e64cbf8d9a099417b4cbd890e119a252c6cd04ca0be2250c4a10052129265dc6cd05fd32e636686f2996f1b340948ca689031a5c07382ba88f7120431f847a996b0efc1dd80148b2715c42c94cb38af2186c1b886930b391bbe34786ee996307340e385888feb15e42be81a88e231c443fa85d4995f14542b447d58c760bda386c70d0fa91f3e40f87ce995b0f0c655c3c100290ee61dc83b5002910b621687ce8fd71fac4154ca98af615f400a4ca78876147c26547af90021eba620c4e51881329621b84d30969328e2bb86690bfe16223b6c69701ce0ad2387c70f0ed91da63b487eb902a1faa3fbc7f70ba932861b18592993f17543e988010ff532762f285e105ed326e12d82e89933078412d82f0992f1f34413881a8ed720043b54c95834e18740d54c93834e187463447198ffe1c62648c33d06e90a660e38167031d0a3e147863b0531323e1058054991b03d405280c502a61cc4645c8190e99047e21d84c4823b047c000811c991301fc0a740b3816a02cc3274c8784be0bda642c25d0569031e12e8269018d320e33380ce984f1a546134c81821600b263fc167031a062c336829298fb059c0c64c7b83a616fa63cc1c9038e084263bc395072e0f7a63ac1cb005931ce058810b018d31c61cd802c98df083402a4c6d81620a2c0634c6b80aa015c30482108eaf20643ab4c69838e059c0d54c67839206b2632c6c90d0a318e31086f098c31b1c2ff86690db1317e16f82e10059317616a833098b70e94016478f8b961b4c40d87110f1e200c17485d10c61172e2e285cb0c620ba462cc807102a1e4a62bc129189d315605780cc98a7008425141278c46103a091c123024e0052628c8270f1d10b63858828884f109c012842c985330a42654c4f8d9a079418682fa986715bc32f85f718653136366830f0db2177417b4c4b8c0a139a624c25f052d1ee63e68437069a1c443dc8452988f15dc2c34c458e7a203c3954c438d2e193a620c6050db930fe16e8292987b0e7c3594c3b8d9610ec28d83bd098530e6365843b0a360ef42654c3790521e4640f8790986b09641744c3382ee16123fbc81f0fed1bd636486f49863096c1774c2f8d8610dc26a84b4904b209c4124c2d8992193417e4c2b899230a622084430029309e2bc861d034a16722ddc6910ded16e62dc802b0b75) (q (ReplayFast.packedGroup 6 0x662710c0e91c3f02ec05c864e9c3b187411a43e987d2176c1f04e1b818a0b143c687369c3304240644e178b1e066a70ac73901a5384e2ee85ed07c937ee1d284308eeb0e9c6fd440d8f561d0a203c4070819090e38a87750485384604e84309c1f175c2f183e49c1b04442544e0b8056008c2174e09870a1c5a703c25d1bd5381634886f285731a5430e81a50b310ac615c86410561380e07c80a308be035a700c7ed0f411cce399872a817b02f43274dff82d6063a6fec0c50002012a6fdc6b10b8116562ca85bc855f02c406442ab855e0aac3274df987f611dc1b94df78072015a6fac2a102ca06726f9cce90e5137c6010842a9bab03146ea80d4856f192c31e82b69bdf073c0c74ded83a206326f5c68b056537a621d847c9bcf31644044bab80f601e45d54de5806a01825b1c08700fa2d8a6f1c38d167537865958ad90b1e2d022d6c7150fb216b23cec79d0e85272e688847c902b0e5440a49c182ca05e2103c207031926ee4e589bb1381377e36682651885377608680ce9bb707a46654dd98df623ba6ebc09300b53756398873a9ba7022c02d4dd18c2a1bb26e7c30f094934ae32c8d2a9b4b0be417d86410bca1bc249ac5f51b49242649a89e102ee24226d8c68b1b6137360d282ba92eb25d420989729b971a443784dc98bca32ea6a9c4851aa536c63338db09b8f181c6e2c3170db127ae33089ea9b87186c34983710b2d36260bb865f0b0527ae32e893693d327ac4ff8d8913d1370618288089b7f0b3418583309b7b0c346b24d73861e35c46b986d89b771a446314db985aa198c35b4db78ce6201a6dac66b062a1b626d9c267035136c616786b69b5f0c144344dad83c608e26d5c1770501361e2fc8d869b5317cc2fd890a9b4f10dc25b4da5869a16121fbc3af0c2e0fda6d1c4951b21327637986f50c8232726aec3b30c3635726d0c6011b3f19b46234d4d8cca35326cec5cf0969361632d85fb1b09366e34286f29b3300dc00a4d9786161bd42f28c869b2b1a1c6c54d9384920cca6c8c6891b15363e349859c9b1b12242334d7984b635e26c5c66705ba1ada6c4c6fd13f5361e2fd89028f071a040cb8d030f060a926c2c3090da5360e2b88681100d27f637f89fc93d7360c37f86f913d5360e4fe8d818df6279a6bfc1ef05f535f60f48d5a999333240a74d7b8056009c2554cbd886a32f26bcc257125130fe3338c3e9aef1df43184d758b3e16226b9c5d70bba20326b8c6330c7632743784d6f91de35b637f88ec9ad700941ab4d69804210c26b3c25f052535960f282f69ac7097c3274d6183ca356a6afc03b00a932ae1db8caa9a9b1a1c6a64d5d86e210126adc30b190d35661a083548d1b1a3430c86f69aaf19844034d55991616026a9c59f0d653546005826e9a9b16bc2cdc5970b36175c30e8cb11a9a069a6a7c091047135360b385889a970cf41b947bd8bea121c32e843509b20d3422983cf0f5e1ef2329c653087212246a14d2389ca348a6a4c49d0b621aca032c1eb00ca08e26a3c16f034d35162ff86690dad16d61cc839b0d65161e2da85869a4b17fc6924d43869a30a26a0c663194a34fe1d386b69a7b10842b44d3b83b216f269cc4650f861f4269bc1e905ed34d60bb87769a671c543ba8244984b168440fc5f5103d302e350869d181530266128c089853134c61487fa9a63106c27285669a5f20a43e787fa9a5b325c3694d2b8bf61b4a694c0d71a4f1ce43844d258cd2311a413c689004e126c35d88270d6d348e30286d69a431a1437b424b849a092c0164d1f8c421bd268ec6210ded346e22987bf0fcd346630284e30dad342e1878c6099fb0ef427084c287eb0ebc1fa8c2e99eb181436c4c258d3e309266dc6050db9331e1d684b49957137c26143f58fa61ed41fa4ca58cc61ad264cc1d70b7931b621b8c35875e12d2618c251049e00b2614c45313bb1eec3e842478e2a1dd4123408d811a00b2417c5090876130a413c6650b79207e1a685809033075c2e048178c3e1bda203c5e3080d205619e83768ff70eb43fd47778cbe1dda3c7c6bf0f1d204e1348d0a8b971b2c61445c78b8e172a2c3c5770b0d203e3658caa901b1b24663480b8ae2277217fc6cd05fd20263628c349007099467a48018d8233f23ffc6c519b51ff618e8c988ff71b0c65247e1821631b2176c6c505d916062b785808fbb1b1461845918ae216423d3c81f0fc11c76413871c8677209c19d47078ffe1c1a3b1c7ff0ec51d663ff87588e471ffc39147738ffe1dca396c7ff0e591e7e3ff87a68ec3203c3b04733901e1cca3c2c79f0f091df63cf877c8f8b1f743e247bf8fba1efa3d8c7dd0f611fce40087fa8fc720544094779902a1de23ddc8150f751f6e40a87e28f3b1e743ed47cb8f3a1f2a3dbc79d0f6d1eae3ce87aa8fb31f643f9479b8fb21e6a3bac7d90ee91d963ec87648eb71f643ad47f98fb220ba382c8190e091d1e40c87468e07205c381475d902e1d72318c80d0c611eb640586308f432024318471d900618c22eac7fd0ba91c6e3fc85d487271eb41c9433b8f420cea00fc71d003d1c5638d801e8e271c5400f47098e26007a003c709000d1c1e38380068e0b1c140034d17869a17d432e83d10092085c0b9858485d31b1417442f18d8a0bc2175c6c505d50bbe36282ee8da71afc36946ed8d821bb225cc6c30971) (ReplayFast.packedGroup 6 0x136c4694c5b812201ca022c1d718b5010e02280430bdd3dde04e81d704a53dd6130801499c7040c6714ce184b60aa467082e89ac71b346b14f7387560f3a7b8c25d1c8d3dbe3318d229edb18e431f86b69ed715ec2bc86490c7a11e479ec39706e908ee6f280ab1e7908ce11d85e504653da62d782b89ceb17fc73a43db8d960f6c01c8ccf00753d6e7ad83de9ecf09946de4f65860e223a1f0c3e107ca18047344f5f84ca3d7a7b1c2651a6d3d862bd857700520d627aec2cd190902d608480c9055e02d42644f55807201527a8c4cf1ea139567aa8f5c898319342608e549ebf0b5415a4f5d82c223627adc60900aa0fa27acc63f0c721aca7abc4c90262130a7aac4db11dd3d4e29186f29ea3135446d47c98e321f242484f4f86aa3cbc19f84049e9b168416540bf895e22ea01ec373007a0dda05ec0bf01793d2e018807700993d260b281989e8f04341d1802c9e8b0e640164f13806a3c4a7a1c0ef19911c7e38f804c9db3025c76c4f0f874e3c3a10cc29b0d320b1a107c20f0bba08627a0c0d71e7f10341b44f3d988a034a787c1111e1d3cee0ab8dfd0e993ce600480549e6f0e841ac4f3587360dda736c18b1cda063a799c3dd00ad3cc608986b1074e129a797c33d072a0d52796c03300993cae077873d01a93ca60ec802c9e4f00dc04580569e4b187c37a4f238746158c2544f2181623c12059c0b3019110561c083ed082937f66748dfc9e3f008401284aa9e3b0e8c04d84289e3720143f485929e3307642df4f17884226b201ec61b0b3100ee01d803d0bdd11c61d1810708e2128a78ac22500bd398e0e38e629e270fbc03043678672163c1b34f1181160152787c0930059263e1a0835a93133c3c4c784db13113c3e26a898e9a133424786c4d509ba2272785c45f01a93c26052827d0189265e0db89969e0f1d940ce4f05821a0322781c40306e5314e0128c529e0306cc0b2817c87af02144d3422d87ae10aa020c041045a01ca62dc09d18b53bfe01a805e9b8b181c31b8dc49dfb117c53e47a78f4e1fa263ccc791df70ad40d54ef9807e32a277bca8f0a962a3277ac2cf1d0d3b762a58afc95e73b7455a8af304fe293a779c07914753bc652380f915513bbe07680a301a53bb631e864b02660aea4cbc29d058926562bc8995069a265a4cac5a1069a265276bc577126d3b5676a8b27070e2cea4d4ced713522b22775c27f13813ba607e80f514b53b9e03f8ee58066012a6f7c5770afa37ba771c10d09553b86044807b14753b7e08080af01913b7676e8a5104f2292276ec27b04fa2ada76dc027030a033a76cc3d900ad3b5e0df81b915613b561c7838b163d3b4e03f8087143937f63988dfc9147228c2d088a09da30f741ad4ecf9d562a4a764c5df0bce10147648a5e85170a2c7434ecd9676152c5a04acb806e01ca29dc53b15e206d456f453b838606e4565446f873211ba29bc53b166614dc59c453b8a9614ec59f4ecb94b6152c52c4ec98af2298452c8a4b14ae0fb42c789b49d8f295c22f8a449d8b087c5214ec38af22732760c44f14bd3afe2b086d694a7294c2278b109d7b04240674ebb81620332755ceab11d91c7e38f81509d0f15dc2be8e8693c7278c2d089e09d73002402b4eb787fa0dd275ac57f15453ace07780d49d6302141234eaf8c7a19242bc857b08fe11f41fd83749d5b3ab434e869f15f93ab658186a116813aae2bb857911ce168446f4ea99d52152c2a28b3c9d532cdc2a08b329d333a5c74c4ea78aee15f40e9818e9d433a845514ea595463a8e2278aa89d43153c58f4e9f8a9e2cea74ec54f157d3a6e2bb857b06b13a66553854915511c563ec871488df15e42bd846f06ed090e10f82429d2f15342a78b329d2b0f4c1ce83569d270a845324e918c7a192c15a4e8f9592298413e8b029d1b042c0674e8b956a15fc57b4ce58c7a18dc1d28ce48b6b18f431b85b49d130e643594e8783a2063a742c65f0afe0a024c9c6e1133a264a741cb2f167e117c53d4e81816239fe01c8ca89cfb15dc2bc8e7b8052009c2de4e798c6e1b5a73bc09d085d39d633486de8b77187c29485ba9ce7175c2ee82389ce305bc1374e6f8532398c736c603188d39ae08384730732129a734c33d06b1399e1de840a9ccb072c0d54e6382ce062a5aac09500a92d465aa82a316a1398613581ed05ed397e08480ca996f16340e98c46978332dc0744b8f979e2f041518b8e9cbb1a143784e5b813602741994b5b96b62f5c0fa8bfa9cb3025404e83e29caf04a440ec81d1cab04a472a8cba903b193440e4e558bda07b40f785ca9ca71a2c15a44c18c9a12f42608c2b1975394628c8d9a9c9f1a3c379481d89960f0c40e4e4d887611e2725c3710d2611e24d3c717134d39261878cbe9c8f0c4c148411f8a12047a722c5091955390e0bb87a11916160a720c69d08a538fe289868c9c7b1fcc3d04db98d1636e269ec15f1a7938ee0b085689c73322c3e94c3d86ba0e8461e4e378a1a1bda3dac3150db50fce3da83f29c6b03441534e338d921a4412e864e9c63077c1744e2f8c0a36d2418c1df106132b620d8cac9c5b19041484e2b84be3124148810b019138a634582cf1909389e08684a29c4b340c0cb87f10f0a0aa26a3c5b31a8e167205dc4270862024420740b9817202ec353c6ad0d4e193a06cc00f001203644e54e23844a))) (q (ReplayFast.packedGroup 6 0xd12809c3a51e31166e6238f2f0b353fbe3478fee9f47181c7d150118c72130a7d1c2491f45390e2d085f71c85403e0cb87930f020a92806c82b0dd9402e18f825b0a06402a0aac70702a93676410881b100e1f346ce41558ea2054e0a9801702a911a6307846899d719dc0cb8d030d3e0a923fec7fd19d6340a7eec1e11fb93aee75d80cd04da0be2805c4370c261bb441487cf1f763fdc18084cd0db9309632a8c24a013148c72b45298c3e14a437a50079a223eac23f8f890b2d17562fb85d48a3b1a5c28e5005862a3182801ce8d1d7a0cc2142c1771b121f941424fe99a2211fa720c5f5075a15bc36086550c2a07847f487110d3a1f7c40f4d338c0e1b723b3c5f70ecd27763e884b488ab11544ee84b48ecf09641818e3102ee160a2d3c34d1c82207a161c6c10ae2183471e41fd84b2077c33886c10ade17dc0bb87a10c62322c3b3877d19aa36240fd81fd05020ba42d385a501020b0c1908d32a00319ac36d4fff98a21f7a7fec25d059a0aca7eec61707561c423fbc3070fee34aa7d0c7d10975356e03881488cdb3584132866d06160b346be8d5b0c661a5473082f9189217741498fa11dbe0ac22c9c60d0b2531fe7b18e61035119b67b3826506160b347ae82b31dbe31fa0c1c66d03060a523cec1c904a509a61338268867f0cfc4c784ca863319ac30383190db1141e3ce85068fff05cc14047f799a21ffa0c3c7911fba1fda0c1c187030606a2329c5010ca51a6e2b787950f26322c403869b0b013fee38687fa99b7138c66d4ff9832e164a7fbc50318d93fd63e78d9c9f771b143c88fba986b071c0d4442d885a30d27f9c149028a00fc039451d8a3a1bca7f8c6911ea53fbe29386f28ddf14743774fbb9fba20126bac1730cd235d2693cd2701a9205e29488168087010c7dd446781a2119a7f5c4cf1fd53fb61cf835c9fd30eb426984370ade17d41a68fe90e350bc621b82f09fd713d46364c0b886e302a6c6c4351b193fa63dd84529fcf137445540e581ca10fc0604db78ae236da7f2cccb091f04940908ca8891b123424789a69fc7179c3274fcd84b619647e64cc18a2e33027f0c6590d7e3f7e21a87689fbb174431782e89f9b10d47e64de9892a1a246f44fdb89fe34021a7c57f069d3f6626a8da69faf199465b4fd589aa23527e9c12905f5294e5298b169fa30e243e44cc1883633027e7c4ff18d93f36341878e8ec706643b1873e9f9726fc0a8471f806601fc38f4fc98c02311a3b4c5710ed1131e1de850b098d3f1e28784c69f8b114c3df87ac98ff31fc1474fc38876193a726c5091c993f0628a80e7028909a613480149f6f19547db4fbf801203227dec0871e553eee05e812a8b8700a401385c29f4b143c1e047998f3212ea178c2f109753e8e0f18fa51f46324c10847698cfe201a2c8c2270ed216427dbc5710ce63e72178c6c50fa21f5c4038cd50ba20bc225dc4d309753ece26983ad1f6d0f861d98fb2872b0fa41ca83e09b1b19d46c64fb98c5e1fca7d6c4d31f593ede64f84ba9f6b042c1574fb38836102a4fdc9fb1f6327cc2d089f69f5b19741a68fad097710dc25d4d1799161ebc68b44bb875a12ea7d7c71d0fbd3eb671c858499830ecc6604f9f812a016a19fc33f06b5162e2d786870b31162665b8f9f06a90cf633285af1a9a16242c58395067a18041aa4fab86de00527d4c2650eda12047d3c1cb035138760d28e1c9b9b1a546e64fa5842a3c9c1194fa3842a3c9c6d64c8585263b7c6424f9f996e00ac1d08f9e9f4332c40d44f9f831616227cec6c3086e201240ec1290a1e2072234c6830ae20d8c78d87ad05461f142344f9b8a2e01c40a34cb78b1a32dc0c54cc18c4633027ccc1e9197538b6335825f189938ae01c80589893097c71580b1189237b41494e2b84be38ac0c6802703a203241494c878c6638b2262c1e9190d110e0348406878713142638443078600521e0c4410782130a7cbc5a11a053e560f28cbe8573309c15c839b06e5391621d8e44901f1b742ed880e999b181c0f28ccc9f2705841994e3184b20c0c71845838cbe1e543c98c8b0ef2160c34f82809e3715c478d4e1b81ee386a6a3c6411a8d3cae0558f2a9c4b03bc0a8477583b21dd26a1c6811c4930a621b8c28981719746a14c0998163022413c029104d31fe0e38c7e9eeb096c7ba4f7d81e63df27b8c2cd1ee13c2607b8f0887b70f641ed4f1380fa3c4a1b3c38b06cd3c2e0798f0a9dd706cc775422d874a08b270bc1b91c2d34f628b8d3c9a931a1c6a44d93861a364a19dc573067511d6083847490330e9440c4f2382223c8a238c55708e13c762b18f1c938306cc4e04e07859e381a6fcc3971bf1081e0e78206975701f45d54b6381122d8a67ec50b19f9202e33c880a933f03b44cf48038d16200a3fec6c50ff93c4601b8f108083023c0204e69872a39a2565c08b15953e461cf8e9a9a970e546a54c9382ce324a648c39519213e3e311807104793dd60ef831f05d1098e1318f748f331e641774f8d885a1bb27c5c6950b393e261d384aa9f0f25b44c0831d123d33760ea8cdc9f0b073c0c5447588ea03a27c1c8050efe0a927c0c09700b53dfe1d184a69efb117c05580d69b3f062c6cf818c9ef706e42bf816502f53de62ed840a830b03240678009005a061402a4f51812a3d52469c09707b237da464cf511192) (q (ReplayFast.packedGroup 6 0x10dc2fa834d0d8215bc71b87fb18161f4c3e88c8b0f5e1fcc3dd87e307a20f3c3068457037e0e3c04180f90b553166360825b18b2326a333c66711d93e6e04e842a9f1b13744534f8784a60cd27c1c6331ea53dd61de84ca9ee737347358c269e5f18cc3794d71861635c2794c4d51195164e1af81950b251db6166876c900314047c688009c83146437947bd8a32381238ac41307561ef22d5c7150b5538de3fd8e39109538d62028e2587320dda700c3a51e510b4e16a868b0d6d036e06d82d3056937a612b86611009363e1d28d3a9b13002c007812a845707240b6822b034d35d6018805e9aab198c36b439f873e023c66e4cf984163d424dfc0791c4a26fc77f4ccd812a0fa2651cd85061205dc80c8820926b328c7318598869f0e2c1a7491f8cf64072425c65d1269164e33c8592903f14246f448118bd23f923f1c65d103d1e162fb8d8886230c4466646e58bee36240bb8cf88aeb1b9408f884b0aea1bfc46c850d0d1a195433b825b0d8a230447384351a3e15c46c788508aeb1b942ba811f109612b43c246e59fde047a352cff3011e05222e4c5f50dc915d6425811f0b4e236440882a7091612b432a867704b615d463085ff06020c5443482c10d4a1e4c2f6891f10a115d640888a5023e212c33b825b0d8a237c2e4843511821a3c3778c630c3215d2352c7790fc60a046ba86a499ab096c80785ec8b4f14342708cd50dae169c31985e31c6d335628685d70bb638dc31f84c29097233c42586ff11b2335408f484b919e19dc21b8d5509a61b1412d85c91c82047c70088ef0cee10dc26986c504b617244088317062a212c2738d4511bd212e66c84370caa19dc12d8cd30a32058431088511062212c18e879905823eec08b877f1c69390618084370cee096c3628d5509a61724700c8ef1bab318446f4d9d8a3223626aac811114934c626e8fcc9a4b03a4004807299d701cc0a3478599b21e122e4c6550b9110a61d184288b9315bc7e2834d0bea35522e2c43709aa367436985c50b92201c3e88c2e9023047c40886ff19d6236428c8d309023204408f8cd91fde1e146ea88ce923f347c29188ce9023047c66c891f058219dc12d86c51c02236424584cf102223ba418c1e11061204621b865511ce15c47db87ad10221efc35284530b3e16841a38d2511bd380608f85190de618cc69188ee9bab148c6ea4df18a1e37561db860509c6169a48fc91f10d1212e32a867704b61b14433884b0ae2363e0cb8e01063a1a7c7c1491f923e1bfc46c811f0a3233ac698c6f30c7e32ac4674ceb8dfe236466ac5190d1a096c7f78cd30c3e230445a88e71fc21f447ed47d78fa21f5c4038cd50ba20bba48fce2f11dd1e1632a867704b61b14172829b13ee276c4e985710a4610d431887a11a3e1e143f68f8719d6247a697c85d09a6218267dc0291be130963108cd2921f073c19b480f8cd6348a3dac66b0f691e0608b8fc68aeb214447388a50aea237a372c34d0dc9049e03881268dcb104c7b9469b863a243a08fc11f11e117b612d8cfa8b07028c6ea457383c20ba2216c6931a610bc6362861503c21fca153c4d9114907f669786ec82ab17b4281842c823f07f437e88d902aa36d4302811f0dfa19ac7978c610caa0c7c33b825b11be2294467856f1c820bc47ce8851022e20a46c78c2482ab1bf446c811f02aa0a0c30386dd09c2310463086770caa237c45288cf1c82402c428862311690a0e421830310d1055640781550cd636d46e386050be2047c63088431eea096c3628655119e237c45284370d35055637e88d910d2047c6208155063e0a6c141880910a23e8c4214283901e047c63087950f26322c3dd88cf11be15cc45241558dfa2364407811f18c231047cd825b0cee0c7c7ba87930f020b0415386570ef20a0c05185830f2e1c340ef86fd023e228446583ad05e210dc3fd81190dca05840aa4f9b9eea1e4c3dd879519162194430885d0ae710dc26985729e5f1b6c6dbc4e111b1203e08f86fd11b2143c270880e8c4701c412486231b59363e0b08f9a9aab1e8434e8d548d370d3434d4d3186e2120a2c1c1770bee160a08fc11f054b1bf446c411f823e07f637c88ee823f047c32a8301063e19dc12d86c5062e0c547d2877f105230944678869108610dc1608e3103fa0a943c9879711be058428b81950ef2201c6db870d0cd217fc6a28d310502173c47384cd02e612d430d858d0a023cbc6c788c09f4b0c7c12d87911f763dd421b883e984b233c45a85ed8c26140c37642eb82c2159a08fc6f911de1954180831f0cee096c36284e1062e0c546a2811f19fa131c219811705d61e4c40382098ade237a08fc4e11f4a351418f825b0412047c41781170bb60bac36b87930c761e0441785ed023e3914284867702c215942b384930856008c0c9812302e2065415282c110d1082634c84e10a1e05842b2856704120e8c010842b184a346280ec6130a0a1bb280dc3372023008c01082e2841315947bf856683ff07fc10485ee9c0315c47008d029f8b15bc1a68fc49f2f137445243538c020ee41a98014984b18e46554a9d820203a21a9c35307bd1e9e0f08cd08b4f404436b45759f2e1e9c61245738caa169a0aac6c5060617f471e85730aea055454e4cd185d2334436950198ef20a0280bc02104a538d671a8144a02b17f47d9436b86d6) (ReplayFast.packedGroup 6 0x18f431b810120c22c9c2c980450d6e3ea458f83811639416615e905b20ba4162832d04f0595418e2d08b26a0c30df4811838520bf3ea458e505d853a2c4282dc64b0c6e08141498deea0b3295407b81b71576059413e81990eba1e1c1624709836e37bc55d816503321d743c387091546415c82c8a5501ee0b1282ccdef15761c245519057036e05940cc875d0f0e315453880f1209e0b1a384cb1f010e03ec55d8165036e06643ae87870e123b5482a82c8a0af09c46f78abb04f20cac582504fa09e415634c8593074e1a845905053963e06dc16387870f161d740cc81650e322aec76a8381039e31c458e5051806e2d52827c69f164d1f8601b8c8e8ec33f740f8804a835f345458e4049836e0a840cc40478bbe17a4023823d206e08e2023ca3716223c54018807700be1cac3b080050af215f40d78ad3008e29c405580a305462a2452a8199036e06cc57b87e11575011e0508049008e2c4431e85df02764136592904b8dee412637488f09e2b15e42be821b044a412202fc5790afa017c78a821b209306bc569504780f20214518504591da1bf44f049f39aae27ca821c1cd0901410616a9020988718f431b8c430d6940fe2d088eca07b29ac0578a4c891f123c65d503b863a260a81cc2a314d9343631e85770af218dc68686b4a06f15e42be81c903553a4e7498a9a93eb15f42bd803f016200522f9c5f313e9334612d81df19a140d66288776a06715e42be9031839a06aa817ca6914fa163c539502d8bbe17a411a4e939d262a5a815c3a7205315e42bb8c989fff3ffc42450278bbe17a419382349f4b25bc7d288eca04b15dc2bd86371a460d6a6f1d02716510e468128aa4871f378c1c8838f1665378e6f18b409d2b15dc2bd8e94a04f2cec2c78ad6a04b2a5c2c78aaea0470e2c1c88b20a04315e42be8e64a03f0dd458e501d9582113c52450199432287c2278a049d4b3a94523428985123a327a7c44f14c13ad675a8aae92573d3c575469b8d3624aa807c5770af2363a805cb390a922cfa803c5790aee16e27ffc899060e23da7f4c7851ffe38c27f2c09500593f8e1d3859383ae164a7eec5770afa1dea1e5ca1907962c7a7edca15160a0f245844fc794162a640fa8a949f87063414382149f6f2a5454d8279153d3ec61d385929f5706f40e08ab287ab18f431b86b686af0f541ab4fa98af215ec23983769f472ac42bf8ad29d6b3ad454a4f9984fa2b027bcc6b70b710a0612c830505013d3e526844f15c93be62bb85791d8b009401185bc9bbf15e42bd8fb6840b15dc2be82050ef7073c0c641fb84b2197c0ef817703f61dec1404d3f958a15fc59143e587ca0d6a686c6b7074e3262665cead11d9331605b8ef8988718f42bb85790c6e16e40e68c4298ff0e9c2de4c439a7e16f260fcec515bd2f5630d83711f152ee613d827d17a9204678f83a3085d12061d2859283df07bc2a7854d183d115e47686ff1f6107be5dd8549177103962408cc50396310c0f78fef01ca05847e0812108ae31fc187876d91e2355c47740e58b0207bc6218265198a3a344088f9903da32ec07285e50ed920466628fef03de310c24081cb0242115c63f830f13d107be0f781251995115e4088481034609946888ddf01ce3eac22b80151ef23d3c6e68c430eda12ac2f18d0c9e9f331424080e702263d3c09281211ef1337e1d18cde9f070e5c0164f4f998a042c0898481039609940738cbb1e9e03940f78f798d2e068c7d58fe89e9f3e640f681a89e5f175c7bc4c4385aa33123f7c26518991f3e1d08f4e8f8b09a462143c387320e8c20243c18782048c1e1446588721fa43f787cf0f8a3f3c29f84649ce30c3c69b4d71912613c472b4d578df223b2699c6fd11d933de292814499ab025404e8e128b9313642e44cbd88760ef47d1476988721da265cc3b308361022113c611044d3286124831a93b70c7c7e649d38a261bca4c0c39706ed183e33f860e92b31b2c7f184ca902f19e4376478f8d023352317ce310c5b30dc48f4629886e355a2cec5790d260dc430d842d0c9e16740738e1f1ce118961df806f081d16fe31686250c5218bc3c745938af215dc2df4127824e164c7c747c199b206a22f6c3190d22080418a82cd1ffa0a446308c7c8bab15bc36281df0ba9089e18e85ed032e33dc113462b83a606320f6c26b03da32ea25bc7cd104a12e425b85cd0c561bb2307c60f19411db613280e70d2e3ea406d90068cd71b2c7e14667862e34ca2d2c145007e05222c0c25d0ed908062d286670b0219d4100866b0c66390446c8817130213c44ac8f5d01a232f43e087cf0dfe274a4acc6670c66080472088d90dfe25624e9c9b71fd6276a4c0cf2f040116967c182008a4f149c65c45818b020804333866b13a626046b885a49303080433386330dfe26024e9cfef0401260672088d892b30804333866b1ae225da2d2c5a512b125de4b68575130116962ba89768b0308044e98fc711b10d2e1a585a50b01274e33386ff0cd618ec3b689d29f3b3e7440d4fc78c6639027dbc39b06e93e763628fdc8c6b0edc26f83de8077396401d42019f3a23c201dc6370c6a17bc1f1803b040201527d2c57513053e8e30d8371085a04e4207448b891623627cec6670df219ac47747f3862608423d7c1171b4d16ae68084d51a59115e31c86330a2a120a1e8c3ad09a6)))) (q (q (ReplayFast.packedGroup 6 0x1c5c593837d18f5029e02f8af70186416c57281c101ee15dc2bc857d0af63a9c0c88299031e2c9c0f88ad3005638241208b1d043e0dd41fe8a3680c71d3c3c4874d0eae1cc407b81bd04fa031416582c5000a02a405386770caa1c5c0bc817d0e3a17dc3ef834a80c318f431b8b270d6a3aaa02fc05f19d2018407c8ae500c62a8c042821d056e017c674806101f22b940318aa3010a08745938eab0593339462f42b783b212041d28c5e843b025c0488a19146e0b24018804a80c7018c31e85df162204c482640f980c6017c39885770afa03e450c8039040e33e455d8b0504fe0cb455180f5018a028465440f980be33a410e80f9146e00c402581f11fba0adc55d40f9843a03e402f872915760cb455180f51bfa0ade0fc875c843b01fc15b410f891a1f2207cc2711d0e2aec13f875c80c703e4551805f19d22a240318a19021e0cb4572410f81020b2477240f99512018c50c805f19d203d4773810f05920874582406395120294030805f0e6203e455180f5018a09c47438abb0706018c0df900f164d0e0e03085790af60df400d838308062c9c83083850e122c7439f83750e5a0fac1fe8de5146d0e0e04b8b21204606bc1c18b27020a2c740ec8c7081f30cb457280f908ee043e052805f0e620314138827f1d0e2aea07cc10f00c2025c02f875701f203b45908a71074631d46718ad303a22aec1948b0503e63baa031ca89014a017c3988aa301ea03141388e87157609fc5828063043b0c9c5724063954603d40428cc880c30184572806315a62c4410e85df0bd208d4428447786522c12164c5770afa07c40fa8ded1575018603082b6833f155423b4061859228dc3b88a190062017c3ab806315a609140cf8b1f19d203d43b08abb1e9606cc38b874f0e56018420981508ee30c9c2be8577040e2aec0318ad300be1d5c3988b0504fe3bac0f88b5500722a2405280c501ea0ada164c05f0eae018c56982450e621ca455d832d154603d41648037195202843f08b050edf09fc06242c980c62b4c02f8757048a1ca455d8a1905921d761938b048e53075402f8ce90aee15f4743818d040e09c40f88a191bfa3b940768a89198a29c2164c1f91dd5091658f85770afa022403e808315ca28dc50c87e1040e41445828abb03e23baa031c19f163e072c3fa8063011201f4572822f146d067e1be824480c7018c81082ad14e203b40e587f504361c5c38c87710e7e1d740cf8ae480c7072c3fa821b0aee15f4164873f0e5a1ca4572822f146e35d40318a1907d60fbc1038b1d1576377c399c1bf164d1ca681085770af206ec0e18abb164e3bd42dc405f8e76017c164c7332041017e39d8ad300be29c407682c90e121c4c394876f163d1ca602f8a7101461ca439d83a3072e2c847858b1c8edf022404382b715c91ca6569805f14e21cec31e864b0c8615e431b876f16423abc68a8b1d0e52380a3b7cad300be29c439d81130ede11644b38b250aae128a3b7c0a301da035c394c2a316211c2653885790af60df412281af08062c9c1c28b1d06ee11644cf440383b21ac424041af86fa18f432586430af218dc59083831d5e06ba122c5770af2091458f405f80be2c42122c38d1daa2c843588f1880bf100c02f8f15146e066447886e9027e2c920ccc63d0bbe1bc202fcad30ede066457281b500be2c7c0cfc0890489017e569819915ca177c201863d0aee15e437888f10dd22c9402f8d8f164d017e3af87290af637e409f8b1d146e385c03d800300bd066631e85df03321bc4478419995a61d7c3a685e90c9615e42bd86e9164a0cb41938aa305ee03d41648199201e37e40cf8b2683332c7c0438198833f2c742c7819f063e25fa201cad30c7a177c3848b110806413223bcb25162218f42ef904a8807100c07a81351545100e588829b0ebe15dc2be82c91d422c9c83085a31c46059455d8e8703a206341438d61160a100c51b807b00ee3e0a201c5790af6331454482e712fe163c58e840308ee0dea750cea11622041414d875f209e2aec0b28e239c4604fc51b504f83b215dc2be8ef5005a12041be8b1f0e26020c0448f839432081c57242c9803206d40dc8ae5164e403c1644ea18aee15e40128ea1037234ec5934ea180ea0094588829b0ebe15dc2bc871320c22c9c78c8ef50d622aec5908165071a388c58f8091146d1c2614d873b0e11259e22c85790af611742318b211c4a2c723aec1d50af215f40d58733855a0a6c384ceef14e1168e0dc871285931d340cc82b7865a2a8a0ccc14d1d42055a023ca37008e35d439980c48133295414d903715a6192c2bc8637057a026482d819715760a5413e8866820340fc4b34099836e15dc2be9059056e4174827870905922a8c04c810920ae04042d182c714e21e1c3c587390eba06640b287191576073c1038a1900ee28dc4fa8cdf005a2a2459083971efa2c72164d05920ba1c2482782b7036e15dc2be82c90f0e1e2c3ae819902ca1c6455d807f040e2862080d05902024174384904f036e026482b85a3058e01143c38b270eba06640cf81650b1e2aec58e81cf1f051c2607d80f1154629c40578e188b472c7c15e864b0aee15f431b870904e2414c041807d143228dc10387e105210ade82c82bd032a18f42bb85790c6e413c8338a71056e0a848348b270d6a259c2d1896aa0d30df4814506786fa) (q (ReplayFast.packedGroup 6 0x35c2ec805f0bce0f7c793413980be2c8c0238a5513ea2a2425785d90bce035c1ef864909923c9c1e5889c821f035c58f804714aa02a402f8b23043214b4057813f19522c94017803714320f2c041804d0e4a1edc20a8b1d07323ea206bc0a9043218f42ef85570dee2c9447886e9162102fe3a5815281532c8402f8649008e295476f8a71033e043c2f380a90162132454480a1035e2c8c10c863d01ae2a8c2ad8b2508fa02fa087c45908be04e206bc0f3043214b42bc80d51e561d0c04287cb15ca124434c881901ad02a602f8649008e295476f819f14e22c8459182190bce032406680291d5e03e458e845f0152132445d84d309aa226c40788c481532c840238a551dbe29c40cf80c900523abc07c8b1d08be042c57b80a91c322a8c0d780f3043214b44fa8a3700f2043a0cfc05f00c215ac10c40d79d562c9a030c05f0bb2179c1ef8b23008e295431b80b50dae342202fc21900be067c551405f808e29540308a891e42017a053c6b301331a74476405f808e2954053805e80c308640238a5500c2154c2a88b1f16420e3404380a715ee02640238a5505162aec10c852d1e563d0c14c8732814f2c8431e8637057a1a8435b88ec80c3011c52a8edf164a0184053814d14e2035c3a187cb164a29c44b38b21043214b42bb85790ad206bc24886990d421a7457b9013164d018605382190a5a011c52a855d1e0a2c7c03080870e79029e02380a714a90ade1d184a2824719242f384c90afa15ec09142998af215ec22c845f1e6a2c72123c3d909dd090612088ec8433066410c424587463b8a121c5770af2278a10cc21904830a944784237815e32a210fc5770af2228a10ecfbf00a9086647688f1043a011c52a82191bb2236210ec04714aa15e410e877518862b4c76f8af714e23a44150887e843b011c52a863d0c9215dc2bc86371642362c35b8c551a7629c41d2839b163e2c7423f854908be22f210cc63d194a063e2ec863705121b620bfc3d91f0105e62ec8e7882eb37142754139963a03e62bc857b1301035e055896701a9029e07780999dbe29c2030c04714aa02840578a7112ce3aca02fcfb515ed011e023805f15ee030c0e081bd15ca416c55d4047808e2c7c02f8af701ee018453880a3014e286406b80c50e6a02643ac8089048a2b945698e91206d035e02f8af70aee15f4138827d04f62aec582820d0321029e0308a710146011c58f805f15ee03dc06185770afa020c04c80c504e209f455d905b1d4e06445728ed503e2091a04cc0a3163e017c57b80f70af215ec39787350e721c641be8ed507022c741bb845901ae0a6c150903315a501860238b1f00be2bdc07b80c30c9615e431b806101f21e2c39a81750e261d5c0538abb052a09f478480c515120284002817902fa39fc50c81f515ca219c04c82c720aa418a053c047163e05d4030805f15ee03dc0538a370e2633a407c87350186177c2f485770afa15ec82d8ae5027209c406280a10002029400a8a890072286402581f118fa2b4c11b821f10a104e602f80c320b62b9457b80f70aee15f414c819115a607c412140a7808e2c7c0ba80f90e6a018402f8af701ee15dc2be817f15ca04e455d8cc515120294062827104f60a647538191160a2b4c59381f1041a168c50c8ce9014d04e607c873500be04e457b417f80be2bdc061905b157604e67848139151105d603e8087146e04cc55140f9808e2c7c3ac80f9011201f41228ae5146e2b4c0a7c1c9045e1fd207cc047163e018402f8af701ee1c62030c37d071a0e0482f8b20808f011c54480a500be2bdc07b806104e2031439b878d0186192c31b8295015215e470d829b18d22b4c4cb8b1080c3011c54480a500be2bdc07b8061018a1cc43a680f9154605d45728085029d05d602f80471512029457b80f700c2031439b878d0152419207cc0471512029402f8af701ee018406287370f1a02a483280f91576011c54480a500be2bdc07b8061018a1cd43918ae502ea28640fa80a682eb2b9407c8abb0136011c54480a500be2bdc07b8061018a1cdc3c687350e5e02a420885df0aee15e40bf883310ce21947c08f1100aa063c0ba83d9146e00bc1ed8703164601ec43083b10e3212c4226836106760e4a0bfc0f91576011c54480a500be2bdc07b8061018a1cdc3c687350eb202a42bc81f102fe27045698867031e2c9c82182192065063e02f8af701ee3d3207cc0471512029402f8af701ee018406287370f1a02a47538b270d3e0b2a053c0330102012a030c0471512017c57b80a901ee030c31e86490c96190c2bb85790afa15ec31b827d04f62aec582905b031e3a9c0c8820d15ca00ac59381f11432020477287210e2e38248308b1d1d6e344a023c05f15ee011c138827d15763a9c0304047814e2a8c07c8a19043a017c57b80f70c7a192c1208a37025a0ad45888f15008d0906053812f154503e60538aa30136017c061864b0c6e03e414a8c6f0525087603b812f146d03e60538aa30136234c5918f551b8a11344368b2109b6158c43140a780be2bdc07b80c3014e021403f807915ca286451b905b19f204f46628af3164a29c44b38582814f017c57b80f7014e053a054c5770af206c40e28b27074a16f2053c05f15ee03dc0618a010ada15dc2bc874f0ea21e243b980631576416c57281c1014e09c416586990d3e) (ReplayFast.packedGroup 6 0x311477741399dea3aaa00ec01d003206c42bb857d1496283c4d48e87031a09c40f88f3a809b035c019801d003206c40008047017e3a5404c85770afa3b3453081391d0e063413881f1009a3cec51241398032026402389a90e062b24810821b03760a6c1568af114fa053c7778a430e7e26fc3968a931aea04e451240d78066000402380bf1d2a02642bb828b021639a44d482af20420ab402780d71d9a13f206bc28b135240841568019036206fc0a882c514ce2a042a58f2a809f2d040df8ac08067000402380bf1d2a0e3c04c85770af6013c5998087058e035c768810b06b6287c15783c5151e3cb4019872481af013c0ec8b2b058e026402380bf1d2a2ccc0438b411dd2382406b42c7808e02fc74a8e970131013e02380bf1d2a02640a68e99008e02fc74a8099009e02fc0238e95071e026407e871701af1d3c0ab8098809f01d42d18ed3006e3cca026c047058e02fa000c047017e013c00080990e323a541c785770af60d6c1e283dd143e28742a580870099013e31e85e90c9615dc2ec85790afa06c402781c3038a06fc0dc8ae1156a2b340c6820520b63b7c63c404f836215e42be8b03038206dc0de8af115be2b240d5905b1dbe3a42000c00101321c6402380bf1d2a0e3c04c807f134d013600f80338f6e105a000c0990e32011c05f8e95071e15dc76680d71d9600cc57e80011cd22caa000c1c5013201fc0238e090e421c4c39885770afa15ec74d835b00560f14026804f000207c4062818d1f3100ce04c8047017e3a5476680d71d9601fc31e86370d721c6432485790a962bec35181c5006607645948e090e42121c1c68e9b147600ac66284fb08fe378c4e741d98676011a019c099008e02fc74a807f1dee00cc19d8b28806700cc2bb857b1c121c840ec804c81af026403f8719008e02fc74a85770af63a6c1ad8e6900520f141578ef70066013439080d71c122cac2a58b2881af05440e28edc817f011c06b80be882b070c0dd81c115920a2c58143e58bbe17a42bc857d039606a463a809d1a9d0b162bc857d051626a455e81ab08be0ab453340bf808e15dc2bd85d9017e179c1f24151838a06fc57d828b157d02fe04c8047058a054404380850b462cdc5998ae9017e10542268a58882b0b147888dc5029e2cdc2f386490aee15e44fa84c91cd2378c39541518e52054420a8b41168a1134530472b91d2135446646779e52238a20ac7290829054639582af0e56033c33b828b008e0b14394838f01323aa40a88a93151e2a0407e81bf134d054633b828b008e0b1439480991d52054416e8eaa82a3011c162838f013215f42bd8b410e6603f40578151002a00dc5214677808e0b14394838f01323aa431e85770af215f42bd86370d721c6439e8eab015e2a4c00a8037148619dc0a8821b040e2bc461a8c1e8e7b3b3c75587338132011c2bc8a7d09fa3cac22c88148e573d840234729817e011a142c65f05091c8e042807f14211c7e07e80ef14ed1c6607e870981f62bf20a8c0990cee054410d87510e321c0e0d887f5135119de7e58efe8b47021c77944fd95262cec53e84b11f7913ee31e864b0af215f477d44b196823bf4598448d959a40e457a447793a23b0c2d089c688bb17a42bb85d90afa06442408214870315e476b903f12710d5e46284d5117507661e2835a81532a8454a814f152e028452386490c96299406082a319f2385454f872f0edd02661ab8047013202a20d7c1d9190104ce1468ea68133011c31e85770af218dc7c8845d08ee02641d08381200d02667c880990bbe18f42f386490c9615dc31b8e69026604bc09b86f112b210140d7900b11b111de023845d08ee3e4431e85df0bce19242bb857b204a155437b88f1017e1af41ad8e69195611e424644779f2219242f38f570bb218dc36b80bf0c7a177c2f386490d7a026409b81330dee11dc24188f1091b101420144818afa15ec01b80150c92192c099812f0181090e12189e688ef18f43248579102a04cc23e445d81ae011a201c5770af227cc6ab89a5167e2d1c34e903f13f1026652186bd013228f21abc357008e3a6c1ce857907d632442bd85771e6e100c7c884158c7a18dc3598eaa88072cec1f78b3087970c7c47843b187d613f44c9439394360fc45114357808e035c023805d0bbe179c19d8356871b15dc2bd844d06b62cdc1e283dd1e9628721c1c63d0aee15e431b85630b720e0669d86b686ef0ab48104361860e1b4a1abc40911690d2e3688a9e81533e44054433b8aee39a2030c6490c7a11fc596806116790b1e2bb857b1da10b162bb857b073a0d5a14ccb43165a118c53c4219864223c20d7c8f10c7a19242bc8c910906267427d8992833f3a0c0cf845b08ba29ca0cfcb2b08c629da09cc5770af600e41ee8d6b1e65043e05b8e7e81af0e7474d40bf8aee15ec79b40a99d360e845578aa90c7a18dc0534061968a29e434e845f13a1017e01480c8809737cc02540478152017c54480471e42295202fc0d7146e02a410c852d00be15642ab846f15462c7c58e80bf1e25017e06b8a370152086429685790af62c940308aa300be0e8c08783eb07e2407a087c0791bca02fe39380be80bf017c03085670431018605482190ac6018206bc0a900be2c8c10c852d008e29544fa8a8901ae043c5388139164a156455180ef033e28641e5871e833f))) (q (ReplayFast.packedGroup 6 0x50206bc0790006030c51e804f1472000401980bf148615f42bb8207145a15fc31e85790c6e28bc2c780d70d6627ba06bc0bf0d3a290a069ca3d148618f42bb85790c6e1ae451980d18d4627ba061c0790006013c51c8001006602fc521857d0aee081c516857f00ea15e41d180c3145201cc517858f19ba3a4451982a112c9030e1d18099000201e4001804f14720ce401980bf148615f42bb8207145a15fc03a810719ba00b451981c9145e163c06187a3069e0f1421540c382ca006c00c87650eb61f640ce8f01058216a204cc0790006013c019857d0aee081c51685df0bce103c04c8471000615f40198577040e01e4516804f0132043c1f58a39000202fc521857f0bd2192c2bc80c306ee0c9c5178a3505fa0d9c2c787a512fe1d5c78083031ef5030e03c8003147a000401980bf148615f42bb8207145a15fc31e86370d7228cc35188e081330fac03c8a39000200cc05f8a430afe18f43248577145202641d18a3d08fe117c45f409980f228a40008033017e290c2bf80750aee15e404c8a3d1d5e117c4e2858f145e40dc0e4844f1d2200b40858a26813301e451480010066006403a8073145e0d9c2c787a90eca33746fa8a3280e740dc66e8e90808f005c00d8046809f000401980bf00f2000c521857d0aee081c516857f00ea03e41cb80c507f62904039853d009d01ce03c8003072e3ea451e8001089e3b7c513404f829a18f42ef86490aee28a423e8cdd1d2228cc81b8a2f054225740a183e11bed000e001801d87fa0312001c033000633e446980011d02192409e810f022e00dc65480a1029e02fc2be8577040e01e400b863d0af2120c039801d009e02645228a5f1492292c52b857f0b1e118c4e2404f809e29e204cc4510001007653e8ac9003a29845878b3108c609fc2c14073806600dc03a807304923d42001c037195200cc0a780bf0afa15dc10380750c7a192c04c80c300e6086c17f80d3018a034409f80031a3a2b1c8248ab881a3028400085e70c9215e45318a6714d229cc8178ed902ca0ce470b897f099203443af40c58af215ec79e40038002034c2bf803700ea030c03980331952053c31e86490c9615dc2bc8637046e04fc07189591a3a03e4478800314be292c0628a56800700dc31e807500e63474478864b0c6e19244ac80010afe32a4050814f0aee15e4001827f0fc22c345678b07018b26842c789d68007005c00c8577018a1cbc39a87450eb23c040be8a8315ba000c4d0811a81a700cc01b8075018601cc04c80bf0c7a29f458d813f1a3a41245a340c3806e32a40508033017e15f42bb82070c7a177c1f5840107fa030c06986f720922c6a069c57d006615dc10383eb08020ff4069814f000218f42ef85e90c9615e45418a8115160d9c0b2858f0f521bdc65d8a8712fe1d9447883211c2d034e038857d006615dc10380bf006e32a405083eb08020ff4061864b0c6e18f43248959029a177c2f486f7028a32ec47880e101a61ba458940d3806e32a40508033029e15f42bb820701a61ba456840d380020ce42bc858f06ce25fc3d280d115720c8418f891281a300042bb857902ca15fc382811913ad030e32586370c7a19244ac8033029e00042f485770af22b745638a91165e2d1c0b283390afe163c1b389d70f4a1c1465d811912f902fe1d29028813300cc01b8ca90afa15dc10380a11db202640a78017003601d400080bf00e60fac20083fd01862b7456a833908c6011e02380d48187192432580d101820284019801700ea030c75980d3033e0a847a381d51602118c57c40c38066006c39f87390f3e1d2c0618b2f0a62054a061c0d100020ce41b2836708c6067c5a383a3205102fe2be80330aee081c01b8ca90142192432580d101823b6404c814f0032086c06b8741017e1d945418a8101863d2206bc0a10066053c00b80751d66034c22c80f901ae0a8c1508b1315ea3c2c0ea810b19be2c5a06bc0a115a22b5414f8f0b159a2b640ea8f46817f00cc10d8037191e053c2be8577040e00643a0873b0e721d943a3874b017e030c5688acf05ce054c267811c818715f42bb8207003201d415182a115722bd40b281d5201e042c0cd802d16360e5c2c78b12817f1e6c3b280c3017e2ae47a48ad081872b3c7a48ab6817f0b9c19240998066053c00b801900ea2b1456d8165009e01cc10d8b1905461d8c069404f81a2005c00d800107d610041fe8299165a035419c80478e7e1e7c1b24033810a021c823872315d200dc0198ed915d900ce04290470e46021c5748033006e32a40508017000211445268e81150a011c1f5840107fa2bbc5738531095e118c28380d4808f02140438ae90002112c57583a30e46411c03a8033006e32a4050804715de155c21740478a62054c3a587391d66116423180f915cd00ce535810f0c9618dc31e8649027e256401b8ca9207a030c000834708a224ac57683d90aba05d46e9401d9526290c09e8b468003011c7c880470aee15ec79b8001006600745a0804f03722b6409c9020803b011c05f85770af63b4400e404d8aee15f429d820713510076019804d0372035c0008047017e3a5404c815115ae152c00e415181ae00cc02681bf000206c40e181d900320ddc0a841d98bd215dc2ec857d15663f0c74341518af215f40d4821b20420a6c0a78139149228345338a2d1aea) (q (ReplayFast.packedGroup 6 0x20c57480771476053c6f180a5800e020c0408ae900ee28ec0a78ad714ea15e457d8e91054221f203cc57f12c901be0178075074601bc2174073826e120a037c073000e020403b8a31003a01bc08883a3005e18f432484010906128a039c06f022200bc003807700ea000431e85770bb215e431b80bf00e600745148a43065a3a445199037145e0a847a281cf145a15fc4ae832b0d6a1b6422b4073865a01cc05f8e91206e02945218a390b1e28ba039c0bf074601cc19680a500f1030e00083470afe3e8c74582a114cd029605f83a30c7a192431b8ce70d6a383424184011c1501e674880010aee15e45148a43145e28cc15089650afe339c0e78a2c80df0e8c003808100ee000c03a8a2b1532007405f814f152e0e4466e8aaf14ca18f42bc863715363a4435a82a10d3e25aa017c007010201dc041800300020d1c2f385d90af201bc01780790ac603e42ae855714ca28ac54c8aa515562ab405f814f08c60f341c883e7130901e604180030c7a177c553855916721bdc47886e9162900be00083470bce176403c83e3005d01e631e86490ac6155c515801d090500be2498495000218f42ef85770bb218dc5538ae90ab2157c2c986f70dae2cec01788f080df001c041800300020d1c31e85e70c9215dc2ec85790af618dc037847f08fa144c28888f1018a0dd46ef83e3154e2cec2aa86d70b6a00ba037c007010201dc001800100de01e406180d3014a29942b0844b14f1034e0008579155228f4575855b0ac202fc0a7819f167a37841e68984818700041a3863d0bbe179c2ec83e7083613942b0855309be2a6437b80bf11e21af420140a5810201dc00180010aee15e40528a2b15322a9405f814f08be0e444c2834d13890296000863d0bbe156c2b086f711e2112c5a186e9163101e60378007010201dc0418003154e29d45948a3b15d22ccc0a7845f15ae3bb458a82a310ed01be0038083000603e40b08aa6809f158c027402f932a27ca003c0071436000c505802f08de04dc501807d143a013e07c8033872e3aba017ca230c7a177c8258a16800f281c31e864906be001c50280a3005e13c4241803308c613c4000833906be000c505863d0bbe19243258637008e0e4c501812f006f1bdc4ac83b111e100ce2318a050146000419c800314160d1c02383ed143a158c80c402f8006282c511802f026e280a017c007140e00bc0018a0b00f628445028017065628542c1827104fe37bc506402f80fa287451180031416156c22c845f143e044415b4007940e000c5058109000e1164231845f1446287c2ac802f140601f415b8a1c800f000419c8a07000e287403e8a0313ea2824055803314460fb4023403380fa280c017c003026e282a003c0031416000419c8a07002e006c0038a0300f6284405f8a25005e288c0988a090156035439f879f06d2163c5079037065a3a42017ca0306be18f42ef85e70c9213c41f88483081e268a003c0031416000419c835f140e18f42ef86490c9618dc4fa8a090156011c1f581371446120c4ac80070ac20ec437b88f0800f00041a385e70bb20f9c5108f1d0896287a001c01b000201fc03c803300063b4c50180bf029e2894507801d14360ce42c78007140e00dc50480ab005e013c1b4840d1d65013e00e8a1b08b2118c22f8a23143e155c1d18e26805f000c03f8007140e006c7698079140600cc0a78a0f017e289400e8a1b0b1e000419c80750c9615e431b8a05005e117c50f83a319ba416c50982951d22283413e82a1124500de000801d14360ce44fa813d140a288c231802f9e7e267a003c07f000601e45018cc5000601fc01980791406053c5078ed3017e289400e8a1b0b1e17a432585791412001c50a82fd12fe0b9c50b4007800e08dc001807f006601e4501814f141e3b4c05f8a25003a286c2c78001040a28342bf863d0bbe17a432585770af2285c65d897f027e01b437b82191239001e03f8003141200cc03c8a03029e283c76980bf144a007450d858f000218f42ef85e90c9615dc2bc8037040a28342bf80071952285c65d897f027e038437b83cb12c9001e001807f006601e4501814f141e28340b280011da602fc5128a05014a007450d858f0672006c01780070e0e1eac3a4813f06ce0da408d84ff144500de504814f141e02fc51285e90c96285417e8037142e15e4173897f0b1e01bc0628a1a806f053c50780bf144a15e450b82e712fe32a42c780e301f2286a001c033010e005c00085770af215f410380030b461f8455f8037029e2c246548ad70142013c2bf8b3b01a6042c54680d7046e030c52c8b150e6e09fc3c68c8d132e04fc57d87750a6d042e2be8577040e2afc7408a591dd607c47a840d7810e000c53a80330b46053c56b87e1161218f42f4864b151a0bf458a82bb05460b9c43840d3810e000c2be80330aee081c55f85a3029e2b5c01b8ca901421f8400b87550eb21cd40618a7501322c52061c0c31611013e043857d006615dc1038003157e168c0a78ad7006e32a405087e11612005c58a804f0eaa1d6439a809914ea030e11b876f14b1026600b82a31c29013e0b2801902f607c45aa40038afa00cc2bb820700f2000431e8637017e000c5218a2d0afe013c51c8099018628f406b903702160ddc35c8a3301a61a8c4d9836301ce2722085ca3d029a00042278a271d02) (ReplayFast.packedGroup 6 0x1c532800500ea179c324801b002e013c2ad85610ac600cc0cf84c306ae29e200bc007000a000c532801714fa00041a3863d0bce176431b8a7500fa28a479383df0abe029c53b401b80020d1c2f385d90c6e371475f805b09ca0f7a00bc003000e29940028001068e18f42ef85e70bb2015453a807d14523c9c1ef855514f61bdc47886e914dd001e2f386490bb218dc00b8007008e006c027855b1d7e15842b184c3033e012402ac3a50705012631b86490c7a1adc23f835700c1007636b8e5480370014003801d1f020f647888049003601d402a85df07b601ce2ec86370dae2322024c005000e00747c083d900ea01540048f551e22011c00b80010aee15f410380bf1d2240dc02480331c3203e403c80d315fe11445274049817e18f431b83a30d6a10bc0a585251e45007600b80990222001c1d180491b8a011c31e86491caa12ac2518d0d003600740394099809237140238007002e001431e864b0aee15f431b803301f2026472a8b3d014a081c05f82910d723af406b40a5802e37140248e550132011c003800500ea006c2ec85e90422192c31b80a505261172052cf2702123b6c0c284fb205a10645654099809200046e280170132232459e844f14ba042418980ce813319242f38f568093371400382470009011e0038017000a01246e280470ac2091a023c017000a01246e285e90bb20ca41968211051612040234049800e00147c083d902f200140038f8107b23c4400b832d008f395400dcaed00f628fa003c017000a001c00d8481008d00be31e85df0dee23c4000834714a61ba47608b3e8037001c32586370afa00142bb801b040e0a5400b8579065612045798d0d0b720e04521807d1675006e0038017000a12040174007802e001403a864b0c6e006c003800900aa3af47238005002e006c00380b100ea002402a8dc50bb2179c000834700ae0f7c31e85770af215f431b8207005e01242af86b700df16e466540498c7a1924325863709d204dc4ac40078212192c2bb857d0c6e001c065802f040e0cac148401b802e001400d8007008f0cb4017cee1146201f4574401b8516005c00280750bd20024194832d18d5005e00280030c92192c2bb857d00de29fc0558017154e01f40448a2b1532053c0038f11040e1f8406081f1005e3a347488fb71d26216200bc00300de006c367800500ea192432580470012030402b80551db22aac04c8a9900f628ac05480a5074a06bc00b821b1596106c26d88d8802f000c002801b00de29fc05580470c92192c0608075001201543678099153201ec51580a9152a02940618a9702ca007455281f1002e2a6c74980491c2a1d943aa874113823df41388ddd155102960018001068e3ad405240c3874a073464084fa8153002476c8aab041a0d2a052c003000a19242f380091db2132455586cf0aee19da04cc6490bce002476c84c9155600041a385770afa081c05f8eb50ced011e023800480df001473f80010006001404c8aa711a601bc5554099800a000c00b85770afa029200dc0050006005c2bb857d0036026455380a580fa02245158a99000e27d410380a88133001400d80030002234c5558e7f00df02c42288a468037001400d8047800e050201bc3fb0189006e00d8003000a01d400083470c9217a432585d90012030402a8ed91b8a2aac03780471bba0e8c01b8eb520521fca023c047000101be00180091db22aac03a805500023b6c7a3804788962aa201bc57711c5006e0018a7f01560014324864b0aee15f4553807d011228ac54c814f000e3c4410387e1018207c46e2801b005f000c54a814f152e09c44e0875501322a8200dce8d1d223a4c7db8926800f15f42bd8d98800b001c040802f00de029401980f9000a2b9c535808115d6117c000833900ee28c40018a990c7a177c324864b0c6e006c4fa8a85015604dc023803715dd006e040800100330d1c49540058006030c002829b206e0cb45328a9705462a82002c0c3000e01dc0018005029e0cb451540058186029405f806f006603e400180170036006400080d1065a2aa454b8391154a0ce422f83691e821ea40028f0681a3030c001832d14c9030e05280bf00de00cc07c802f000e01dc001863d0af218dc74886b9206e030c08580d114ee29f4536902f0201042e31e86370d722a6c2bc8aa9155e0e44080c6a312d5034674890370c7a02fc31b86b9006603e42bc8ead12d6255c6f0845f033e04dc51c40c39d2240dc31e80bf0c6e1ae401980f90216030c7ee8ead13ce0344150829f15a103466e285770af2115c53e40c38c7a18dc35c85770af2034c53b8a7d205e030c06840d38c7a18dc35c810101a5042e74890370919040600083470aee0a8456a8adf1f46117c35189c8806718f4324803308fd035e0008577203a113c2458a611d8e15fc4e440d395fa0a8456c4079800218dc31e86b90aee15e480e80d31bc201e45a040d38002113c2458ec712ad0296037802f000e020403b808300062a9c53a8a3b15d2053c56b832d15f63a441508afb166618f42ec86370656066435b86d911e21a846c0897080df001c0408083000601bc5538ae9065a18f431b80d30732001c041806f01022ba403b8a3b029e2b5c53a857715f63a4415090291676029435a869f0201034e003808300de000c553808115d20cb481580070102))))) (q (q (q (ReplayFast.packedGroup 6 0xb5429c851f08f901de11382e50b16135c01283a30732161403b84bd08fa03b429c81f397a607d45ac4077844e0b942c584d70b3601dc265847d025e07cc076c53917ed01de25f813703e62d5c5cb8be116f22da45d2839b00ee0a8c076823a86fb198c36c85d71cba0cbc16a822105c20b7c199816b19ea035c0a885db0a6200942c2837d0442198c36c85d71cba0b9419782d50b1614c401280d7044e05ac67a81510db63d6425e8dfb08fa14d429c8c1086fb0df41138ebd0b36121c09b812f0995121e172858b09ae07cc5e28b57172e2f845fc8b7916d201dc05180f303660a8c2438d288b3704d409684ca8a630cbc199815d18bd08863318cf50a6107ce0f98221122a2e3c0fa8b50844f0b9411341f383e62d9c0fa8b4a89ef01c4739447d85ca135c5ad822789ee11f442c416b98c2035c0b5819305be089a0b5cc6101ae0b741978331039e0634007816b1c320a4a2cac5950b360d8c4a8831f1385166e4a6831f136116564af831f13c9164e240898288bb1a2c16a845c89ef0c0c26bc4d709ed162e2c5897b12c60c7448d458b8b16245c19189448b170c8418f89108b0b06b463a86870b623a242cb45838252139a2a5c6870cc617fc22f85af05aa166a29dc16b0b1914de2fb8d348a4f1a1c29345338cc61fba298c4e70db5149e2d789348a27035c48140a784b23fa4718859f0f2a1e4c35d8c8b0ef20af405345078aa2147c27340118022004c13744fd8c261bb448f842f0cfa254a27dc57f071616b227bc8ff063a23f226bc321063e23e216dcedf05b509f65e78c0104fa2dfa16dce0718fa0b6a25ac5150ac912be1b487d089571a2424a83ed0d6d1196341819706c6119430742cf84020b3c35a44918a42395a16dc25d059e03da136c18d05b6243a090c26d02420be2246c6111ff1072e0e581a688bb117419741cb8396073435a43cf886e0eb41a6884b1c6e122c3f385330f620f3a245c34d1a36212a117c8e502ee08bc4cd44819ae623c223fc4e10f690e860148d6884ef0c740a7427584ea09cc13b8b8284eb2ddc13a8bd681c30694070435987420d041ac447d8d360c7c191890c82fb03cc24887c702f90d6e1ad8c38823702ac08d42698aee199432741d983b213dc7fd41e78cc631320d7c1af1aa6302a070c61b1f160db4038823d03d6079c134801501c23732238c3211ba10ba633e81d90e1a13dc36084cf086e12d42e685cf0dda37a441441d98df623bc0ec86fd11da198c36d830f1126076437e88ed0cc61b6c6aa860705d1117e34385af0cca1ad222ec663194a1adc1218330889b2d7c0fc8bd885d31e5c18a88431c6221a20ecc1d90a5a12b4174843d09d10ba63cb84ad089a0ba412c8457862a21a2174c30105d2077c18b8842889b14b4274443d861e224a0ecc4ad0a5a13a42968c4b03b110be3068816883315bc13f82751f5e1612206c30f18811006034815d02910ff620283a50175068e34a861b17aa0dc407381a30c4a344424143b5876a0d121f8c6850d6d057e04b842a82b7056c0af802c87df025412943ed82c2145c69e8569083e317a1f5c68b05aa1adc31d86bb02c233cc06d80450ad107de19181f687c3187c66943dd8d1239321ebc5090ac90e4e32086b683ef065c1c941f383ee07cc5a443b183ee07cc5a9439b97ee2fd41f78b688727183c3f5891e871f188430c81a8871b36ec3e043838746335a1c0c68f0a4d0dae35f85c48587080416143698d8618a2061c5fb0185053e12c814e86cf19ec40043658cb6328a1b0c6590b550a162fb828483f70c0c0fd42818cb60a021afc5fb06c10d6e28d8cbc869f0c743c7422f8bea3eb202ac22f00a90d2e34789d2867709742f64339887a0daa192c2011acd0bfe1008d6285cf08047b842c7840238ca148c20105210a5e10082968527080414942c58cba3f12161c25d19090b061008c48857719e416142998d863eca14ac65f0dc9091e4ca800084870e9c0eb8ce6846f07041eb4227839e0cba10cc30910dd08362e985d10d8610dc31489dc83b31bf436c866311d906be3fd8e390fc503de100829480c703dc03f80631911067647988a709ae23420cdc387010e03ec3894199856236cc15a4017821a005a0c2c00d002204aa0bec0f301a905ee0168cdd03ae1ad20bac09d008a337435a41658c3a3da42c58e630679054e60c8b5d0792305a0a8cdd71f3e0cca0a7c65b060a1e9a0a6ce3102ee40d209fc1e1044d04e632f8daa823b0ebc64f8fea82170c8440441018cc61b6206bc6631b8d034e12b80a481a3135432c85f91a5a1fea065c20105ba1ad2062c43702a9030e18f830719a102ce6c289d5186502c633e8c5881530d340bb8bdc814f3a1461940a58ade33b2025c5510ded00c60188077009635d204cc17709a60d345ee407d86ea120a03cc34d186501d624a8db880ab023c3ce4049839a0e6c2ca401d82c2128a00bcddd040202ca003c1c905610016001800714ca001400b801d14523c9c7888dc5009229ac0448a7507b2395453c40498c7a15dc2bc863703ae0cb47878f78803b001c03e807b14ea02fc5354017802e000c0038a65000a007453a807d011228a45358f111b8a29f431e85770af218dc19686b5008f115c121401d802e000c0038a65000a00741ec8dd71b8a13ba00ec00714f2000c532801b8bb218dc00e40178006) (q (ReplayFast.packedGroup 6 0x36e416a8cef093616dc0c6420d841a3dbc46c420d8cc63464007830f0332233c4498fef11e2083443f831f05d108360078fef11e20c3c44982270cc636e416a8cef01ce083424c849b056222d40e686131fd60ebc0c6870d08be175446f420d8a4a198c6dc82d519de039c24c849b056210040ecc1cd0059066622b800e831b00b40ae868901ce33cc125819880db00442c483550a75003e06b884300da3754007820d0cc633d4452822f1125029621a80b0801f198c67a88a509021b0429982e51baa15bc052800f00da0634434865f02ee21fc6b882570cfa212c3ef87e7104a1c743d8842f086a172447388c106b622d20c6c6630db636dc052414d81f608da052c8cf031a198c36c85dd05f602940ec86630db2175c6308e5d11c902960ec82270d86083403686630db217c411082591c6205343c9866f0d0a1a240528439118d0886113820d02ee076411086630db2175c71b84f11a4222620ecc227112601b41068e310f2e1c343ca81df04b2088433186d90be2176c2eb86db099a318467a81d9045a08bc3fd823b8a06140445884ab117d08be7188795191601e2116cc8b0dc20eb433084370ff63fdc15d850100f213c44dd89af13be370c1b883fc844f035c421420d801e21a20c6c00f0cc61b6c2668c6119ea045c0c68485041a24b443089370cba1ee425d420d8cc61b6c67a84e70442198c36c85d7041a13c469086db031a318424280d7022e133424a82270cc212ec21b87d10f76114c1a688e50a0222fa113c8bb119620fc330843502ee122a110c66319ea2292106c663031a121467a8c61114a233c60588de83cf09640a6c303029906be6a8812a831b08840c68c61001e035c3318cf5022e01b411781e70902146428a820d035d079e11786630db60634278800f1b72035c08b806d099a318437081e70a2a08b40d78613044d079e33186db031a318400780d7022e01b40f3864110861acc2cf88cf09e2133425b87df11be1e14434422f8a2e0632113cda70e1a20b41b386ed034319f443b418d8cc606840c686db19ea0fb427341f38842107c01641a18cc6318400780d7031a0b7c0c98c7300da33d471581a1170e30345ec844d03e506863318cf501ae088436c85d71a42318400786db022e01b40d082270ad108b6458885f1076029c44442278bba396c1168cf10d66190417b81af03f20836437822f109107e62808503115906be46a88bb10c220fc457862f111906860b08220814f0c0c053418d8cc633d436d84e7031a1554198418d8cc61b6c35d818d074a33d471d84e6831b318435d86630d6e1a1c64c832e80bf104c45a400f85ba198c36c85d918c21b6c06b86c702d60684149818d1b2a1aec31581d30b7a003c02f41a18c8209843158ca4831b05ac7828017021a003c344818d04da00ac2af84a282d70b74643828f002e362a036c6630db21764363816b00da0b74643828f002e1ada0a8c32310a101b633186d90bae397447886630db2177436d8cf500da139c7e9845d10fe0c7c449406d82c2068433186db09c21b642eb8e5d0bba13346308cf500da22842b7885d10e622ac44e8257063e1b8c3748369110e1f443d782fa80db07e40d086630db6138406b86d90bae39742ee8dd500da054424082f70dd219040d7886082a320cc0a8885a80db37540fc81a10cc61b6c27086d90bae39742f884cd01ae01b411383ad04761ba410682731c6d08ee44c81511091083621b86c30cba15bc37186e70dd20832113c8d5111a0c7c43c406d9baa0d340fc833105be068433186db09c2400c036816b19ea035c36c85f10bba318424082f70d821b8c3748641187a06bc43c83230cba20fc4278177049a2dcc4d68419088e2f6a0fcc8690342198c36d84e119ea035c36c85d71cba17c426681f9044e095c32f856f06620af411d834d067e212441f86c10dc61b9c3748437075a08361068e3c867f04e43f28c328477197c2b788391156227409c86c10dc610dc6bb4227906a21e4442887302ee1ba471b41f98342318443d833105c2095c33186db09c201b436c85d71cba17c42668c6119ea239445088cb0dc61ba419183ad086e198410688510576092c6a488dc83e709fc41941a18cc61b6c6dc855f18b90546181886f063e216209bc1f9025f15fc4854071804a00ac129406d8cc61b642eb8e5d0bba33d436d832f06660b5403680711cb615846fd839b084e0e8c27b86b30c820bdc076c077130501c633186d90bae0cbc19982d500e204bc7398cf502c201b472e86db0b26160c03b407180da05ac3318cf501ae1b642ee82fb02a2175c72e890111320ccc0b085dd05f60cbc16a86e900ee39cc27b813700e22d6c1d88bfe80ef2464191894680e325d44bc406d8666058406b82830cc61b6403b8e73065e0ccc03885d70bba08d4110806d0bb604bc09b85cb0342329c265844106f6318467a833f084e0b540b580d702a239740768227047607cc6078513069a242a11dc16b0cc633d406b81510a722d6c42142278b2a24245e840ed97f62fd4076859480ef0ccc33186db04423af4172832f05aa0b8416f816b19ea035c0a886d90bae39742ed858b044e0df403b84a3073608ec076850708f908ee06b86630db2175c72e832f05aa089c26b816b19ea054411d81f28737396c218423b8cc633d406b815102d61b642eb8e5d065e) (ReplayFast.packedGroup 6 0x54c5e641f582a607d20d8c57d0c9d054e0d88e6f02a507d60de81c5178d079e1c389a683971a2c167408b811600b20dccbab16c62daa0d7c1af0dd906de03d8b6483370024074412f83ea04ba0ccc0b701d10656398819a831b279c6b68970830b180c3328c4682af17642f383e282a7054c0ab81c3036a2faa0abc15317be06e45f94153836e07140e08be2829709ec13f8bc8824f35fc00a4115984e0ae46a58013196d02f612f80bd1125037606e8114817b190405e8c6304ba214418e887e817b0f2c05e40d785ba0cc205ec25d10fd02c621c8d391f9d029e24a8cae814b13547ec8c971a55027e1ce8e108107179c2ef8408805f04442514011804e405a007c011001e1a146a086630d6e319401780d71cba1bcc2eb8d550aa2314c251802702223e1a03ac49d093e092c682406d89c23512007c00f08ae01d4330806d04b21b140418011005e003c18a80d70cc621fc47888c111be36e467784350cf617fc6a2845f090a167c26688e70ae21e843d687ed0f7e202c2298195068e37ac1338fd680eb198403682590d8a020c017800f0602035c331856f10fe23c442188c10d1617dc69a843500e9020e007830f1126003c22b802f118223c434180d7001e0c04008830f062a35e421a8661063e3eec3f48829123e020c4738571085e02c4278850103b6077c0f08907120a23ec1de812681071a0c3308435063e171c343845f10860c7c33181e711bd0046017800f062a0c0406b82bd05aa004436a806d013e21fc22b866111e2210c46081df086a02c42b7857111be020c473409f98ca336443f88e7069e2142046c6851ea5020e33185af0a4e3534623861b1a9501ae28087fa8023003c16a82bd005e0c54187830101ae198c36b8d450bae17c43028e5d002210cc31f806b030a029c44c885b111620dc43888910d8219840bb82570cf615bc38e877680eb19ec38e406b801e0c5406b8d450512198c36b86050022263c31f85f106520c9c18786cf11be01ac1a68bb300ea151c60b407597fa2ecc0428b8501ea1a640ab87530ff21c02035c0bd110d004600786630dae0c5406b8d450c0a176416a82e1005e0c3c363808d1fda1aac327807500b2004425188d90746029445284d902a5004600780d70cc61b5c302830f062a0b5436385d9011a1aac327801105be351435885d71cba17c42ee85db06520c9c170802f093a01ac04f8235014a21440418973114202f642e81e71071020e3278699017a03a40a5855719be130c04181408297159c278850f029502f634c8e1f017a13240a08cdf0ace13c40a5c84303ba27ac47888df07a2233a052c00f0cc61b5c302830f05aa175c72e8221030901d6005807480d7175c2cc859702de31d41b981cb00d639ca04fc16f0355023600786630dae17646a28329064e0b5417082df057a00bc18a830f01ae1b1c052859f0d52193c12a8011044e023404f81991081027e33186d70c0a003c194820c811b00bc16f82e105aa003c19383290cc61b5c6a280a50d8e1764354864f061e0c5400882270296175c72e85dd045a02342de83a5031a08d40b79030811b035c007830f062a00bc16f82e105aa0c9c19486630dae175c72e80a50d521b1c2ec814b1a8a193c00882270c0a176c2d88c5f045e351c1b9808d0986132478183fb1c56027a046c083011908be0338e72845b1b1c33186d70bb2193c2ee85db0bae162c11a816f035609bc2d880bd005a132404642278bae15ac1d28d3b1c0207cc04883731ce6351a052c00f0cc61b5c2eb8e5d0c0a0c3c052822712e6266c16a831f1291089e0528221801e198c36b85d71cba351416a82bd062a0c3c18080d7014e089c42d40a790fe0c7c12d88e51092029c43740a58cc61acc343800f0dae175c72e8d4505aa0af40178315061e0c0406b822110d20294113c83710e2224412b80a7869a0cfa052c661014a029c42140a59216239443d88dd117e077c2b880a48443198c36b8605114908361538bb50a9a306a0c2c87311560c7c44340ed830a03b20c6c00f0cc61b5c2eb8e5d0c0a0ca416a830f041a221c0c6884c841b13640f74185830a0c8418e896e835f19f433c867b12a506661808457052a235a0c6c31d0642252a0c2c915063e215a0acc44300590236046814100d214aa08ac1590229020e05e81ae80ff01fc5a78087169901fe041807f16dd052e17086a91c4102360a5808d028901d6004826e805f066403a806d005e0834113800f0602198c153825903be198434488a511be17f40bb853710960f3c62887e7119e0bbc3d881170b9230e445a4075805e14b41068689001e0c5418780d70cc601d2036c43d001d00be007830f005e01b444740758aee17fc6a285870a960634273406d801e0c5418789290d12198c24a86b7057a003c678859f044e083403a834b065208b4330800f062a0c3c18080d70cc61b1c44c888d10e21b0421b82570cfa0a5444885ff0b0e152c036897f04d215c46ac86310b1a1df43ff402f841a089c344800f062a0c3c18080d70cc61b1c0ef88d900ea33c424a859f0d6e0af41948289069608b41108259052a12d426686d50a2a15a401783a5045e045c0c280bd02560bbc00587970b121c3446588e50476369a117c1470122317a116c4e107ad088600783151a5e218442c886f086e19f418f815507da217a0c6c66b00da))) (q (ReplayFast.packedGroup 6 0x640da864b0aee15f410382970bb2040422941b580022c2c2278a50803318f400c80859b163a9a00cc5d907f60e1c29685e90422410400c81b51e2202120dac527134e148200cc001036a00621c4c4db1f5606ec55a40f38e3e03ca07fc0ff0e122aa21c3c001070e0e2459945279dd23bc203fc00100063a8c03f452580022b642278a4a8a4300041a38ea487f718f46c5863d0c6e1adc746863d0c6e177c2b584cd0d6e15dc007904105aa3974813851f07f601da28fc001068e294a1c8c001068e15dc2bc8aab153e0e4475a86d113e1144e14486b48a0f0b746ee44fb9bc6153c1c844f783a631fa041cf270105139e16e8e8c899f0f8c26740ff81fe03f454d44db9f562b8226bcce51a7503ce55480f314c9133e00784ec899317a477c8c6a836b06ec0da8ab0897f278c4f344bd841605fa25dc4bb153603c453244bb81de03ec536447d8c7a177c37889e8871b0e344f4418d831a25b437f8960871b148c27443759ea2406c7aa4367975a0a845d442e3805200ac17142cf81ea3ac215ac37f07122caa04cc4a1013109de63b8374824f049c0928014845f3c9c167407784ee11f403b41e583ca357a066c0cd045e2e7c1508bec825739cc09542b18dfa3e9214ec8ed1f4a355c4bb40cd845e0a7c14e8b908043033c06680211e71079e0f383671739084e34480d88257078c095821281c7039c34b80e284f33594129412b9b5a324c11940e38b4a36244e580e3025509be2d8826e841b08345c5414b82962dc413c8b7a81b3033c0668ddd01b105be34882b1056a05bc1c644b78b1e27b2257c4af18d912d62918d9b1ad90fce1d78fcf01621f4c2a483f288c7118c37d86fd127d118e4a186ff128109de4ff85f3130627fc49e892104ee25ba226cdf7089a097c2b442a9832e0c8c306857104ae19ec25a88051e361dfc23182a881a71a0c06944b58c2a0c8c12b8d832019119e6d88e29090a119a255c00f11d9126e0968e52833305240cc814689330c4c61882e8891f0414710447d864211f21fbc9ad0d65089611283f6890f1b1412c86611bcd11f618f8914830b16bc0c28d4c85b708046ca8d4905d2127c618427b866209ec19a42c385aa38a416182da88bb095c376882b10523fd41b4444184b2195c36287d6830b352c0c242c386260b0a20fc68304b6201a1ddc3210776202220cc23b1fe5102e07a81be88130e9c2514401828e10240a44065992a01921ffc5e10bd6102a1fcccbb0635055e000834702ad062e0e8818a8133236404c86370bb21b7c1fc88c908810fe6091809882d305a446d42939dbe05120ffc8db1eca21020b4c8630612210204fc68b1ebd026646c841903de0ccc20083d10d8e39d429583f907fe02740b4800f1cea400433386dd0c0a027c04c4169839e07fc3bd8c7d04a605a47c740bd817a0a4a204c10505aa0662183c89311de0c1c421440183de100420c8cdb0a42109a200c41f066227a416e84530812100222ac2831125068633d81a0843323dc10c884888a721a447783051125113604b8df6888f0b5435d439d9b16190461f4345873a0e5c1a24441955610f62a68b3c886315bc36282591f5e30ca20fc129185907be21881ee8833106420f85350a7a2eea0dfc1bf09f510c62a185470a7e2eda20cc52f0831107e611854d177d106629f85471779102629f8547175d100660a854d17610ff626d84d913310fee2f4864b091d047e4768893023e21fa02fc05f114902661fd86fd115621bc46a8849013223921fdc3fb114e211443580a911c10f3600083cd078e28721fdc4cf09b226321f6c93b09a224ca1f3c00107160dfc59843df93c20d344c843dd966e153c555438f91e21bec1c743d7886e11521e8cdd911e10f3e12b81b687973fbc1cd43bb986e11c21d8c27710ad0e6e478838f0df623621c7c00f11dd0bbe2cc807c84071464101400785a2001a049c09305dd020e041815283eb12541ee41c7838e07d219cc3bb067105d61d1817480c31af4030437d8a4a16721b9c6c320290dae0a480b7002905361bf814c838717842f5840e80af3c7c408805682a7179c2ef840a8237054c0e14035806a046a1b3c29f053a2e521aac35506b707e4457850511750d5646388d509fe22e219fc57b0af2179c2ef8e3486072e045be827916e9031e06382b485df3ae470c42e985ba0cda172c8b709aa22ba167cdf702850aee1868c9c8573002467542039c821bd43208dc8834f0cc40ea8236818300044d3808706fe2ca2028c0510182080a0b6c16d034d080e30482030bdd0a9e1d386b4854713a470741b78cb20daa042c085036d0a561938d0c851f0704664427b98620c6a139c20b1f3d05ee047817a84df16cc016426d8bb2179c1ef42678bb2179c1f341279cc2048409340c18c9619240604261815e2a7212fc0250042129a11dc107033107d60b3838e838707d40e18bc3037e2fca018cb6100622db211bc11305c5020e2378082842f17642f4821680af3d6c02b422f973230041518be4845b03d466441b19cda37fc0d841f5838607d2113ceb51f8e242a107c001041e28445718af1026e2aca110c221180a2e841508bee844308845cd829d1725088614f82a317cd079e14f82a317d106e614f82a3174d03060608ca8810f021c0f34085810a06e2106c29d171106de0dc8089036d070e0e181bb0382) (q (ReplayFast.packedGroup 6 0x3a44148903702023ab40678021005207c40d984591a2a3aac2584133822200141c380190af215f474681011d562abc53e8f43059a399402641238bd2192c17e80190aee17642bc806f0b720a2c1088eab060e2c3a088c019000215dc2bc85b91d560982080c019200d022604480c182ae01da044c089051201be00c85770af201ba044c56900ee022408780c0811317a43258089040a082c19380f707f102261e285270ad20e1c29680190aee15e42dc88ed1d5a03041bb804d003f022400f87b7082e269c55340c18a2e145400c85790aee16e42bd837b1d5612c446040778ad2143c2764019803201dc09181110202030431e863702ea0cba091c3d50203006403b809b059101de080863d0c6e1adc0008347054e006419681230c7a18dc06085d90db2177c2f4864b05ba1bc417b8e87042201dc1e881fe80ef18f42ef80190de20b7474390410bd208d432582f705aa18dc35985d90db213342bb84c90012397c03b851e8247058400c40c18032030408883cb0246158c15b4123818204061e581010bb2355431e85df02460f8c46c41238bb23554000834704da00642ef85591a420cfc0994101803218f42ef855f09ad030631e863701821ada077c3fb0001030619480188073000455b857f161d00660808d0d0032141c16e8637003204040898001068e18f40b4803902ea09b201cc169020237bc09185d90c6e006436c86b1022618f40608f9f02ea00e409b86d1079a22a2060c169020237bc09185d90c6e006436c81d50d62044c10b80951e8a0f9c06083a307ca26e44d483911c2203bc002852d134d030600c810103aa044c0918def042e02547a281690bb218dc36c86b1208226a41c8814d0006044c7a2852d093a03044dc80ee82d3040400c81130c7a18dc0b4817b02ea04040ea8001068e179c2ec8e590bbe17a40ab825320823c4411e417b82d200643588123020237bc10b83d9036200041a385e70202176472c81d50032044c24e802c82d3048c2ec86370db213bc0808019022618f431b8495093a15440bd8400829b0f7c2bc84fb11cd04060918337003204041468001068e09b413380970746317a080c123066e0b7400c814d0aba044c1d184a3051a0f6435881230bd2176410a81b50aee083c08086370db2177c0b484e90dde0f420a6c1230032192c0a681f9052218f42bb85790c6e13dc35a41f985ba05360918337051a055c09185e90bb23a1c10880210bd217640918e870422006435886370db20af4146814d036315dc46f840b11b105362668123003200041a3863d0bbe15dc2ec84950c6a154402588cf067e23c4434884311de237c0fc827506c904de0008577168a2b1409b8a208267179c32484c31a120d545a14123852a048a077c0f501de2912091c2870bb235540a68133024623220a6c28715da15e42bd8019079638945968aab029a0e8c00083470c7a15dc31b828f168a1ad408983e503622b6c69f84b6851f00042bc857b1c4a2cb41bf80030d622bfc07d828e829b05342ec828700020d1c13681331aaa0b920a6c14d02660a1c5a28001068e18f42bb86370d6a0f740d88d3f13c10b961fe83de829b04cc00c83cb074e39f425141338c7a18dc25d8513003204cc2ef85571a420a1c2ec8d5509763c84667852d0af215ec1e58e250d620b940008aab15fe2cb40a68aec826704cc25d863d0c6e144a1c4cf0d133104ce044828700020d1c136801909763c84667852d0af215ec1e58e250bb21ac40998d55071234245558aff01f6030225dc019050e0f2c2ef84bb0aae348426742e58af23424395835708360d5467f82e4899f179c32484c300020a3420d83551686114452f44bb850e00041a382a784da0a36000857711be0d34452428780320f2c31e8637050e04341448f21019200241468c8f054e006400083470bce19242ec85510aba132c26743cb892a0f2a146c2870032377414682890712043476f84bb000a3c8431e863709b60a9e15384a289b715e42bd8e250c7a177c2f386490a5a15442ae804b067e132c060835515590f7e000857707bd0a1e1438d0d066a0a1e00c82870aba18f42ef84d791b2003c1f1c6f107a10a1e00c86b1036215dc2bc857b050e0f2c46c8e2508160f8c46e440b80020d1c75a8e9d0afe3a7a143c0190d62177c0d886990c7a12542a8804b067e23c414388c10a0a22d21f1d04109f50a1e0008aad168e297c56380030815006600c83d483ff00041a385e70bb20f8c44f81ff1fb506c600083470c7a192432185770c6e074414381b0825f2d142a08b40820300042bb8a15156e04bc58740198202006221ec43d155214fc555443d8a8e10f2040c0031532020450543fb8896114452d42b582f22622130cf4f168106d600083470bb215f40e88d9e8113000c55380891531006674c88d90c7a18dc00c86b6836700044d487130f921d5c5608ad91ef62d0200cc019020318f42bb85790c6e135c3594085856a000200cc63d0c6e006435b407f8a2a098200cc4e7003100e610b8001068e179c2ec83e30aee3f6c55b88a110ba05dc41c40198d7a14b400c85d907f604042b585690a4201fc00083470bce0f8c293863d0af215ec27685091e6a03040428001208214940d9901c80331af431e8085003200e42ec83fb0202192c14b84c91ea2359422981b480330fec2f4864b05fa) (ReplayFast.packedGroup 6 0x940028039003e000c0398019000a1284000834704da099c2ef85e70c92130c1ed851b00ad00e600f8003007200642bb8579097e136401940398006009400f80050032128478f8d7b00722abc0268b3b085230ec15a404d8a8a2362001c0051556000c012801f003200041a384a11e3e35ec22c8061005a0e8c136801f003215e42bb80051af600e45a284bf166e0004026821f069a104c1e488b101062882030c001000a00e45a2838b0af215f4075810d0226041c52e8aff14f2028c0e28d2905360a840d58ada809b00640008577114e0d34470403980323ec2019c21f0032229a012c005003e00642bc8577004a10f425f40258202001400f8aaf025e236200fc00502f204040128033009a001400083470bce17642bc857b00c232b413b85570bbe18f437b88f10032000432484510072043400f8f7e807300642bb857900722982030c5df0c7a155c37b806111e1008600c802080c30064000857700fe0082026c5df0066009431e85570dee00de01b88f0804b00142b3810100c60014000834704da00940308b3b078e0e22012c0330202018c0028001068e09b400c85e70a1a333c41788f104be01346fb8025079a087a031c0050ace00dc28c88f080c300642bb857913f6091c26e84d51315014e0028b43003215e42bb85b9168a2cf431e864908f22cb422d847680a300140008b3d089e2972025c0190af215dc2dc8001006e112c01c8b40806f00642bc85770b72001401c8b44806700142b2856b0a3200dc478804b1dbe00cc2878005003215dc2bc85b91d5601842588356809b3e34479401f9dbe120a002c005003e15f40268dc50aee17646da81910af2177c31e86f711ce006447685b911e2411437e903f12122b22026c0190bbe18f437b89e8803f176431b801f0db2013200fc01f0656007c10280050032040400083470aee01441938053048a03fc75689e711c23ad4001854d168206fc56040538032007c1938205020200047558aaf16762b245818e9f01f606f40434051803e040402884bd0c7a177c37888f10d82081400c856d1d5629845578a2515920c9c0318b0280a3001400c8101003e00047558051155e2cec5128e9f02ae0f2444f4051800233e410280191d560c9c5308aaf16762a4c5648b031e1206f40ca401f803e014400285d90c6e040436c80190c7a17647558053155e042458d83291b6a2c0c6ee8c551d5a29f4063829f1101014e00c8eab15e210540298245006e2d0404280fd0a9a01ba029c0191d563a7c46c40518bb218dc02680510db2371400c85770bb215e42be85b91d560ca46da81911d1e21a2028c04d022200646e2846f0aee17642bc857d0b723aac1f38a6115e22abc0018db503222b240dd822c809b001400c838c803f001400c847c800b007c2ec8637000a1b64029804c800b013400f8051017e154c2ae85610a5a081419380ff1d5a3b7c05f8019000215e400280331d2203e481b819f1352273c7e88de080a3007c02685610aba154c0288081003215e42bb85b90c7a14b400083470bb215f431b80531b8a063c6da80ff01b2064408d80f9044e02144d340538aba177c31e85530dee00642bc85770b7223c402984df08363dac20140538aba154c2ef85e70c923b7c2768033099603e44fa82af081e33ea028c5e90bb205fc028821105160cda028c17f012e0f641898c55045d013600f855d0bbe18f42a986f711e2012c272828c809700646ab85790aee16e400089fb04c100e66ab89fa804b055c00c8001167628941e480219aae266200fc01f02ae0a3200fc0210aa2157c00f8f210525007e01085d90c6e007c36c863d0bbe012c47880190c9615dc2be8025040e0a5c01c8af31aae24ea01cc0210c7a177c025801f004a15dc2be82070c960a5c00c8fe3012a15442f381d519ba08dc24983c30c7a15e401c8e7f1ea209244094039803218f4324864b0c6e25647558355168d009600f80210abe18f42ef804b0bb20cdc00c85790aee16e431b86d911e217a43258025036a0a5c01c845305fa32fc1ba40258042007c2af863d0bbe012c2ec8337022600642bc85770b7215442f4857d04223a1c0e882cd1cca014401280190af215dc2ef85b9009a07c400083471daa18f402588f10aa2157c2f384df00a600b47a2849307863b241ad8aad059e2bba012c10f003218f42ef86490af63c9c6fb844d02a600941774051803217a432582fd023d007e0108551003218f432485790af6007c0868edf1bba0c4c788821d02a6009403e825e803f17a4325801f040a09cc67c820b064e03dc27283f8803f00842af8335004204042ef863d0aa2157c00c86490bd215e42be857b003e3c440a982391f4e051c0878f55004a0bbc12f401f804204042ef863d009600646e2830d003e39fc14e81130bbe18f402588f10aa200642f385e90af20b4440982391e4e022c26f849307860d6c7558b46803f192c31b86490042154431e8959061a3714089810100020d1c76a85df009623c42af852d0032179c321829d09da0b441e2805100a63d140168377080a124c0268ec9003e0d6c07a8aac80ff0d344f9406f8006269a010c0210222063c0374039803215dc01c89f28043058406081110ad2008403f8c55059a01ba010c1111d0202241c3852d003218f432586430aee15e42be8637000a03cc09182070266)))) (q (q (ReplayFast.packedGroup 6 0xebc4028f1b1c7a1ecc11285c680bb003c47680590ae20154339884310fe0c5c33383191c0a372c63084cd10d213c430f88df04b222d425788cf0b4e147427188d911821c54452405980aa003c2ba88ec80ab35cc44940398072231c33a88f480a7145c17540498aa20022013ce67080e186c7124025804a00242a88e0511e2009462e83010012127424f8cf318621b3c24a82d5004e1544024803f04f6200c02a8147022e233c46088430a02029201fc2d50d1609747ae8e0705863b7c01f404985aa1a2c365881d002e0c6c12e8e07058600fe22f8182804f092c19a4025804a002424a8551099a366c01f802710fe23c44608851119e013433e8151086a1854280845d10d100fe40e8024804f127c24a8199093a01d40338c5e804b002424f849d092a13340128c311ca21b3c43f88f1060e009a012c009093e127424a84cd1ca2009424c86cf10fe23c444988c108a6276a012c6cf0049009e44989db11810096199833505ba0c6a00cc3630031008e33e8615064607f2004c0230012138446740238012008c2728fef0a3215a461287bd0a5233ec0cc803f18b6066c0a24023804a002427284e1099a23c4011811f114a10dc013803905360eb447688c111261954280806b0ca612243e888df18520f5c3e18c610bfe19a4802834706923634180831708ae32dc77780a30882058c39d81190e09011e0708114804f145402c400582ee0012012c00909ca13842668023114a38b41d68027062200a4072848100720c4413286c31a160c3c6e78e4906660cc469b811703b6075442882530c2a34f404e83550ad212e40128fb90fa500a62fe8842804f0eb424080531a160c3c188833306620754171901104a626e46618d37022e095401285691ab63e6a012c6c309e212e4386843713d608243d64023801e002200fc84500f22382004c03b0046007c3de8c250aa61a342668d9b1c823fbc66983e10c7e178c023809118b600fc7f98009099603a40148027020a170401240478aa613340cc81490052009c67d81050b82137c012c331004a0c040248047181213fc467404991022254429831d009100fe01f8c5a803f1ef461285530d1a327472883810406390417982f51e4a0494319863f18b60664014802719f60de42e081ad07a60ed47e4801f02e2365c15d8192809323cc4408fcd1129011e43a85751111009646188770aea222a011c8ef0092011c3b6802309da00ec2a984cd03ea0e5c012805d1f3633ca02ec02309da207c266803b0aa6009406f81f5072e1a2421082d700661aec0ec82b2804b368c0fa839700ae0174215815f1f36024440e8083010a229443f8453112619640a88024810b221443783b11131020e095831b1f2501760fa8397103e10ec21083bd1c963dd462f80b7104e2f0413d40238092011c478803b0aa61334276876d0d96230440e83eb112621fc4ed830108a60c1c1ce807f1b2a0ba401181891cf60112024c8ef0076154c20884cd0092106c212842300ba1db46c8821318be037435d8045066901763b684ad06aa0fac62f88f1006e22d40d0843710fe0fd40aa805d063e054419881471126364c1808117014a210a000c001091d02060008e2080870004021407f800205aa03ec0010555005e000801680ef00043e2407380020bfa037c001058d019600080b880c700043534061800217ba02dc0010c9d012625684ec807701dc01d804789be233a01dc047099a00ec02488f70eda10dc0538569118a225c33d8517116e0554190831f10aa220c62e8db1194233ca024c76d007613342b488f10a2a10dc32c84f11126230433d8517116a34040aa870d06420c7c411885110fe0d7c6798249108500ee01d876d11ee15a4266843709e21b0c28b8515116e23140268c6d0cf621b43e987d102aa322c02488830d163d9c16a88470d761adc2cf86650f0a238a024c86d0cc2095c069815108d2238c6c9816511d100ee3b680770cb215a427884cd00b61a2c132866d1ece317416a880306021aec35b833500aa19940248da906c21b4c40d87cd1b4e30bc08b83a9197617742f2803b19720d1c458885f016620ea02dc51509e201846be8d9300b6068443f88691086095c18481b680b7016c4424061886e133447881a110fe145c0a881551169016e463886f04321a0c1e7405981c63f0202bc5f91149014e338867d110101461858324809f13f421788b2809b0c2c06b404b9cc2049a023c5190ad1008e27386ba8017016c7cf8023001500e6338867b1185002e793805900b608cc0058064806f184c45a40338c760e4a012c5f90b7e1b4c4288f9d1169008632f8430803f0dac0a3401b89f2119200cc4ff0161001632e848a8007186449c4001800a000400d8002800300140808b45000205e400c85770af2011a000c01f0006001400083470c7a177c2ec863704da158c2ad8ebf0dee012c478401f803e000c0028019000218f42ef85e70c9215dc2bc80250ab2158c08084c30dee05e40ce88f100420f1c59d86f913f500960028179000a007c00185e71a1202d4077401f8006001400083470bce17642bc857b02022d14012801f04da32b42ad827700a5009600180050c7a177c2ac86f702f200da00fc001071614b40018005167a007c51080511c3202bc0508a7900660f2459b855b009e067c34e817c803f000c04980508007) (q (ReplayFast.packedGroup 6 0x157c01240a19a8a224c42181fb11bd00f605082210a8a00f2057c0af135613cc4d140af89f213d44de400188e639ac357800081533f9c47b40a7801215aa03ec3630cfe01f2052c7db0ef21e1434f813881471b1420f408b8aba022a04fc32f000e0cc203ec4f507e5014636082a880670c4c16d400780a2058403e8033013e381409a816100a201f4019809f065a001a04fc055031900ce028832d0066027c729887e813f01f409a8d9a80fb05841cd81610481001e003816e80a3014414d807d001e00bc08f407d82c202bc028c05102c20cb446c80a30212320c052405182c2014409888d900fa026e6cd80a280fb058446c807d005e0f42028c09f0536058419688d900a201f466c80550146366c04d81350a46319c72a84e90079028e6b6805511dd01f60b088d9053601f400782b111d901f60b080ae80a30cac19680511cc202a417d82f9189e3e142ee863b006601f436c8462813f0584195832d11b2029c04f80a919860be40a88033090227f447b409f865a0cac05e81610146027c09a805508a60332053c16111b20a6c195822b05f6027c66c805518ce31946b7409f8536027c05340a38536028c428831d112502a664e81311b49029e42881512075029634280a507e100ce019863b0c82029612186b48147058468f809f823e026e46c800f18ca0f4201ec1e7007901f60a5827c807b2fc40f38ba30542301a000c3990d621aac00082ad00fa0d0c01e409180122362045c5610011022625186ba80ef0b5403a83ea80cb1ad435b81d3093e056c61883368097048402540458d86047201dc0e719ed00be017803b0faa00540b08008807712040078d3311b100be00788ed09020014152402d8a2a019a015c51900cd00763488ffc802b125400a834b0ed9005600a87d5002a38b424a855f003900560158e3f11e2124c24b802d0076019424a802b005e0054022406598620c5c333855f0665011642888ed0ce2224c42188b5064201143da8d4510d2018e3b388de808b133427080c5119d00ee0158e3f092a047a016c02b1c7e00b2017c24b184e3dcc70e846b06de18ec32381eb00ed005628880148057125401588ec805b12543b6402b892a0d2c3b688930d8a239c33985710caa00ac72284e51c5e233c6a2866710d210dc46f884304b2390a015c8930aea21fc473867309261254452802b0f6a3514333886906ba16e446f884308aa09642d08285069a30742248020805715c42af84e1119e16047e08869022e09641b48fa0803b039418781a7066500561b880148027027c40182d50d1609947b386cd0026007419a81c901461aec7b68f77008a09a40d28e7a803b026c0818089088e0e8c2b1802e8027004c0ae809f002600740968dda803b200c04f8013020600b401581cd088e0f2c00e402d813e004c081880305aa1a2c132849b197607b42f281a904de022c2234013802633bc33282d5088e027c6df8803066a07247b38e63001e00b44d6809500760094477403b84ca159c09d8cbb1856384c7f680a6805b0b5400984470796200c19a81c9001e3d9c629825318ca02ba009c0a510060b5419a81c9013e0994366803b07960e9c03180650496130401685af0352004c222402d85aa0cd4052803b074e36fc366826500c6130440181c91ece3f940168e63001e02441ac88ef004a0fa4053cd0911be21a442180a9114900ee16a833510063d9c0e4800f007602c412980a71bb502c6366868b04ca0b547b68269001e3b1466c803b015f0f4446c40a78252236427481ee814b1a2c13280da8147041c1c140a1814206e41b340a1841a2e32043c1e51c25018627883ba80b71a0424640178c9a1914166801701ed00560518061085a041c6e18f890d26186c6e183a719660734030842d020e00b40d186ad0142110c20e8cdf187a02ec0e18339077e0194031805b002a09ac1be40619b8601841e58f8880c311b421f86391b8632cc30d81a308f601842028d5d0f9e176c65a81670b1a170a030c47b0c8a18e46e18cb30c36170c1d083b30c02103c0308231010d028e6e183a71966073424b81f302b1016e100826300b502861b88d4c812f19847ef403983c200e2049c4b305d9024678f83cb18a5022e7a28596805f0f2c0174089874a0762043c61b19660184658816c80d71a040354085910623dc46288b703ee23a201dc03b0ad5020e7b78d0f135a00ea035c611032e164202ec65900b9019e004856480bb0ebc26a83d6807319fc033401f84ba36c40e58d070811001668588df003e3d9c240840d1b9e045c72481db0faa13841878f6310a218542b78005113620f41b988ba800b0c3c72484811ec6214430a87d509c213340ed8dcf022e10343368f67001e229421a856f0bea0a644688861107e1224002401f80ba38b4685840d0902003c00f888110ee21cc43d8653103a21e200fcd0b13d61204360840d001e015401c8083118621ac45388e1086a095c2b780d30e3a1f443ef806b003e234427086668107003c02a80391182020c685840d0902219442e8653103a2182041c4811a16103412b87d5099a229424484350d820b1446f405d801e015408f40598cd2348a02accd911ce01546b9805900ba07c40ef84ab0ce621fc19d8e051b9636ec434845509e2182c30f88510cae096445a8fef1182019c7f888ce80cf0d8c2b886c50872) (ReplayFast.packedGroup 6 0x1e4c0b0809f19e60c04124810b10a100d62b7857100b6117c035402f8d160b54100831305ce36c424e80648043000c05988d90cf6001444980b102c221a40568cf3004a093c124825110a20184010401d8ade0072016c6cb062601fc0c08161004a02a2002c003014200140018161015e0b5462e80631b6201d401f4005800600b47d2802d0006212405c80350006221444981df005e058401280bd00aa00143c98fd50fba0edc3c0403580060282016c003014219ec449802d006a22d442180ab0a0a077c03b887f013620ac21a87c305aa027c233806281370b54282867b112611c44288075013e36c40314077863e18b464d4035800602ba016c079005a214401a850b1982224c6ab80ab1f2e276c03b887e806b00b442880ab119e00d466088a4806b1404068402d805a1854449832103c219ec36288430156233c2fd850108e220a43c8870b030e15cc01a80c4805b224c6ab8843005a3e5c20d809a805b196419080c3005a21fa04dc4cd00a500b62fd814f0fee21a408b82010136131a001c89300f200b43428c6310a2366c0018d9c805b01e405f8d6d11b1005600a802c81970b5404f40c78c4603b2062c62706bd02fe612834b07c239443de85190de60584033825f1fe608ec15c8474805702fc10180c5017e0f8434886850d1e031c28c8d97005605848088418818f031405f83e10d221a3c28c802b02c208ec3528334818b309405f40c180e200442548e7703dd02fe46c86851ada01e202ac02f0cb2015405ec88504b610d401786590ef202f40518fe10ade23ac47285af067a19940b986b5057a0a040658868817b00bc343868b11d6221412d8fe081630b34189809e813702c4169401982c2026c46c8485014214a466c852300f2230445a88e70032233a04dc8d9013602ca05dc2dd013d02a628783c0800b001405440b9800a3ffa059c00507a102160028084815f00143b640ad800a114a055c005060d029600282a2812700144644091800a262203ec00505b101ee0028d0880f30014477406f800a25b2036c005136d01ae00289f680c7001418d405b800a238a02cc00509d50156410835e808f02cc181403b8aca0e0c2b34039800a13b201ac5d30125007e0e78dfe803b10d432e80a28007000c00bc6cf07a1000e6b686850006005c6c5848519b200744b484b51fde14a44ad8955129e00662688018803b35b400b8cd90d0a032c2cf827111ce0c7412d86ff03c218446a187830ffa01ac0cb8d0301e2070416580ab0fe21e1c38787270e721d1411480d500f6379400d8034802f336400180170c2212d47f78529015e007c32d8259060a007418e895512b600e44a7401f924a24c4499801b125d007635f865b04b20c146e087950f261dac3f6801d12aa1da44ad401d84b218440f081970d020d3c09f8d831a06016c670822903820afc056807b08c20e146934017800625a449c831d096a3fbc2948dc113b227344da879709a21c347e740039ada1bec296803b000624f42c0801e800735b43678dcb096a16ec7f7860b002e24bc00183ed126601f449840179b961a2c0378d8b003a071c00b403b8076233c36784b507a100ee367803b116a16ec1e8403b8d9e13d41e88cd900763fbc460403b860a185c12c865b0072239a01bc25f014d00be02a88f6803319fc00c402b82c200aa014c301090d00864d68564801f02e42744005804218140028db510d10016010800510a212ac02a86e1001e00a418b802f0642018c02c82408053008402a86e1001e3104120402180422292002c4ab00aa0a9402a84ab000a008401484e5114900a6014802f805e224a014c6671a8a12ac434802100aa229446f8843050633046f885f7006e22d446783af0175008602a86e1001e090401480210cd2237c1a685f50ade0804434863b0c7201543608cfd09c200dc45a86670756210c61987df0e22077c0ee88931ce22142014c0210cd2237c2fa856f09560804434865100aa19c4360802f119e01e444983ad086e134c18b860704b21e8468b82f103c62142010c0211a160084014806d017100a62558055054a00842558055001e31848028dc7060200a44288893119e0084802886904b2351426680550dc2371c29685ff0d82003c0b08091002a23042808439198e1f4408f8097008e239a014c8691126086c33886e104b20eec418811f119e1e642818501022e22d401d88c08043008401780291b8e015401b88b511be224c46788430a060eac7fd85d4805302e4017805500421b04255847f1b8e21a40148455108600dc45a88df1126077c1d5856f04b2029205dc1df04b215bc36080a5814a1c6a010c05509560084002c315000a027a010c0550956008415240b989560a9402a40219b8e008203cc07910850086255886900aa19c446f8843069a01e467e802f08660084449407980aa00bc4678079112502de00380710022129c004405580aa23c201dc0b5007501e62b7834d075a17d40ef84370d8a01e40bb80210fbe38dc375871080bf017c46c40b582c23fbc46c838f02c23fbc12040a191b20e3c12040058d3200143708e2d059a047a002c0b7047e21a463080b5057a0a942968c4111be22940028015012200bc33380a0800b230400286531126233c0fd84e10cce210a05bc0b50665018e0318842816b058415240b397722f2c13f8c028163))) (q (ReplayFast.packedGroup 5 0x24c4348019010e0bdc00f804719ba07ba00cc09519aa383c4064011999a3d6a005c0030012402405f88d90a5201e445a842700be02444678c1309ea3084008821b0492330c2628f63001604f443483090061004645a84f5017e109c02f8b35183201e402b88510c2e011411183f48007000c004c007001200540504009813e07540038001001200446de82510c76190405080af18be343c1d283f680230284000804b001a2d54008809f03aa0024010887f0242398400380af05c20b7401d80e910d2062c278851704ae008c4288253011e02740a080a7022e121479886ab00320ee4707839511e2165c0a88085009e20ac4738fe11181006643f825700fa233c03c88b500f6369c00c843900ba361c32d83610fa21a0c403827f1585008e17081d5000e093469b824b1a1e26b431d8641074a1aca010c0071ec63e5400982530132027401b40098022003c0048f631f2a004c05b4009800e004400780091e62044c04580490072048473081d501d206640a2808f073e020c11b8d611b420b02008c121000e315c2488fd3025201040f484a502820044074401b82423aec06484c51ac2004200cc987118e22ec0118876800b02fc00d801301960b5400280190669006e04680211fde1a14378861f18c6336446788b511822144473801b10fd00866ce8d9a803b0d1473b4019816a0002002c0a11fde0c9c00e801918ca01c4008808903ae33642de866507de14a473b8e5d000a148c0528059000223643428c650d92001c0098c67010200f443f401d800a148c7f780190a52001c001802b11b2318c00780c0800b001c0508e4f1a3e381479280190d4a0014008808f1a4900661868000800b3fbc702801103310006460800311e200140018459112619ec01080af0166236400e80c7003201bc0b086230a2e2144033849d093e30c424c843510d20094357866105be317c35580511e2e110c034806b1e5e0ffc000836d0286186c0138042804b00d401483368033000c0108005003a031c05988d9015e1164449887f005a00646d7802f02c20092017c41b1a622292012c003015e02cc46c802500a6007200cc03300323652016c893004221fc12d88e7005a3f84415402d800a224c00180af0166236400e8021018e21fc473802f10d2183422c81af0a0200b4467402f84b63f843c98dc10c46214200ec003015e00840028893005e21a400e8daf0cb621fc45a8077063e247c2e8882b086a028a00ec25908b21b14037806d063e247c415809700d6061400e805a805f000c0578005062602ea010c003015e19ec002800311261b1416a80b311b200bc4348259004210d43308035100e) (q (ReplayFast.packedGroup 2 0x2fc03c881d000e004c026801510fe21a446788f11182068412b8501036e0c040018332800f02fc0574003801202fc0019009001e000c090804b1cc2002429480bf00160ee4003809d1c1600743268d3704f1001e0018e610242002c1dc804b001a00240159009017e2364003835300220d441a080730036) (ReplayFast.packedGroup 0 0x1e40008003000a35b2001c079002e000646c800302c20054000400382c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23441 : (runProg 6 (evenMask 217) (s23441,get4 s23441 0) p23441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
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
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h56 h64 h78 h79 h95 h96 h106 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4033 u14 14) u56 56) u78 78) u120 120)
  have u66 := (R (R (R (R Z4034 u14 14) u56 56) u78 78) u120 120)
  have u3 := (R (R (R (R Z4035 u14 14) u56 56) u78 78) u120 120)
  have u67 := (R (R (R (R Z4036 u14 14) u56 56) u78 78) u120 120)
  have u42 := (R (R (R (R (R Z4864 u14 14) u56 56) u78 78) u106 106) u120 120)
  have good : Claims4 f s23441 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,Z5923,Z1105,Z1105⟩,⟨Z2012,(R Z7688 u95 95),Z2012,Z2012⟩,(R u117 Z2785 117)⟩,⟨⟨(R u4 Z346 4),(R (R Z4810 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,Z6238,Z1310,Z1310⟩,Z2240,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z5111 u56 56) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1500,Z6522,Z1500,Z1500⟩,Z2413,(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩,⟨⟨Z895,(R (R Z5582 u56 56) u120 120),Z895,Z895⟩,⟨(R u4 Z1825 4),Z7133,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2581,Z3575⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1137,Z6014,Z1137,Z1137⟩,⟨Z2065,Z7837,Z2065,Z2065⟩,(R u117 Z2847 117)⟩,⟨⟨Z387,(R (R Z4843 u14 14) u78 78),Z387,Z387⟩,⟨Z1349,(R Z6314 u95 95),Z1349,Z1349⟩,(R Z2289 u106 106),(R u64 Z3071 64)⟩,⟨⟨(R u79 Z637 79),(R (R Z5309 u56 56) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1568,Z6610,Z1568,Z1568⟩,(R u79 Z2442 79),Z3375⟩,⟨⟨Z956,Z5719,Z956,Z956⟩,⟨(R u68 Z1860 68),(R Z7259 u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2668,Z3621⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4761 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1203 u32 32),Z6090,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u121 Z2126 121),(R u121 Z2938 121)⟩,⟨⟨Z436,(R (R (R (R Z4872 u14 14) u56 56) u78 78) u120 120),Z436,Z436⟩,⟨Z1398,Z6382,Z1398,Z1398⟩,Z2334,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5416,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u65 Z1694 65),Z6682,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2467,Z3428⟩,⟨⟨(R u4 Z987 4),Z5796,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z7491,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2717 u120 120),Z3718⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R (R Z4791 u14 14) u78 78),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R u121 Z1270 121),Z6162,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2204,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u79 Z531 79),(R (R Z4891 u14 14) u78 78),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u96 Z1439 96),Z6450,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2377,Z3211⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5490 u56 56) u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1768,Z6870,Z1768,Z1768⟩,Z2495,Z3501⟩,⟨⟨(R u53 Z1038 53),(R (R Z5839 u56 56) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1972,Z7568,Z1972,Z1972⟩,(R u117 Z2743 117),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,Z5966,Z1115,Z1115⟩,⟨Z2026,Z7724,Z2026,Z2026⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z353 4),(R (R Z4815 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,Z6262,Z1326,Z1326⟩,(R u42 Z2245 42),(R u121 Z3028 121)⟩,⟨⟨(R u68 Z583 68),(R (R Z5174 u56 56) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1518,Z6546,Z1518,Z1518⟩,Z2428,Z3327⟩,⟨⟨Z908,Z5680,Z908,Z908⟩,⟨(R u4 Z1833 4),Z7189,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2608,Z3583⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3882,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1155,Z6034,Z1155,Z1155⟩,Z2078,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z396 1),(R (R Z4847 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1367,Z6330,Z1367,Z1367⟩,Z2293,Z3087⟩,⟨⟨(R u79 Z641 79),(R (R Z5336 u56 56) u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 Z1644 96),Z6630,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u79 Z2447 79),Z3384⟩,⟨⟨(R Z966 u67 67),Z5725,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1871,(R Z7414 u95 95),Z1871,Z1871⟩,Z2690,Z3649⟩⟩,⟨⟨⟨Z228,(R (R Z4767 u14 14) u78 78),Z228,Z228⟩,⟨(R u96 Z1210 96),Z6114,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u42 Z2143 42),(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z4876 u14 14) u78 78),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R Z1419 u32 32),Z6394,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2346,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R (R Z5450 u56 56) u120 120),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u42 Z1717 42),Z6717,(R u42 Z1717 42),(R u42 Z1717 42)⟩,(R u64 Z2471 64),Z3446⟩,⟨⟨(R u68 Z1002 68),Z5804,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,(R Z7513 u95 95),Z1937,Z1937⟩,(R u53 Z2724 53),Z3729⟩⟩,⟨⟨⟨(R u79 Z316 79),(R (R (R (R Z4795 u14 14) u56 56) u78 78) u120 120),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1277 121),Z6182,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2215,(R u121 Z2977 121)⟩,⟨⟨(R Z543 u67 67),(R (R Z4896 u14 14) u78 78),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1469,Z6470,Z1469,Z1469⟩,(R (R Z2397 u78 78) u106 106),(R u64 Z3221 64)⟩,⟨⟨(R u65 Z843 65),(R (R Z5499 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u3 3),Z6972,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R Z2505 u128 128),Z3539⟩,⟨⟨(R u117 Z1064 117),(R (R Z5848 u56 56) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,Z7584,Z1976,Z1976⟩,(R u117 Z2748 117),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,Z5982,Z1124,Z1124⟩,⟨Z2030,Z7754,Z2030,Z2030⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z367 68),(R (R Z4820 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,Z6282,Z1336,Z1336⟩,Z2267,(R u121 Z3038 121)⟩,⟨⟨(R u68 Z590 68),Z5215,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1535,(R Z6570 u95 95),Z1535,Z1535⟩,Z2432,Z3341⟩,⟨⟨(R Z915 u66 66),(R (R Z5689 u56 56) u120 120),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u4 Z1838 4),Z7217,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2635,Z3591⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4751 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1167,Z6054,Z1167,Z1167⟩,(R Z2082 u120 120),(R u57 Z2929 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4853 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1388 u95 95),Z6350,(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2302,Z3098⟩,⟨⟨(R u79 Z735 79),(R (R Z5386 u56 56) u120 120),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6646,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2458,Z3413⟩,⟨⟨Z970,Z5737,Z970,Z970⟩,⟨(R u53 Z1888 53),Z7449,(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z2700,Z3677⟩⟩,⟨⟨⟨Z264,(R (R (R (R Z4780 u14 14) u56 56) u78 78) u120 120),Z264,Z264⟩,⟨(R u96 Z1222 96),Z6130,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u42 Z2154 42),Z2946⟩,⟨⟨Z493,(R (R Z4880 u14 14) u78 78),Z493,Z493⟩,⟨(R u96 Z1425 96),(R Z6414 u95 95),(R u96 Z1425 96),(R u96 Z1425 96)⟩,Z2351,(R u64 Z3174 64)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5474,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1739,Z6754,Z1739,Z1739⟩,Z2481,Z3472⟩,⟨⟨(R u68 Z1010 68),(R (R Z5811 u56 56) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1949,Z7524,Z1949,Z1949⟩,(R u53 Z2732 53),Z3737⟩⟩,⟨⟨⟨(R u79 Z327 79),(R (R Z4799 u14 14) u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1288,Z6202,Z1288,Z1288⟩,Z2222,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4900 u14 14) u56 56) u78 78) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1473,Z6486,Z1473,Z1473⟩,Z2401,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z859,Z5506,Z859,Z859⟩,⟨Z1808,(R Z7086 u95 95),Z1808,Z1808⟩,(R u57 (R u53 Z2518 53) 57),Z3547⟩,⟨⟨Z1076,Z5855,Z1076,Z1076⟩,⟨Z1995,(R Z7601 u95 95),Z1995,Z1995⟩,Z2753,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3868,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1128,Z5998,Z1128,Z1128⟩,⟨Z2057,(R Z7783 u95 95),Z2057,Z2057⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z377 68),(R (R Z4825 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1340,Z6302,Z1340,Z1340⟩,Z2276,Z3052⟩,⟨⟨Z619,(R (R Z5231 u56 56) u120 120),Z619,Z619⟩,⟨Z1544,(R Z6586 u95 95),Z1544,Z1544⟩,(R u79 Z2437 79),Z3355⟩,⟨⟨(R Z938 u3 3),(R (R Z5703 u56 56) u120 120),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u68 Z1853 68),Z7238,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2661,Z3596⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4756 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1179 u95 95),Z6074,(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R u57 Z2095 57),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4858 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1392 u95 95),(R Z6366 u95 95),(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2319,Z3102⟩,⟨⟨(R u79 Z742 79),(R (R Z5408 u56 56) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u1 Z1663 1),Z6662,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u64 Z2462 64),Z3422⟩,⟨⟨(R u4 Z980 4),Z5789,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z7475,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2713 u120 120),Z3707⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z4784 u14 14) u78 78),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R u57 Z1242 57),Z6146,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2189,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z523,(R (R (R (R Z4885 u14 14) u56 56) u78 78) u120 120),Z523,Z523⟩,⟨Z1430,Z6430,Z1430,Z1430⟩,(R u42 Z2359 42),(R Z3206 u128 128)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5479,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R Z1762 u66 66) u106 106),Z6842,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2487,Z3493⟩,⟨⟨(R u68 Z1016 68),(R (R Z5828 u56 56) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1965,(R Z7536 u95 95),Z1965,Z1965⟩,(R u117 Z2738 117),Z3756⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z4805 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,Z6218,Z1299,Z1299⟩,Z2236,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z561 4),Z5058,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1496 u95 95),Z6506,(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2406,(R u64 Z3265 64)⟩,⟨⟨(R Z885 u2 2),(R (R Z5568 u56 56) u120 120),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R Z1816 u67 67),Z7108,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u121 (R u117 Z2544 117) 121),Z3566⟩,⟨⟨Z1093,Z5866,Z1093,Z1093⟩,⟨Z2005,Z7647,Z2005,Z2005⟩,(R u53 Z2761 53),Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1110,Z5954,Z1110,Z1110⟩,⟨Z2021,Z7693,Z2021,Z2021⟩,(R u117 Z2786 117)⟩,⟨⟨(R u4 Z347 4),(R (R Z4811 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1311,Z6242,Z1311,Z1311⟩,Z2241,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z5134 u56 56) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,Z6526,Z1505,Z1505⟩,Z2415,Z3317⟩,⟨⟨Z899,(R (R Z5583 u56 56) u120 120),Z899,Z899⟩,⟨(R u4 Z1827 4),Z7134,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2582,Z3577⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1143,Z6018,Z1143,Z1143⟩,⟨Z2067,Z7843,Z2067,Z2067⟩,(R u117 Z2848 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4844 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z6318,Z1358,Z1358⟩,(R Z2290 u106 106),Z3072⟩,⟨⟨(R u79 Z638 79),Z5322,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1571,Z6614,Z1571,Z1571⟩,(R u79 Z2443 79),Z3376⟩,⟨⟨Z958,(R (R Z5721 u56 56) u120 120),Z958,Z958⟩,⟨(R u68 Z1862 68),(R Z7261 u95 95),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2669,Z3639⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1205 u56 56),Z6094,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u121 Z2128 121),(R u121 Z2939 121)⟩,⟨⟨Z440,(R (R Z4873 u14 14) u78 78),Z440,Z440⟩,⟨Z1410,Z6385,Z1410,Z1410⟩,Z2342,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 Z753 79),Z5417,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u65 Z1700 65),Z6690,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u64 Z2468 64),Z3430⟩,⟨⟨(R u4 Z989 4),Z5801,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z7501,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2718 u120 120),Z3719⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u15 15),(R (R Z4792 u14 14) u78 78),(R (R Z306 u3 3) u15 15),(R (R Z306 u3 3) u15 15)⟩,⟨(R u121 Z1271 121),Z6170,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2207,(R u121 Z2973 121)⟩,⟨⟨(R u79 Z532 79),(R (R Z4892 u14 14) u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1444,Z6454,Z1444,Z1444⟩,Z2382,(R u64 Z3218 64)⟩,⟨⟨Z811,Z5493,Z811,Z811⟩,⟨Z1782,Z6934,Z1782,Z1782⟩,Z2498,Z3503⟩,⟨⟨(R u117 Z1053 117),(R (R Z5843 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1973,Z7576,Z1973,Z1973⟩,(R u117 Z2744 117),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,Z5970,Z1116,Z1116⟩,⟨Z2027,Z7730,Z2027,Z2027⟩,Z2806⟩,⟨⟨(R u68 Z361 68),(R (R Z4817 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,Z6266,Z1328,Z1328⟩,(R u42 Z2254 42),(R u121 Z3029 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z5179 u56 56) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1527 96),Z6550,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2429,Z3331⟩,⟨⟨(R Z911 u66 66),Z5681,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u4 Z1834 4),Z7191,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2610,Z3585⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3883,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1156,Z6042,Z1156,Z1156⟩,(R Z2079 u120 120),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4848 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z6334,Z1370,Z1370⟩,(R Z2294 u106 106),Z3088⟩,⟨⟨(R Z650 u78 78),Z5339,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1646 96),Z6634,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2448,Z3385⟩,⟨⟨(R Z967 u67 67),(R (R Z5728 u56 56) u120 120),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u53 Z1874 53),Z7428,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z2691 u56 56),Z3651⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z4768 u14 14) u78 78),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u96 Z1213 96),Z6118,(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u42 Z2147 42),(R u121 Z2943 121)⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z4877 u14 14) u78 78),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R Z1420 u32 32),Z6402,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2347,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5453,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u42 Z1726 42),Z6721,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2472,Z3469⟩,⟨⟨(R u68 Z1004 68),Z5806,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1939,Z7518,Z1939,Z1939⟩,(R u53 Z2725 53),Z3732⟩⟩,⟨⟨⟨Z317,(R (R Z4796 u14 14) u78 78),Z317,Z317⟩,⟨(R u121 Z1279 121),Z6186,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2217,(R u121 Z2979 121)⟩,⟨⟨Z546,(R (R Z4897 u14 14) u78 78),Z546,Z546⟩,⟨Z1470,Z6474,Z1470,Z1470⟩,(R Z2398 u78 78),Z3228⟩,⟨⟨(R u65 Z845 65),Z5500,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,Z6976,Z1802,Z1802⟩,(R Z2506 u128 128),Z3540⟩,⟨⟨(R u117 Z1065 117),(R (R Z5849 u56 56) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z7586,Z1977,Z1977⟩,(R u117 Z2749 117),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,Z5986,Z1125,Z1125⟩,⟨Z2032,Z7755,Z2032,Z2032⟩,(R u53 Z2820 53)⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4822 u14 14) u56 56) u78 78) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1337,Z6286,Z1337,Z1337⟩,Z2273,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z592 68),Z5217,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1537 96),(R Z6574 u95 95),(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2433,Z3351⟩,⟨⟨(R Z916 u66 66),Z5691,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1839,Z7221,Z1839,Z1839⟩,Z2639,Z3593⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4752 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1176 u95 95),Z6058,(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z2083,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4854 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1389 u95 95),Z6354,(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2304,(R Z3099 u128 128)⟩,⟨⟨(R u79 Z736 79),(R (R Z5393 u56 56) u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6654,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,Z2459,Z3415⟩,⟨⟨(R u4 Z973 4),Z5740,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),(R Z7453 u95 95),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2701,Z3682⟩⟩,⟨⟨⟨Z270,(R (R Z4781 u14 14) u78 78),Z270,Z270⟩,⟨(R Z1231 u120 120),(R Z6134 u95 95),(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u42 Z2157 42),(R u57 Z2948 57)⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z4881 u14 14) u78 78),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u96 Z1426 96),Z6418,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u42 Z2353 42),Z3183⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z5476,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1744,Z6800,Z1744,Z1744⟩,Z2482,Z3473⟩,⟨⟨(R u68 Z1012 68),(R (R Z5812 u56 56) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1961,Z7525,Z1961,Z1961⟩,(R u53 Z2735 53),Z3738⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z4801 u14 14) u78 78),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1293,Z6206,Z1293,Z1293⟩,Z2224,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z555 4),(R (R Z4901 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1479,Z6494,Z1479,Z1479⟩,Z2402,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z864,(R (R Z5528 u56 56) u120 120),Z864,Z864⟩,⟨(R Z1813 u67 67),Z7087,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u57 (R u53 Z2524 53) 57),Z3548⟩,⟨⟨Z1087,(R (R Z5858 u56 56) u120 120),Z1087,Z1087⟩,⟨Z1998,Z7641,Z1998,Z1998⟩,(R u53 Z2758 53),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,Z6002,Z1129,Z1129⟩,⟨Z2058,(R Z7787 u95 95),Z2058,Z2058⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z378 68),(R (R Z4840 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1341,Z6306,Z1341,Z1341⟩,Z2278,(R u64 Z3057 64)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5297,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1551 u78 78),(R Z6594 u95 95),(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2438,Z3357⟩,⟨⟨(R Z940 u3 3),(R (R Z5704 u56 56) u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u68 Z1854 68),Z7242,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2663,Z3611⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4757 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1180 u95 95),Z6078,(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u121 Z2121 121),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4868 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1393 u95 95),Z6370,(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2320,(R Z3103 u128 128)⟩,⟨⟨(R u79 Z744 79),(R (R Z5413 u56 56) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1680,Z6666,Z1680,Z1680⟩,Z2463,Z3424⟩,⟨⟨(R u4 Z982 4),Z5790,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z7479,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z2714 u120 120),Z3710⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z4785 u14 14) u78 78),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨(R u57 Z1248 57),Z6150,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2194,(R u57 Z2953 57)⟩,⟨⟨(R u79 Z525 79),(R (R Z4887 u14 14) u78 78),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u96 Z1431 96),Z6434,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u42 Z2360 42),(R Z3207 u128 128)⟩,⟨⟨(R u79 Z791 79),(R (R Z5484 u56 56) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6845,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2489,Z3495⟩,⟨⟨Z1023,(R (R Z5833 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1966,Z7541,Z1966,Z1966⟩,(R u117 Z2740 117),Z3757⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z4807 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,Z6222,Z1300,Z1300⟩,Z2237,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z5069 u56 56) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1497 u95 95),Z6510,(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2407,(R u64 Z3267 64)⟩,⟨⟨(R Z887 u2 2),Z5571,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R Z1817 u67 67),(R Z7119 u95 95),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u121 (R u117 Z2550 117) 121),Z3568⟩,⟨⟨Z1098,(R (R Z5869 u56 56) u120 120),Z1098,Z1098⟩,⟨Z2008,Z7649,Z2008,Z2008⟩,(R u53 Z2762 53),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1113,Z5958,Z1113,Z1113⟩,⟨Z2024,(R Z7699 u95 95),Z2024,Z2024⟩,(R u117 Z2787 117)⟩,⟨⟨(R u4 Z351 4),(R (R Z4812 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1313,Z6246,Z1313,Z1313⟩,Z2242,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z5144 u56 56) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,Z6538,Z1507,Z1507⟩,Z2418,Z3319⟩,⟨⟨Z901,Z5675,Z901,Z901⟩,⟨(R u4 Z1828 4),(R Z7137 u95 95),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2585,Z3579⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3880,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,Z6022,Z1146,Z1146⟩,⟨Z2071,Z7846,Z2071,Z2071⟩,(R u57 Z2916 57)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4845 u14 14) u56 56) u78 78) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,Z6322,Z1363,Z1363⟩,(R Z2291 u106 106),Z3076⟩,⟨⟨(R u79 Z639 79),(R (R Z5323 u56 56) u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6618,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,(R u79 Z2445 79),Z3380⟩,⟨⟨Z961,Z5723,Z961,Z961⟩,⟨(R u68 Z1863 68),Z7333,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2680,Z3644⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4765 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6102,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R Z2131 u106 106),(R u121 Z2940 121)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z4874 u14 14) u78 78),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R Z1415 u32 32),Z6386,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2344,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z5424,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1706,Z6694,Z1706,Z1706⟩,Z2469,Z3441⟩,⟨⟨(R u4 Z990 4),Z5802,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z7502,Z1924,Z1924⟩,(R u53 Z2722 53),Z3722⟩⟩,⟨⟨⟨Z310,(R (R Z4793 u14 14) u78 78),Z310,Z310⟩,⟨(R u121 Z1274 121),Z6174,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2210,(R u121 Z2974 121)⟩,⟨⟨Z535,(R (R Z4893 u14 14) u78 78),Z535,Z535⟩,⟨Z1447,Z6462,Z1447,Z1447⟩,Z2388,(R u64 Z3219 64)⟩,⟨⟨(R u1 Z814 1),Z5494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u3 3),Z6940,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R Z2503 u128 128),Z3505⟩,⟨⟨(R u117 Z1058 117),Z5846,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1974,Z7578,Z1974,Z1974⟩,(R u117 Z2745 117),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,Z5974,Z1119,Z1119⟩,⟨Z2028,(R Z7738 u95 95),Z2028,Z2028⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z365 68),(R (R Z4818 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,Z6270,Z1331,Z1331⟩,(R u42 Z2256 42),(R u121 Z3036 121)⟩,⟨⟨(R u68 Z587 68),Z5194,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1528 96),Z6558,(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2430,Z3337⟩,⟨⟨(R Z913 u66 66),Z5684,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u4 Z1836 4),(R Z7193 u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2611,Z3586⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3885,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1158,Z6046,Z1158,Z1158⟩,(R Z2080 u120 120),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z402 1),(R (R Z4850 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1375,Z6338,Z1375,Z1375⟩,Z2295,Z3092⟩,⟨⟨(R u79 Z732 79),(R (R Z5359 u56 56) u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 Z1649 96),Z6638,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2454,Z3386⟩,⟨⟨(R Z968 u67 67),Z5730,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u53 Z1879 53),(R Z7435 u95 95),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2692 u56 56),Z3652⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z4772 u14 14) u78 78),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u96 Z1216 96),Z6122,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u42 Z2149 42),(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R Z4878 u14 14) u78 78),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u96 Z1421 96),Z6406,(R u96 Z1421 96),(R u96 Z1421 96)⟩,Z2348,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z758,Z5457,Z758,Z758⟩,⟨(R u42 Z1729 42),Z6733,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u64 Z2473 64),Z3470⟩,⟨⟨(R u68 Z1006 68),(R (R Z5807 u56 56) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,Z7520,Z1942,Z1942⟩,(R u53 Z2728 53),Z3733⟩⟩,⟨⟨⟨(R u79 Z321 79),(R (R Z4797 u14 14) u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1280 121),Z6190,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2219,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z4898 u14 14) u56 56) u78 78) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,Z6478,Z1471,Z1471⟩,(R (R Z2399 u78 78) u106 106),Z3237⟩,⟨⟨(R u65 Z849 65),(R (R Z5504 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z7023,Z1803,Z1803⟩,Z2507,Z3543⟩,⟨⟨(R u117 Z1067 117),(R (R Z5853 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,(R Z7588 u95 95),Z1982,Z1982⟩,(R u117 Z2751 117),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3861,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1126,Z5990,Z1126,Z1126⟩,⟨Z2052,Z7759,Z2052,Z2052⟩,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z372 68),(R (R Z4823 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,Z6294,Z1338,Z1338⟩,Z2274,(R u121 Z3040 121)⟩,⟨⟨Z595,(R (R Z5218 u56 56) u120 120),Z595,Z595⟩,⟨(R u96 Z1539 96),(R Z6578 u95 95),(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u79 Z2434 79),Z3352⟩,⟨⟨Z917,(R (R Z5698 u56 56) u120 120),Z917,Z917⟩,⟨(R u68 Z1848 68),Z7223,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2649,Z3594⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4753 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1177 u95 95),Z6062,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u57 (R u42 Z2086 42) 57),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4855 u14 14) u56 56) u78 78) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1390 u95 95),Z6358,(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2316,(R Z3100 u128 128)⟩,⟨⟨(R u79 Z738 79),(R (R Z5399 u56 56) u120 120),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6657,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,(R u64 Z2460 64),Z3417⟩,⟨⟨(R u4 Z976 4),(R (R Z5743 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R Z7457 u95 95),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2706,Z3684⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z4782 u14 14) u78 78),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1235,Z6138,Z1235,Z1235⟩,(R u42 Z2159 42),(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z4882 u14 14) u78 78),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u96 Z1427 96),Z6422,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u42 Z2354 42),Z3204⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5477 u56 56) u120 120),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1760 u66 66) u106 106),Z6808,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2484,Z3488⟩,⟨⟨(R u68 Z1013 68),Z5821,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,Z7527,Z1963,Z1963⟩,(R u53 Z2736 53),Z3739⟩⟩,⟨⟨⟨Z334,(R (R Z4802 u14 14) u78 78),Z334,Z334⟩,⟨Z1294,Z6210,Z1294,Z1294⟩,Z2225,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z4902 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1481,(R Z6498 u95 95),Z1481,Z1481⟩,Z2403,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z871,(R (R Z5538 u56 56) u120 120),Z871,Z871⟩,⟨(R Z1814 u67 67),Z7091,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u57 (R u53 Z2525 53) 57),Z3550⟩,⟨⟨Z1088,(R (R Z5859 u56 56) u120 120),Z1088,Z1088⟩,⟨Z2001,Z7645,Z2001,Z2001⟩,(R u53 Z2759 53),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z3874,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1134,Z6006,Z1134,Z1134⟩,⟨Z2060,Z7813,Z2060,Z2060⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z379 68),(R (R Z4841 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1346,Z6309,Z1346,Z1346⟩,Z2285,(R u64 Z3069 64)⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z5298,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1564,Z6602,Z1564,Z1564⟩,Z2439,Z3359⟩,⟨⟨(R Z941 u3 3),Z5717,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u68 Z1857 68),Z7244,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2665,Z3613⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4759 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1181 u95 95),Z6082,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u121 Z2123 121),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4869 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,Z6374,Z1394,Z1394⟩,Z2322,(R Z3104 u128 128)⟩,⟨⟨(R u79 Z746 79),(R (R Z5414 u56 56) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1689 65),Z6674,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u64 Z2464 64),Z3425⟩,⟨⟨(R u4 Z984 4),(R (R Z5792 u56 56) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z7480,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z2715 u120 120),Z3712⟩⟩,⟨⟨⟨Z281,(R (R Z4787 u14 14) u78 78),Z281,Z281⟩,⟨(R u121 Z1265 121),Z6154,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2196,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u79 Z526 79),(R (R Z4889 u14 14) u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1433 96),Z6438,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u42 Z2365 42),(R Z3208 u128 128)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5488,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R Z1764 u66 66) u106 106),(R Z6852 u95 95),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,Z2491,Z3498⟩,⟨⟨(R u53 Z1027 53),Z5837,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1968,Z7542,Z1968,Z1968⟩,(R u117 Z2741 117),Z3763⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z4808 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,Z6226,Z1302,Z1302⟩,Z2238,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z564 4),Z5072,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1498,Z6514,Z1498,Z1498⟩,Z2409,(R u64 Z3270 64)⟩,⟨⟨(R Z888 u2 2),Z5572,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1818,Z7124,Z1818,Z1818⟩,(R u121 (R u117 Z2551 117) 121),Z3570⟩,⟨⟨Z1101,(R (R Z5870 u56 56) u120 120),Z1101,Z1101⟩,⟨Z2010,(R Z7652 u95 95),Z2010,Z2010⟩,(R u53 Z2763 53),Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3837,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1114,Z5962,Z1114,Z1114⟩,⟨Z2025,(R Z7701 u95 95),Z2025,Z2025⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z352 4),(R (R Z4814 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,(R Z6258 u95 95),Z1325,Z1325⟩,(R u42 Z2243 42),(R u121 Z3027 121)⟩,⟨⟨(R u68 Z581 68),(R (R Z5168 u56 56) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1509,Z6542,Z1509,Z1509⟩,(R Z2423 u15 15),Z3323⟩,⟨⟨Z905,(R (R Z5676 u56 56) u120 120),Z905,Z905⟩,⟨(R u4 Z1831 4),(R Z7142 u95 95),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2607,Z3581⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3881,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,Z6030,Z1151,Z1151⟩,(R Z2077 u120 120),(R u57 Z2918 57)⟩,⟨⟨(R u1 Z395 1),(R (R Z4846 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1364,Z6326,Z1364,Z1364⟩,(R Z2292 u106 106),Z3086⟩,⟨⟨(R u79 Z640 79),Z5325,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u96 Z1643 96),Z6622,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u79 Z2446 79),Z3382⟩,⟨⟨(R Z964 u67 67),Z5724,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u68 Z1864 68),Z7412,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2681,Z3647⟩⟩,⟨⟨⟨Z225,(R (R Z4766 u14 14) u78 78),Z225,Z225⟩,⟨(R (R Z1208 u32 32) u56 56),Z6110,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,(R u42 Z2140 42),(R u121 Z2941 121)⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z4875 u14 14) u78 78),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨Z1418,Z6390,Z1418,Z1418⟩,Z2345,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R (R Z5427 u56 56) u120 120),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1712,Z6702,Z1712,Z1712⟩,(R u64 Z2470 64),Z3443⟩,⟨⟨(R u68 Z999 68),(R (R Z5803 u56 56) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,Z7510,Z1935,Z1935⟩,(R u53 Z2723 53),Z3725⟩⟩,⟨⟨⟨(R u79 Z315 79),(R (R Z4794 u14 14) u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1276 121),Z6178,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2212,(R u121 Z2976 121)⟩,⟨⟨(R u79 Z538 79),(R (R (R (R Z4894 u14 14) u56 56) u78 78) u120 120),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1450,Z6466,Z1450,Z1450⟩,(R (R Z2396 u78 78) u106 106),(R u64 Z3220 64)⟩,⟨⟨(R u65 Z840 65),Z5496,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u3 3),Z6949,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z2504 u128 128),Z3531⟩,⟨⟨(R u117 Z1062 117),(R (R Z5847 u56 56) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,Z7582,Z1975,Z1975⟩,(R u117 Z2747 117),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,Z5978,Z1123,Z1123⟩,⟨Z2029,Z7742,Z2029,Z2029⟩,(R u53 Z2818 53)⟩,⟨⟨(R u68 Z366 68),(R (R Z4819 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1335,Z6274,Z1335,Z1335⟩,(R u42 Z2258 42),(R u121 Z3037 121)⟩,⟨⟨(R u68 Z589 68),Z5207,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1530 96),Z6562,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u79 Z2431 79),Z3339⟩,⟨⟨(R Z914 u66 66),Z5685,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u4 Z1837 4),Z7205,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2623,Z3589⟩⟩,⟨⟨⟨Z175,Z3891,Z175,Z175⟩,⟨Z1161,Z6050,Z1161,Z1161⟩,(R Z2081 u120 120),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4851 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,Z6342,Z1377,Z1377⟩,Z2299,Z3094⟩,⟨⟨(R u79 Z733 79),(R (R Z5369 u56 56) u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6642,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,(R u64 Z2457 64),Z3412⟩,⟨⟨(R Z969 u67 67),Z5732,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u53 Z1885 53),Z7448,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2694,Z3675⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z4776 u14 14) u78 78),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u96 Z1219 96),Z6126,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u42 Z2151 42),(R u121 Z2945 121)⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R (R Z4879 u14 14) u56 56) u78 78) u120 120),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1424,Z6410,Z1424,Z1424⟩,(R u42 Z2349 42),Z3158⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5460 u56 56) u120 120),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1735 u2 2),Z6742,(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u64 Z2474 64),Z3471⟩,⟨⟨(R u68 Z1008 68),Z5808,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,(R Z7522 u95 95),Z1945,Z1945⟩,(R u53 Z2731 53),Z3735⟩⟩,⟨⟨⟨(R u79 Z322 79),(R (R Z4798 u14 14) u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1282,(R Z6198 u95 95),Z1282,Z1282⟩,Z2220,Z2999⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z4899 u14 14) u56 56) u78 78) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1472,Z6482,Z1472,Z1472⟩,(R (R Z2400 u78 78) u106 106),(R Z3258 u128 128)⟩,⟨⟨(R u65 Z851 65),(R (R Z5505 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z7076,Z1805,Z1805⟩,(R u57 (R u53 Z2512 53) 57),Z3546⟩,⟨⟨(R u117 Z1069 117),Z5854,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,(R Z7599 u95 95),Z1984,Z1984⟩,(R u117 Z2752 117),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3866,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1127,(R Z5994 u95 95),Z1127,Z1127⟩,⟨(R Z2056 u56 56),(R Z7772 u95 95),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z373 68),(R (R Z4824 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,Z6298,Z1339,Z1339⟩,Z2275,(R u121 Z3041 121)⟩,⟨⟨Z599,Z5228,Z599,Z599⟩,⟨(R u96 Z1541 96),(R Z6582 u95 95),(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R u79 Z2436 79),Z3353⟩,⟨⟨Z935,(R (R Z5702 u56 56) u120 120),Z935,Z935⟩,⟨(R u68 Z1851 68),Z7228,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2660,Z3595⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4754 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1178,Z6070,Z1178,Z1178⟩,(R u57 (R u42 Z2089 42) 57),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4857 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z6362,Z1391,Z1391⟩,Z2318,(R Z3101 u128 128)⟩,⟨⟨(R u79 Z740 79),(R (R Z5404 u56 56) u120 120),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6658,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2461,Z3418⟩,⟨⟨(R u4 Z978 4),(R (R Z5748 u56 56) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z7474,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2707,Z3696⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z4783 u14 14) u78 78),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u57 Z1239 57),Z6142,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u42 Z2161 42),(R u57 Z2950 57)⟩,⟨⟨(R Z517 u3 3),(R (R Z4883 u14 14) u78 78),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1429,Z6426,Z1429,Z1429⟩,Z2356,(R Z3205 u128 128)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5478,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1761 u66 66),Z6819,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2485,Z3489⟩,⟨⟨(R u68 Z1015 68),Z5823,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1964,Z7528,Z1964,Z1964⟩,(R u117 Z2737 117),Z3741⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z4804 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1296,Z6214,Z1296,Z1296⟩,Z2233,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z560 4),(R (R Z4903 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1495 u95 95),Z6502,(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2404,(R Z3263 u95 95)⟩,⟨⟨Z882,Z5557,Z882,Z882⟩,⟨(R Z1815 u67 67),Z7092,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u121 (R u117 Z2538 117) 121),Z3563⟩,⟨⟨Z1090,(R (R Z5864 u56 56) u120 120),Z1090,Z1090⟩,⟨Z2003,Z7646,Z2003,Z2003⟩,(R u53 Z2760 53),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3875,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1135,Z6010,Z1135,Z1135⟩,⟨Z2061,Z7833,Z2061,Z2061⟩,(R u117 Z2846 117)⟩,⟨⟨Z384,(R (R Z4842 u14 14) u78 78),Z384,Z384⟩,⟨Z1347,Z6310,Z1347,Z1347⟩,Z2287,(R u64 Z3070 64)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5308 u56 56) u120 120),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1566,Z6606,Z1566,Z1566⟩,(R u79 Z2440 79),Z3373⟩,⟨⟨(R Z942 u3 3),Z5718,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u68 Z1859 68),(R Z7248 u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2666,Z3620⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4760 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,Z6086,Z1182,Z1182⟩,(R u121 Z2125 121),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4870 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1397,Z6378,Z1397,Z1397⟩,Z2325,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 Z749 79),Z5415,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1692 65),Z6678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u64 Z2466 64),Z3427⟩,⟨⟨(R u4 Z986 4),Z5794,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z7483,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2716,Z3713⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),(R (R Z4788 u14 14) u78 78),(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨(R u121 Z1268 121),Z6158,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2198,(R u57 Z2955 57)⟩,⟨⟨Z529,(R (R (R (R Z4890 u14 14) u56 56) u78 78) u120 120),Z529,Z529⟩,⟨(R u96 Z1438 96),Z6442,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2376,Z3209⟩,⟨⟨(R u79 Z793 79),Z5489,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1765,(R Z6853 u95 95),Z1765,Z1765⟩,Z2493,Z3500⟩,⟨⟨(R u53 Z1032 53),Z5838,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1971,Z7567,Z1971,Z1971⟩,(R u117 Z2742 117),Z3775⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R (R (R Z4809 u14 14) u56 56) u78 78) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,Z6234,Z1305,Z1305⟩,Z2239,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z566 4),Z5101,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1499 u95 95),Z6518,(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2412,(R u64 Z3276 64)⟩,⟨⟨(R Z890 u2 2),(R (R Z5577 u56 56) u120 120),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R u4 Z1822 4),(R Z7128 u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2576,Z3574⟩,⟨⟨Z1103,(R (R Z5871 u56 56) u120 120),Z1103,Z1103⟩,⟨Z2011,Z7675,Z2011,Z2011⟩,(R u117 Z2784 117),Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23441 ok23441)
