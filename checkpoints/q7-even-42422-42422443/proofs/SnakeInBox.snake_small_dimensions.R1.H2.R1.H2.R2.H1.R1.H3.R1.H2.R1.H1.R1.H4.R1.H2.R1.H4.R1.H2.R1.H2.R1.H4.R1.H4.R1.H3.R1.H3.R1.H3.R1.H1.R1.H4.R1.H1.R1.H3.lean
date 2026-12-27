import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s15444 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119855089746010) (lf 155653) (lf 155653)) (node (lf 34637904994343) (lf 990910679236673616) (lf 34637904994343) (lf 34637904994343)) (lf 15101305037) (lf 3441021)) (node (node (lf 42333143932939) (lf 990873291411587086) (lf 42333143932939) (lf 42333143932939)) (lf 11511308765289750265880) (lf 1958091) (lf 17046683676)) (node (node (lf 5972893719) (lf 990893083023835156) (lf 5972893719) (lf 5972893719)) (lf 56630687948871) (lf 7986667575) (lf 981879285088993324)) (node (node (lf 55528894341157) (lf 990900780007997466) (lf 55528894341157) (lf 55528894341157)) (lf 13893198023) (lf 3424567) (lf 1080966173472718906))) (node (node (node (lf 1597579) (lf 7969633027961332547596) (lf 1597579) (lf 1597579)) (lf 105015105904783) (lf 53332287299617) (lf 126452897726494)) (node (node (lf 927837190414786694) (lf 7305604285601620901902) (lf 927837190414786694) (lf 927837190414786694)) (lf 104466222637226) (lf 7584211023) (lf 8053489694)) (node (node (lf 1269787) (lf 7231817313704694988822) (lf 1269787) (lf 1269787)) (lf 14027399367) (lf 8523849849) (lf 8855419035764380090414)) (node (node (lf 3825541159) (lf 7969840204539308245024) (lf 3825541159) (lf 3825541159)) (lf 132505178579089) (lf 3457357) (lf 13825409102))) (node (node (node (lf 581639) (lf 7969687071156861091852) (lf 581639) (lf 581639)) (lf 132503030849681) (lf 13134568224772871192612) (lf 16107217008)) (node (node (lf 14026940559) (lf 990883187016384526) (lf 14026940559) (lf 14026940559)) (lf 12685099180) (lf 16040714415) (lf 1144026463994478622)) (node (node (lf 18143888187405) (lf 6936804516513626652694) (lf 18143888187405) (lf 18143888187405)) (lf 14698504331) (lf 3227913) (lf 119855089664052)) (node (node (lf 15637815465) (lf 6936804525309719674918) (lf 15637815465) (lf 15637815465)) (lf 1613973) (lf 3440987) (lf 15033401440))) (node (node (node (lf 1384601) (lf 7969822179145682452492) (lf 1384601) (lf 1384601)) (lf 1499191) (lf 128108541313192) (lf 131948911951900)) (node (node (lf 29139004497941) (lf 990874391325884436) (lf 29139004497941) (lf 29139004497941)) (lf 140200551866551) (lf 1085497268139327664) (lf 94566321913900)) (node (node (lf 34636696838159) (lf 7969714100451206758426) (lf 34636696838159) (lf 34636696838159)) (lf 130305886822541) (lf 3408159) (lf 112162668904506)) (node (node (lf 90673421238057828838834188) (lf 7969840217733447778360) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 15101272279) (lf 3285391) (lf 17046683772)))) (node (node (node (node (lf 286731) (lf 828740403405979662) (lf 286731) (lf 286731)) (lf 34637770711055) (lf 17114603739) (lf 3359103)) (node (node (lf 774698310208405636) (lf 6789077437138304417806) (lf 774698310208405636) (lf 774698310208405636)) (lf 101717040758936) (lf 1941613) (lf 1080981565829988380)) (node (node (lf 5973155865) (lf 7969840197942238478356) (lf 5973155865) (lf 5973155865)) (lf 8486430125394151096454) (lf 66527500640313) (lf 100067235512366)) (node (node (lf 1368103) (lf 1044956070164627482) (lf 1368103) (lf 1368103)) (lf 16040714383) (lf 3309881) (lf 119860458373196))) (node (node (node (lf 7158066364012550996100) (lf 6789068428839538032652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7010555477762724118670) (lf 15101305041) (lf 1089588)) (node (node (lf 2214731791) (lf 6789122473134578204686) (lf 2214731791) (lf 2214731791)) (lf 104466155389082) (lf 7449927727) (lf 13690830878)) (node (node (lf 50031738740763) (lf 6789122477532624715798) (lf 50031738740763) (lf 50031738740763)) (lf 15638077641) (lf 8523817057) (lf 1080966172666970164)) (node (node (lf 7046766629) (lf 990899680899006496) (lf 7046766629) (lf 7046766629)) (lf 8855378520966094717072) (lf 3490127) (lf 131955757547606))) (node (node (node (lf 1630343) (lf 6936696424625011425292) (lf 1630343) (lf 1630343)) (lf 1080961229026295952) (lf 108203214782563297027211302) (lf 1015813)) (node (node (lf 11879587985) (lf 6936804512115580141582) (lf 11879587985) (lf 11879587985)) (lf 1548460) (lf 7583965233) (lf 117655797940254)) (node (node (lf 10478020867438799962132) (lf 7674692293861860409366) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 59928551661581) (lf 3162383) (lf 102266795671606)) (node (node (lf 3959791659) (lf 7010609516003201613862) (lf 3959791659) (lf 3959791659)) (lf 12618104419557713788998) (lf 3318163) (lf 983140))) (node (node (node (lf 1006739467) (lf 990895281510252556) (lf 1006739467) (lf 1006739467)) (lf 34638307581975) (lf 1007725) (lf 12482723868)) (node (node (lf 47832447049751) (lf 7010456383720266088468) (lf 47832447049751) (lf 47832447049751)) (lf 139650796044470) (lf 811091) (lf 837764097012875308)) (node (node (lf 1318945) (lf 6936768489915630878746) (lf 1318945) (lf 1318945)) (lf 8707800064226900869260) (lf 3244321) (lf 131953878499386)) (node (node (lf 103915728511141) (lf 990899682509619256) (lf 103915728511141) (lf 103915728511141)) (lf 1558312547387064394) (lf 3424627) (lf 9371873843126332932172)))) (node (node (node (node (lf 1138821) (lf 5460875833932270125068) (lf 1138821) (lf 1138821)) (lf 91277957943849737030778894) (lf 17114554583) (lf 3506559)) (node (node (lf 918828891648401540) (lf 7305586271203111387150) (lf 918828891648401540) (lf 918828891648401540)) (lf 94905178124558541550665770) (lf 7315693613) (lf 126452159528988)) (node (node (lf 14563877015) (lf 990899680093700116) (lf 14563877015) (lf 14563877015)) (lf 5973286983) (lf 1007707) (lf 117659421818926)) (node (node (lf 127005875364007) (lf 6936768493214165762080) (lf 127005875364007) (lf 127005875364007)) (lf 44535523155985) (lf 3473723) (lf 13691191372))) (node (node (node (lf 565253) (lf 990873291277369356) (lf 565253) (lf 565253)) (lf 8781505959233624260750) (lf 15101206689) (lf 13825515598)) (node (node (lf 3288473613) (lf 7305631307199385174030) (lf 3288473613) (lf 3288473613)) (lf 68723570860085) (lf 16175194343) (lf 15033171998)) (node (node (lf 119859250946194) (lf 7305631311597431685142) (lf 119859250946194) (lf 119859250946194)) (lf 6107553867) (lf 8389533793) (lf 14630469684)) (node (node (lf 11342766245) (lf 1044956070567280672) (lf 11342766245) (lf 11342766245)) (lf 6107586627) (lf 3424599) (lf 126458467762266))) (node (node (node (lf 1253511) (lf 990879888347234316) (lf 1253511) (lf 1253511)) (lf 3557187603) (lf 130857454854310) (lf 17046741118)) (node (node (lf 1543675923) (lf 990893082621181966) (lf 1543675923) (lf 1543675923)) (lf 69823216705591) (lf 132507057856721) (lf 1144034160575987742)) (node (node (lf 18144022454287) (lf 990910675344359446) (lf 18144022454287) (lf 18144022454287)) (lf 121510062301387) (lf 3227927) (lf 119858981978166)) (node (node (lf 12550774955) (lf 990893084902883376) (lf 12550774955) (lf 12550774955)) (lf 14564384919) (lf 3457381) (lf 15436021862))) (node (node (node (lf 13624254603) (lf 990906276626694156) (lf 13624254603) (lf 13624254603)) (lf 105015777091751) (lf 909355) (lf 14362001436)) (node (node (lf 819738705199775878) (lf 6936696429023057936404) (lf 819738705199775878) (lf 819738705199775878)) (lf 5570617411) (lf 8523817079) (lf 119858310889516)) (node (node (lf 10625756950164884619280) (lf 7010609509406131847194) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 44535523106831) (lf 3375405) (lf 918836586887086138)) (node (node (lf 130304812884109) (lf 7674701321951836094524) (lf 130304812884109) (lf 130304812884109)) (lf 12765696388194831515674) (lf 3252619) (lf 981896877275037772)))) (node (node (node (node (lf 1138823) (lf 6124958620587021942796) (lf 1138823) (lf 1138823)) (lf 97318524477583) (lf 139653010899150) (lf 1089566)) (node (node (lf 113811198697611) (lf 6789095451536813932558) (lf 113811198697611) (lf 113811198697611)) (lf 94905178124557991190806554) (lf 16175177933) (lf 11677319198)) (node (node (lf 12416458905) (lf 5903651740395191353366) (lf 12416458905) (lf 12416458905)) (lf 5973352521) (lf 2089087) (lf 11677925422)) (node (node (lf 8486322024707362447494) (lf 7010591498306157215776) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 132505178595533) (lf 3547567) (lf 119860592590926))) (node (node (node (lf 1613957) (lf 6789095450437302304780) (lf 1613957) (lf 1613957)) (lf 91882494582086001678942224) (lf 843875) (lf 819205)) (node (node (lf 5436219409) (lf 7674584203072756809742) (lf 5436219409) (lf 5436219409)) (lf 33538661785629) (lf 17114718439) (lf 983070)) (node (node (lf 33537319477275) (lf 6936714444521079078934) (lf 33537319477275) (lf 33537319477275)) (lf 13893198019) (lf 3514795) (lf 16107044916)) (node (node (lf 11879653541) (lf 990895283120865316) (lf 11879653541) (lf 11879653541)) (lf 14564237461) (lf 3277145) (lf 139652607492186))) (node (node (node (lf 1646725) (lf 6936768482219049484300) (lf 1646725) (lf 1646725)) (lf 31339638464533) (lf 66527500755045) (lf 11543085084)) (node (node (lf 10403094675) (lf 990896381156114446) (lf 10403094675) (lf 10403094675)) (lf 34638307647519) (lf 1085498367919587504) (lf 8322482206)) (node (node (lf 34636831121423) (lf 7010483408616565243930) (lf 34636831121423) (lf 34636831121423)) (lf 130306155323589) (lf 3375389) (lf 131953610063926)) (node (node (lf 1417261) (lf 990906279042613296) (lf 1417261) (lf 1417261)) (lf 1777753) (lf 3506535) (lf 16107143280))) (node (node (node (lf 11476885643) (lf 5903624714399380570126) (lf 11476885643) (lf 11476885643)) (lf 101167352037526) (lf 109412288176133264657432618) (lf 15435874332)) (node (node (lf 1253401) (lf 990882087907393556) (lf 1253401) (lf 1253401)) (lf 13758931139) (lf 8523800663) (lf 11543740460)) (node (node (lf 2885984291) (lf 990895282449776666) (lf 2885984291) (lf 2885984291)) (lf 14027448523) (lf 3244337) (lf 963872583160873018)) (node (node (lf 8707709976289488486540) (lf 990910677894496316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 120960977551514) (lf 3219847) (lf 8855419053356566134862))))) (node (node (node (node (node (lf 286725) (lf 1144034160576069722) (lf 286725) (lf 286725)) (node (lf 26941189316623) (lf 1044956073788506192) (lf 26941189316623) (lf 26941189316623)) (lf 123160135155916) (lf 3473789)) (node (node (lf 42333143965709) (lf 5682272792713718054926) (lf 42333143965709) (lf 42333143965709)) (lf 101717040758936) (lf 1958059) (lf 981897974504865820)) (node (node (lf 3825410069) (lf 8560117993903508357140) (lf 3825410069) (lf 3825410069)) (lf 98530627489893313900199942) (lf 8121032793) (lf 9371927868729675431980)) (node (node (lf 774711505958748292) (lf 7969930273233320935450) (lf 774711505958748292) (lf 774711505958748292)) (lf 13893197967) (lf 3473719) (lf 102262903865402))) (node (node (node (lf 1335443) (lf 990869992742436876) (lf 1335443) (lf 1335443)) (lf 105015105872015) (lf 6510288929) (lf 9060679710)) (node (node (lf 927837190347636870) (lf 7674539167076483022862) (lf 927837190347636870) (lf 927837190347636870)) (lf 104466222637210) (lf 7584210991) (lf 12214255646)) (node (node (lf 32437673631771) (lf 7305604289999667413014) (lf 32437673631771) (lf 32437673631771)) (lf 15638012103) (lf 8523849841) (lf 9371981913024715604014)) (node (node (lf 7046766631) (lf 990895282852429856) (lf 7046766631) (lf 7046766631)) (lf 132506252353737) (lf 3408207) (lf 13825441870))) (node (node (node (lf 1171591) (lf 990876589812301836) (lf 1171591) (lf 1171591)) (lf 132503030833321) (lf 1892455) (lf 1089656)) (node (node (lf 10805715085) (lf 6789194530728616263694) (lf 10805715085) (lf 10805715085)) (lf 12685099180) (lf 1974385) (lf 1080977167783411742)) (node (node (lf 33537319477269) (lf 7010591492808599076886) (lf 33537319477269) (lf 33537319477269)) (lf 8043708269824413548682) (lf 3260681) (lf 1144034160575987764)) (node (node (lf 15637881001) (lf 7231952430489609371686) (lf 15637881001) (lf 15637881001)) (lf 120960776175764) (lf 3473755) (lf 139653010145376))) (node (node (node (lf 1646745) (lf 990893082486964236) (lf 1646745) (lf 1646745)) (lf 34638441930791) (lf 1080992019110232232) (lf 139646432870428)) (node (node (lf 10182836929063844724740) (lf 5903651739295679725588) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 140200551866543) (lf 974947) (lf 1144008871808237612)) (node (node (lf 10551816850933027127318) (lf 990879889286758426) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 130306960629901) (lf 3473695) (lf 113262180548666)) (node (node (lf 97318390292645) (lf 990895284463042616) (lf 97318390292645) (lf 97318390292645)) (lf 15101272265) (lf 3482023) (lf 7896134317226884448332)))) (node (node (node (node (lf 286739) (lf 846777891659677752) (lf 286739) (lf 286739)) (lf 91276186993368266130636814) (lf 15101255887) (lf 3383707)) (node (node (lf 918813498284261508) (lf 6936651389728249266190) (lf 918813498284261508) (lf 918813498284261508)) (lf 101717040758936) (lf 7584194661) (lf 1035947767908483100)) (node (node (lf 10268893333) (lf 990895282047123476) (lf 10268893333) (lf 10268893333)) (lf 8486466154191170060422) (lf 13872496543862660726840) (lf 102266258800686)) (node (node (lf 56628540203047) (lf 6936714450018637217824) (lf 56628540203047) (lf 56628540203047)) (lf 1712209) (lf 3359035) (lf 123158993305676))) (node (node (node (lf 106501) (lf 6936642381429482881036) (lf 106501) (lf 106501)) (lf 8781505959783715651750) (lf 15101304993) (lf 12214902838)) (node (node (lf 3288473615) (lf 6936696425724523053070) (lf 3288473615) (lf 3288473615)) (lf 1548349) (lf 8523735119) (lf 13825064990)) (node (node (lf 120409073868947) (lf 6936696430122569564182) (lf 120409073868947) (lf 120409073868947)) (lf 1663051) (lf 8523751521) (lf 102262903357492)) (node (node (lf 3825606697) (lf 990900780410650656) (lf 3825606697) (lf 3825606697)) (lf 8855446076609906933904) (lf 3244369) (lf 14362280022))) (node (node (node (lf 598033) (lf 7010483400919983849484) (lf 598033) (lf 598033)) (lf 1080961228892078224) (lf 131407277777095) (lf 1089660)) (node (node (lf 14027071633) (lf 7010591488410552565774) (lf 14027071633) (lf 14027071633)) (lf 1564735) (lf 132507192074449) (lf 1144031961552699422)) (node (node (lf 10478020867438799962124) (lf 990895282181341206) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 12249124497688531386436) (lf 3244303) (lf 112162400469046)) (node (node (lf 3959808043) (lf 990895283255083046) (lf 3959808043) (lf 3959808043)) (lf 12618104419557713788950) (lf 3514795) (lf 1015908))) (node (node (node (lf 9597722763) (lf 990896381021896716) (lf 9597722763) (lf 9597722763)) (lf 93696104730989123407855638) (lf 893003) (lf 1080966172666970140)) (node (node (lf 84022336846697872777953286) (lf 7674539170375017906196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139650796044462) (lf 811059) (lf 112161729380396)) (node (node (lf 18144022470681) (lf 990888685379911706) (lf 18144022470681) (lf 18144022470681)) (lf 8707854109071898132620) (lf 3277089) (lf 12483231802)) (node (node (lf 130304007577765) (lf 990900782021263416) (lf 130304007577765) (lf 130304007577765)) (lf 1558312547387064346) (lf 3473779) (lf 8855401037858544992332)))) (node (node (node (node (lf 1204357) (lf 5534662810227242549260) (lf 1204357) (lf 1204357)) (lf 105015240155307) (lf 17114554575) (lf 3539327)) (node (node (lf 43433863667727) (lf 7674521152677973508110) (lf 43433863667727) (lf 43433863667727)) (lf 94905178124558541550665754) (lf 8389501005) (lf 131949717749788)) (node (node (lf 10805780629) (lf 990900779605344276) (lf 10805780629) (lf 10805780629)) (lf 5436416069) (lf 1007675) (lf 119858445107246)) (node (node (lf 6715398561535624495238) (lf 7674638256163890004000) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 101553310987325458780586000) (lf 3506491) (lf 13691224140))) (node (node (node (lf 1155205) (lf 990874390789013516) (lf 1155205) (lf 1155205)) (lf 1450033) (lf 123709890961569) (lf 13825531982)) (node (node (lf 5435957261) (lf 7674566188674247294990) (lf 5435957261) (lf 5435957261)) (lf 33539064438813) (lf 17114734831) (lf 819230)) (node (node (lf 119859250946186) (lf 7674566193072293806102) (lf 119859250946186) (lf 119859250946186)) (lf 13893214411) (lf 8121098337) (lf 15033172020)) (node (node (lf 11879653543) (lf 6789149506826970382372) (lf 11879653543) (lf 11879653543)) (lf 1810649) (lf 3473751) (lf 131956025983066))) (node (node (node (lf 1187973) (lf 6936714439023520940044) (lf 1187973) (lf 1187973)) (lf 3959873587) (lf 130857387475110) (lf 17046683655)) (node (node (lf 3422724115) (lf 7010609502809062080526) (lf 3422724115) (lf 3422724115)) (lf 34638576082975) (lf 132507057856689) (lf 8053882910)) (node (node (lf 34636831121435) (lf 6493974574551758274586) (lf 34636831121435) (lf 34636831121435)) (lf 114912724082829) (lf 3277079) (lf 123157516910646)) (node (node (lf 12550791339) (lf 8560118009296671146032) (lf 12550791339) (lf 12550791339)) (lf 119311441649815) (lf 3408231) (lf 15436054630))) (node (node (node (lf 10403045515) (lf 990910674673270796) (lf 10403045515) (lf 10403045515)) (lf 105015777091735) (lf 811083) (lf 14630469660)) (node (node (lf 963853893275631750) (lf 7010483405318030360596) (lf 963853893275631750) (lf 963853893275631750)) (lf 13356277955) (lf 8121147479) (lf 123156845821996)) (node (node (lf 10805772432) (lf 7231970438291049119770) (lf 10805772432) (lf 10805772432)) (lf 12322920481182758551622) (lf 3440941) (lf 8855364999165921312826)) (node (node (lf 6936768500368374268044) (lf 990896384243122236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14832853195) (lf 3424633) (lf 9371927886321861476428)))) (node (node (node (node (lf 1204359) (lf 6493893502061884063756) (lf 1204359) (lf 1204359)) (lf 105015240155279) (lf 139652608213198) (lf 113258757996574)) (node (node (lf 783705509597364358) (lf 6936669404126758780942) (lf 783705509597364358) (lf 783705509597364358)) (lf 105016045559963) (lf 16175177901) (lf 1080959575597105182)) (node (node (lf 14563942553) (lf 6789095455934860443670) (lf 14563942553) (lf 14563942553)) (lf 7047094345) (lf 14093884496544902529086) (lf 11677958190)) (node (node (lf 8486322024707295297670) (lf 990893083829141536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 132506252353743) (lf 3260743) (lf 13825245262))) (node (node (node (lf 122887) (lf 6936669403027247153164) (lf 122887) (lf 122887)) (lf 11216124826914795094032) (lf 57731139018789) (lf 1089636)) (node (node (lf 9731956877) (lf 6789149494732342476814) (lf 9731956877) (lf 9731956877)) (lf 68723570810925) (lf 16040911023) (lf 1015838)) (node (node (lf 15944730714125) (lf 6936723451720333836310) (lf 15944730714125) (lf 15944730714125)) (lf 14698537163) (lf 3383707) (lf 983092)) (node (node (lf 12416524453) (lf 6789194543922755797030) (lf 12416524453) (lf 12416524453)) (lf 1777813) (lf 3342681) (lf 15033204832))) (node (node (node (lf 1253521) (lf 7674638245168773726220) (lf 1253521) (lf 1253521)) (lf 33538661720085) (lf 66528037642343) (lf 1035922479140667420)) (node (node (lf 10403111059) (lf 7674728318260832927758) (lf 10403111059) (lf 10403111059)) (lf 69823216672799) (lf 8892402629997261095088) (lf 95669054717996)) (node (node (lf 17044242358287) (lf 7231844337501482516506) (lf 17044242358287) (lf 17044242358287)) (lf 114912724033677) (lf 3490077) (lf 12214796342)) (node (node (lf 26941055082509) (lf 990910677089189936) (lf 26941055082509) (lf 26941055082509)) (lf 12691792317210438467608) (lf 3391851) (lf 139654083887216))) (node (node (node (lf 13624369291) (lf 6789068429939049660430) (lf 13624369291) (lf 13624369291)) (lf 104465886920854) (lf 1958125) (lf 16107044892)) (node (node (lf 1677910037) (lf 990883187419037716) (lf 1677910037) (lf 1677910037)) (lf 13758963909) (lf 8523800631) (lf 139649520484396)) (node (node (lf 11208532131) (lf 7674701303260138422298) (lf 11208532131) (lf 11208532131)) (lf 114912858300559) (lf 3260721) (lf 8855419042361449857082)) (node (node (lf 8707709974640019669132) (lf 8560262131081817030716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15101305051) (lf 3375485) (lf 981897976786665550))))) (node (node (node (node (node (lf 548869) (lf 1144034160576266330) (lf 548869) (lf 548869)) (lf 34637904994319) (lf 15101288663) (lf 3506557)) (node (node (lf 42334217805837) (lf 5903633721598635327502) (lf 42334217805837) (lf 42334217805837)) (lf 12416630952) (lf 1663147) (lf 1080977167783411740)) (node (node (lf 5972893717) (lf 7010609506107596963860) (lf 5972893717) (lf 5972893717)) (lf 98531217821735768226848774) (lf 8121032761) (lf 1144008871808827436)) (node (node (lf 92370051022980) (lf 990906277566218266) (lf 92370051022980) (lf 92370051022980)) (lf 16040714439) (lf 3522871) (lf 113263388508236))) (node (node (node (lf 1597587) (lf 5682263784414951669772) (lf 1597587) (lf 1597587)) (lf 131403384938639) (lf 6510223393) (lf 11543814188)) (node (node (lf 1187857) (lf 990876589946519566) (lf 1187857) (lf 1187857)) (lf 855787295844155546) (lf 8523735143) (lf 12482723870)) (node (node (lf 50029859676187) (lf 7674539171474529533974) (lf 50029859676187) (lf 50029859676187)) (lf 14027399365) (lf 8523849825) (lf 12214255668)) (node (node (lf 3288670245) (lf 7674701306558673305632) (lf 3288670245) (lf 3288670245)) (lf 132506252353681) (lf 3440975) (lf 139651802185806))) (node (node (node (lf 1237127) (lf 6493974566855176880140) (lf 1237127) (lf 1237127)) (lf 132503030833297) (lf 108203214782563847118798918) (lf 983047)) (node (node (lf 11879456909) (lf 6936768483318561112078) (lf 11879456909) (lf 11879456909)) (lf 1548474) (lf 7584161873) (lf 981902372551442462)) (node (node (lf 33537319477261) (lf 990893083158052886) (lf 33537319477261) (lf 33537319477261)) (lf 1679437) (lf 3293449) (lf 131949717749812)) (node (node (lf 1400875) (lf 990893084231794726) (lf 1400875) (lf 1400875)) (lf 1761367) (lf 3490139) (lf 15435874404))) (node (node (node (lf 1646761) (lf 7674692288364302270476) (lf 1646761) (lf 1646761)) (lf 34638441930775) (lf 131957033337000) (lf 12214255644)) (node (node (lf 83572884127876) (lf 6789095454835348815892) (lf 83572884127876) (lf 83572884127876)) (lf 140200551833775) (lf 974931) (lf 100067101294636)) (node (node (lf 10551816850933027127310) (lf 990882088310046746) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 8707854109071898132676) (lf 3490079) (lf 119859250413626)) (node (node (lf 103915728511147) (lf 8560136028093227171896) (lf 103915728511147) (lf 103915728511147)) (lf 15101272217) (lf 3359091) (lf 8855365009061525962828)))) (node (node (node (node (lf 548883) (lf 972878681226281016) (lf 548883) (lf 548883)) (lf 91277957943850287122169870) (lf 17114603735) (lf 3408255)) (node (node (lf 7527046280383705464964) (lf 7010438366023221690382) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12416516248) (lf 8389533805) (lf 1080983764853276700)) (node (node (lf 10805780631) (lf 8560136008302017871892) (lf 10805780631) (lf 10805780631)) (lf 8486466157489772093574) (lf 1024123) (lf 112161863598126)) (node (node (lf 88858040197222780681601030) (lf 990882088712699936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 44535523156041) (lf 3391803) (lf 126457528238156))) (node (node (node (lf 172037) (lf 7010429357724455305228) (lf 172037) (lf 172037)) (lf 8781505959783715651726) (lf 15101272273) (lf 12483338298)) (node (node (lf 5435957263) (lf 7010483402019495477262) (lf 5435957263) (lf 5435957263)) (lf 33539064504365) (lf 8523735087) (lf 14362001438)) (node (node (lf 102264984453258) (lf 7010483406417541988374) (lf 102264984453258) (lf 102264984453258)) (lf 5302231115) (lf 8389599345) (lf 13825065012)) (node (node (lf 7046832169) (lf 990906277968871456) (lf 7046832169) (lf 7046832169)) (lf 8855446076609772716176) (lf 3342673) (lf 14362312790))) (node (node (node (lf 79791760605869320014184452) (lf 7674566187574735667212) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 3691421747) (lf 128108608413863) (lf 1106044)) (node (node (lf 14027202705) (lf 7674674275065304383502) (lf 14027202705) (lf 14027202705)) (lf 34638576148527) (lf 132507192074417) (lf 1080983764853276702)) (node (node (lf 10478020865789331144716) (lf 7674701301061115166742) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12249124497688531386380) (lf 3227925) (lf 113261912113206)) (node (node (lf 11745468587) (lf 990896382766727206) (lf 11745468587) (lf 11745468587)) (lf 12618104419007622332438) (lf 3375461) (lf 17046683748))) (node (node (node (lf 10403029131) (lf 990899679556829196) (lf 10403029131) (lf 10403029131)) (lf 93696104703966975552176150) (lf 892971) (lf 13690830876)) (node (node (lf 84023517438318590189256710) (lf 990876590349172756) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 139650796011694) (lf 679987) (lf 113261241024556)) (node (node (lf 18144022470673) (lf 6936804518712649908250) (lf 18144022470673) (lf 18144022470673)) (lf 8707854109071898083468) (lf 3227943) (lf 12483264570)) (node (node (lf 103915728511117) (lf 990906279579484216) (lf 103915728511117) (lf 103915728511117)) (lf 1558312547386998810) (lf 3506547) (lf 963882478765523020)))) (node (node (node (node (lf 1335429) (lf 5682236762817187397644) (lf 1335429) (lf 1335429)) (lf 97318524510351) (lf 17114521807) (lf 1089564)) (node (node (lf 81604190059559036492267526) (lf 990874390923231246) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 94905178124558541550600218) (lf 8389500973) (lf 11543085086)) (node (node (lf 12416393365) (lf 990906277163565076) (lf 12416393365) (lf 12416393365)) (lf 5973286981) (lf 8389500989) (lf 126455514972206)) (node (node (lf 8486285992611741450374) (lf 990888685782564896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 101553901350691461298454544) (lf 3522875) (lf 139651667968076))) (node (node (node (lf 1220741) (lf 5903651734897633214476) (lf 1220741) (lf 1220741)) (lf 62125695688749) (lf 1013430876934635680) (lf 14362402902)) (node (node (lf 3288604689) (lf 990879888481452046) (lf 3288604689) (lf 3288604689)) (lf 68723570860077) (lf 16175194319) (lf 15435874334)) (node (node (lf 18143888236565) (lf 7969714098252183502870) (lf 18143888236565) (lf 18143888236565)) (lf 14698520779) (lf 3195139) (lf 819252)) (node (node (lf 12416524455) (lf 6936768495413189017636) (lf 12416524455) (lf 12416524455)) (lf 14832836757) (lf 3490135) (lf 14630715482))) (node (node (node (lf 1253509) (lf 990882087370522636) (lf 1253509) (lf 1253509)) (lf 33538930286629) (lf 1908841) (lf 17046757502)) (node (node (lf 1812127763) (lf 7674692289463813898254) (lf 1812127763) (lf 1812127763)) (lf 69823216705583) (lf 132507057660081) (lf 1080990361923141662)) (node (node (lf 18144022421519) (lf 6789122479731647971354) (lf 18144022421519) (lf 18144022421519)) (lf 112713566560397) (lf 3293463) (lf 12214632502)) (node (node (lf 11745452171) (lf 990895283926171696) (lf 11745452171) (lf 11745452171)) (lf 14430036119) (lf 3424615) (lf 139653412798566))) (node (node (node (lf 11476787339) (lf 1044956069225103372) (lf 11476787339) (lf 11476787339)) (lf 104465954168998) (lf 811051) (lf 15033171996)) (node (node (lf 963870386017198214) (lf 7674566191972782178324) (lf 963870386017198214) (lf 963870386017198214)) (lf 13624729795) (lf 8121147447) (lf 11543543852)) (node (node (lf 15033704600) (lf 7674692296060883664922) (lf 15033704600) (lf 15033704600)) (lf 12322920481182758551566) (lf 3457327) (lf 8855401027962940342330)) (node (node (lf 8707709976289488486564) (lf 7969930291925018607676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832853147) (lf 3449251) (lf 1144026463994675276)))) (node (node (node (node (lf 1204363) (lf 6789041407241773760524) (lf 1204363) (lf 1204363)) (lf 131404458762415) (lf 1843297) (lf 117656804573214)) (node (node (lf 927820697673220230) (lf 7010456380421731205134) (lf 927820697673220230) (lf 927820697673220230)) (lf 103916399583387) (lf 15906480301) (lf 426014)) (node (node (lf 14564139161) (lf 6936669408524805292054) (lf 14564139161) (lf 14564139161)) (lf 7047159881) (lf 17114718399) (lf 139649654702126)) (node (node (lf 2751782949) (lf 7010609512704666730528) (lf 2751782949) (lf 2751782949)) (lf 132505178595473) (lf 3342663) (lf 126457662455886))) (node (node (node (lf 188423) (lf 7010456379322219577356) (lf 188423) (lf 188423)) (lf 11216124826914660876304) (lf 13134568226422340206660) (lf 15436128358)) (node (node (lf 10805715087) (lf 6936723447322287325198) (lf 10805715087) (lf 10805715087)) (lf 68723570810909) (lf 17114718415) (lf 17046683678)) (node (node (lf 33537051025429) (lf 990883187553255446) (lf 33537051025429) (lf 33537051025429)) (lf 13893197963) (lf 3178761) (lf 1015860)) (node (node (lf 15637749925) (lf 990888686185218086) (lf 15637749925) (lf 15637749925)) (lf 1810629) (lf 3359067) (lf 131956428636256))) (node (node (node (lf 1384593) (lf 990888684440387596) (lf 1384593) (lf 1384593)) (lf 11363464596172608782372) (lf 66528037642341) (lf 11677319196)) (node (node (lf 1220629) (lf 990910674807488526) (lf 1220629) (lf 1220629)) (lf 69823216607263) (lf 1085498367919390896) (lf 837764092583641132)) (node (node (lf 34636696870935) (lf 7305631313796454940698) (lf 34636696870935) (lf 34636696870935)) (lf 121510062301325) (lf 3522845) (lf 12214829110)) (node (node (lf 33538393350157) (lf 1044956071641022512) (lf 33538393350157) (lf 33538393350157)) (lf 103972048137830297584074776) (lf 3441003) (lf 1015928))) (node (node (node (lf 7453250302387237781643) (lf 6936642382528994508814) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1515577) (lf 1941707) (lf 983068)) (node (node (lf 2214797335) (lf 990888684977258516) (lf 2214797335) (lf 2214797335)) (lf 918844288368394372) (lf 7986798679) (lf 9371864818334892130348)) (node (node (lf 1351717) (lf 990896381961420826) (lf 1351717) (lf 1351717)) (lf 114912858267791) (lf 3309873) (lf 981886981670387770)) (node (node (lf 8707709976289488437388) (lf 1044956072446328892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 123709890977997) (lf 3391869) (lf 8855473100950141190230))))) (node (node (node (node (node (lf 155659) (lf 139646433460324) (lf 155659) (lf 155659)) (lf 25841409253391) (lf 15101288655) (lf 3539325)) (node (node (lf 112711552868493) (lf 6124994650483552600078) (lf 112711552868493) (lf 112711552868493)) (lf 12416630936) (lf 130857723052202) (lf 981902372551442460)) (node (node (lf 3825475609) (lf 7674692292762348781588) (lf 3825475609) (lf 3825475609)) (lf 7896134315035445444742) (lf 8120901689) (lf 11677368366)) (node (node (lf 94569074278532) (lf 990910675612794906) (lf 94569074278532) (lf 94569074278532)) (lf 13893165199) (lf 3227961) (lf 117661435084876))) (node (node (node (lf 1597603) (lf 5903624713299868942348) (lf 1597603) (lf 1597603)) (lf 131404458745999) (lf 15101305049) (lf 11678031918)) (node (node (lf 1140973581) (lf 6493974567954688507918) (lf 1140973581) (lf 1140973581)) (lf 103366643761306) (lf 7449927759) (lf 1080966172666970142)) (node (node (lf 50031738724379) (lf 990876590483390486) (lf 50031738724379) (lf 50031738724379)) (lf 15638012101) (lf 8523817073) (lf 12482723892)) (node (node (lf 3825541157) (lf 990896382364074016) (lf 3825541157) (lf 3825541157)) (lf 8265082710607389065360) (lf 3457359) (lf 119861129461846))) (node (node (node (lf 1368199) (lf 6789122472035066576908) (lf 1368199) (lf 1368199)) (lf 797232803100295312) (lf 108203214782563847118798886) (lf 1106040)) (node (node (lf 14026940557) (lf 990888684574605326) (lf 14026940557) (lf 14026940557)) (lf 12685099180) (lf 7584161841) (lf 1080981565829988382)) (node (node (lf 33537050976269) (lf 7010609507207108591638) (lf 33537050976269) (lf 33537050976269)) (lf 44535388872717) (lf 3326217) (lf 139646433460276)) (node (node (lf 3154485291) (lf 8560118003799113007142) (lf 3154485291) (lf 3154485291)) (lf 48934106488855) (lf 3539291) (lf 16107044964))) (node (node (node (lf 7379454317793767374980) (lf 7969840193544191967244) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 31339772698647) (lf 893027) (lf 981884780365135900)) (node (node (lf 1237015) (lf 6936669407425293664276) (lf 1237015) (lf 1237015)) (lf 105015844192430) (lf 974899) (lf 102266124582956)) (node (node (lf 10551816850382935736334) (lf 990883187821690906) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 8117504253868195217548) (lf 3522847) (lf 126456320278586)) (node (node (lf 97318390292621) (lf 990896383974686776) (lf 97318390292621) (lf 97318390292621)) (lf 1008925627905540248) (lf 3391859) (lf 927853681746493516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 120958627897400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 91277957943850287122137102) (lf 17114603727) (lf 3473791)) (node (node (lf 918828891447050372) (lf 7231799294908138962958) (lf 918828891447050372) (lf 918828891447050372)) (lf 1531963) (lf 8389501029) (lf 1080990361923141660)) (node (node (lf 12416393367) (lf 990896381558767636) (lf 12416393367) (lf 12416393367)) (lf 5436416071) (lf 1040507) (lf 113261375242286)) (node (node (lf 88859811120685952419553286) (lf 990883188224344096) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 62127843434573) (lf 3440955) (lf 131955086458956))) (node (node (node (lf 303109) (lf 7674512144379207122956) (lf 303109) (lf 303109)) (lf 8781505959783715618958) (lf 15101272225) (lf 13691297868)) (node (node (lf 2214731789) (lf 7231844330904412749838) (lf 2214731789) (lf 2214731789)) (lf 33539064504349) (lf 7449731119) (lf 14630469662)) (node (node (lf 119857170497674) (lf 7231844335302459260950) (lf 119857170497674) (lf 119857170497674)) (lf 6107537483) (lf 8389599329) (lf 14362001460)) (node (node (lf 7046897705) (lf 990910676015448096) (lf 7046897705) (lf 7046897705)) (lf 6107619411) (lf 3408215) (lf 139652339056726))) (node (node (node (lf 1187975) (lf 7969714092754625363980) (lf 1187975) (lf 1187975)) (lf 3959857203) (lf 130857454854342) (lf 17046683653)) (node (node (lf 7674638256168252850316) (lf 7969822180245194080270) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34638576148511) (lf 132507191877809) (lf 119854821228574)) (node (node (lf 18144022454295) (lf 990896381692985366) (lf 18144022454295) (lf 18144022454295)) (lf 12249124496039062568972) (lf 3162391) (lf 117659958689846)) (node (node (lf 11611234467) (lf 7969822198936891752496) (lf 11611234467) (lf 11611234467)) (lf 14564384967) (lf 3424613) (lf 131956831289446))) (node (node (node (lf 11476770955) (lf 990900779068473356) (lf 11476770955) (lf 11476770955)) (lf 93696104730988573316399126) (lf 909387) (lf 13825064988)) (node (node (lf 84023517546404981246148614) (lf 6789122476433113088020) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 5033746499) (lf 13651140118577370775602) (lf 117659287601196)) (node (node (lf 53328528793629) (lf 990893083426488346) (lf 53328528793629) (lf 53328528793629)) (lf 1695823) (lf 3260711) (lf 139650460008506)) (node (node (lf 130304007577741) (lf 990910677626060856) (lf 130304007577741) (lf 130304007577741)) (lf 12765696388194831515674) (lf 3539315) (lf 9371909871923351961676)))) (node (node (node (node (lf 1597573) (lf 5903597691702104670220) (lf 1597573) (lf 1597573)) (lf 105015240155303) (lf 123159933796558) (lf 1105948)) (node (node (lf 81605370651179753903570950) (lf 5903651735997144842254) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 94905178115550791936065562) (lf 7315497005) (lf 94566053412894)) (node (node (lf 14563877013) (lf 990910675210141716) (lf 14563877013) (lf 14563877013)) (lf 7047028805) (lf 1711436586065690684) (lf 131953073193006)) (node (node (lf 8486322021408760414342) (lf 6936804522011184791584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 101553901350691461164236816) (lf 3350935) (lf 117661569302606))) (node (node (node (lf 1351813) (lf 6493947545257412608012) (lf 1351813) (lf 1351813)) (lf 11215841098488869093392) (lf 827491) (lf 15033475168)) (node (node (lf 5436088337) (lf 6936714440123032567822) (lf 5436088337) (lf 5436088337)) (lf 68723570860061) (lf 16175194287) (lf 16107044894)) (node (node (lf 18143888236557) (lf 990879889018322966) (lf 18143888236557) (lf 18143888236557)) (lf 13758980235) (lf 3416479) (lf 15435874356)) (node (node (lf 15637749927) (lf 990893084097576996) (lf 15637749927) (lf 15637749927)) (lf 1777861) (lf 3178841) (lf 14630748250))) (node (node (node (lf 1384581) (lf 990883186882166796) (lf 1384581) (lf 1384581)) (lf 33538930286613) (lf 62129454243941) (lf 245788)) (node (node (lf 10134659219) (lf 990895281644470286) (lf 10134659219) (lf 10134659219)) (lf 69823216705567) (lf 1085498367919587536) (lf 131949717749790)) (node (node (lf 34636831121431) (lf 6936696432321592819738) (lf 34636831121431) (lf 34636831121431)) (lf 121509793849485) (lf 3326231) (lf 126456051843126)) (node (node (lf 12550758563) (lf 990896383437815856) (lf 12550758563) (lf 12550758563)) (lf 118761685827734) (lf 3457383) (lf 16107110512))) (node (node (node (lf 13624270987) (lf 5682263785514463297550) (lf 13624270987) (lf 13624270987)) (lf 104465954168982) (lf 614443) (lf 819228)) (node (node (lf 963870385950048390) (lf 990879888884105236) (lf 963870385950048390) (lf 963870385950048390)) (lf 1613893) (lf 8523800679) (lf 11543707692)) (node (node (lf 15033704592) (lf 7969840201240773361690) (lf 15033704592) (lf 15033704592)) (lf 12322920480632667160590) (lf 3178801) (lf 963872582892437562)) (node (node (lf 8707655931444491223180) (lf 990906279847919676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14698504347) (lf 3187075) (lf 1144026463994871884)))) (node (node (node (node (lf 1335435) (lf 7674485122781442850828) (lf 1335435) (lf 1335435)) (lf 131403519221903) (lf 6510288977) (lf 119855827861534)) (node (node (lf 7600842263877932630150) (lf 7231817309306648477710) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 105015911211163) (lf 1957999) (lf 131948911951902)) (node (node (lf 7969822190145161576596) (lf 7010456384819777716246) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 13490512069) (lf 17114710206) (lf 927837189072076846)) (node (node (lf 3288670247) (lf 7674692299359418548256) (lf 3288670247) (lf 3288670247)) (lf 132506252353741) (lf 3375437) (lf 131955220676686))) (node (node (node (lf 319495) (lf 7674539165976971395084) (lf 319495) (lf 319495)) (lf 132503030849709) (lf 13134568226422340206628) (lf 15436144742)) (node (node (lf 11879456911) (lf 7010510423617259749390) (lf 11879456911) (lf 11879456911)) (lf 68723570745373) (lf 17114718383) (lf 112158239719454)) (node (node (lf 33537051025421) (lf 6936768487716607623190) (lf 33537051025421) (lf 33537051025421)) (lf 14698504387) (lf 3211529) (lf 17046683700)) (node (node (lf 12416589993) (lf 8560081975002093977638) (lf 12416589993) (lf 12416589993)) (lf 1810581) (lf 3391835) (lf 15033368672))) (node (node (node (lf 1646737) (lf 6936804511016068513804) (lf 1646737) (lf 1646737)) (lf 11363464596172608782356) (lf 132506789404873) (lf 426012)) (node (node (lf 29139004465171) (lf 6789077440436839301140) (lf 29139004465171) (lf 29139004465171)) (lf 105015911309487) (lf 1085498367650955440) (lf 11543150636)) (node (node (lf 34636696870927) (lf 7674566195271317061658) (lf 34636696870927) (lf 34636696870927)) (lf 130306155323533) (lf 3359007) (lf 139650191573046)) (node (node (lf 90673421238059478307651620) (lf 7010609525898806263864) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12691900407449987383320) (lf 3457387) (lf 17046683768))) (node (node (node (lf 1155085) (lf 7674512145478718750734) (lf 1155085) (lf 1155085)) (lf 66524279136309) (lf 1941675) (lf 1015836)) (node (node (lf 3825410071) (lf 6936804515414115024916) (lf 3825410071) (lf 3825410071)) (lf 1630279) (lf 7986798647) (lf 9371909854331165917228)) (node (node (lf 55528894308389) (lf 990899680496353306) (lf 55528894308389) (lf 55528894308389)) (lf 14027448463) (lf 3424565) (lf 102262903701562)) (node (node (lf 1433647) (lf 990910678565584966) (lf 1433647) (lf 1433647)) (lf 14832853197) (lf 3416479) (lf 117656066654294))))))
set_option maxRecDepth 524288 in
private def p15444 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17ce0208a9e87e3144c1f8459f8a22167a2f8c1c9154917be0218a9c8bdb24bc5374469806628ea233c46908cd17ae27e8a608bcb144c50745e382862a0a2edc5130bb5178601e8a768bbf06fc539450f8a1e2a122eec10f14790b361668a428b9706ec14142958a260a5221ec4370879111621c844481df00f407740ed807a03b2075c03d01d5038e01680e2812b00ec04a40978076025a0c6c03f0319063e01f818e8b37144c504430380820c0a182c0410609151630585448abf182c2af456f8bc215ba2bdc5e10af516662f0859a8adb17c42b645518be215422a6c5f10a9916162cc85848acf16642b3455d8b3215722dac5cb0b6915962e585648ab7172c2ad45c98bc6177a2ddc5f50be515fe2fa857e8b2f165c2dd45ad8b2e16b22cec5970b3915f62e4857c801f17e400744ef8bde13ba2dfc5ed09dd151e2f584ee8a8b179427744798bba11e2026c547009914fe2a2804c8a7b14fc02645358a7a0132007c535001d139e16b8129052613b4287829508ee139c238851b0c1a17fc2df83ee8523144c14842998a260a62149c51305250a5e28982968a2f143428b451b8a1e146a1f6c51107d90fa628883e887d714441f543ef8a220fba21fc437087d110621b8440952f012454b4a9580862a521cec49b0739162e24c858a8b2b07342ca4a21836228820cbc047032d0226062808894b3011452c4a33809228ca514c03514510c2e0db830a945f00d45174193808e064a0cac0470329066e023819a86130124184430780920c1a186c049061906660238198811f00cc047408b8066022a072c03501c9027e021809e8147010c05140f3808a03ca07bc04501ed03d602280f48143010c050409b8086026a04ec04301390236019808c812300cc04840f1808a03c20c1c0370305061601b8184830f00dc0c342fd80720bf21bdc04306f5201628688048b9f126c2e74aa5856a2a8e0948a1d140d2a862b88280953f02e41878132953b026c03a8077090d2a6e204813095330fd409849f593ea267c20f89a093eb109421189f48b53009400e83428323143c25583750a3606442d4437b81820dec54a4a9785ea0c2254ac0770139077e248818103bd2016288850f10090e76122839c952721ac4878141134d2a4609a814110852a3e497802301b6065413d495b8fa60c043d6492f808a011c13d4879912e205c09d8878915f22bc497815b12b52a364b1893702b622d2488c91112fe04ec436458b896a0e6426e439d896a0e7426e4447887212a427f818b088d14ee29d858a9517212447345db8396176a544c4b507361372543c2e113652a161d783ea8b4f178c2d348499506212409d8956950704d40a0883a8b9f00cc01b823f039a07da2b9c5cf0bea15ca540c48309b929fe2ba8590942f285c27749c3896a0e6c26b4231896e074c16f8230936712cc28f443b806e00e44d989c70876270a2eac4b108a116962ea85f50b4917462f185d094fb0b6c3a445418be215040264133872a04cc02642d58d320b5435245f78b9e17d430045b78b6e153e2fb854e94f7175c2e14a798ad205c2539c11914e5179e2ff85e709dd1b9e53c86e705621b7a53cc2b505761c9a53bc0d101d9161e11d82810af3161c2bc4a75874a019a2c0c5f50b0117a62fa85e909dd15262fb854894e703240334a718196019a1efc3df0a8701342a185b8826715042f885aa826304cc00e81308b2b08fc25b822c87e30a542ca83f094df09ec13a80db021e03ca528c4bf14a116562ca85990b8d29b625c851e84df14041374a6b8b820f342d8c5f50b6129a62e585a894cf16642ca45d78bc6175a532c51304a60b3c1484a63942a17ea522c439148909be074826e94c30c042224a5f837e0a321ffc33507fe0fe22fec5430099162624283f88b0f17c42c345718b9216221e5c3af079514ee29d85708bbf177c23c433b89360cec52945378a6e17f252ec49b073e0daa52dc1d3090d16f630585bc94b3036c07b4a578382091a52ac49b0591294e25a848686730cf419c8028889310e42244a5185c6147a527c2e50a3d17160d98217048d14e629c85c4949b17fc2df4a13942616fa525c025025d16862f185a0949312745184a478bea1752143c28708f1291618084489487072c12982988b3f0fa41a685bd0c16167a520c5bd0c1617ea2bac5e30ae9065e0c984bb032d28860238193097628822a1c5e10a8528fe01b81b102f6061251ec2730505022601981ed011128ee25b80910112126403881d5090d28e621884dc946f00d408a806686171134191830a946b011c0e681cf032928ce1c082f5060d28c60e884868617011c1854a2f81b20392516c12d025e0a7c515c3f7090d28a606c811501c9289e19a84868617065c013830a944b04640b94a2380660222510c1b1008e05ec0cb458d808e06cc0cc45618b1a17fc2b04a1f8a1a0fb42de853b0bf6145a50ec50d0b16164c29d85390bf617141f6846b0a2d286e169809302c9286628784fb05b6146a233c46708da13bc1488a178bd217d42c74a158c16162a509c5370c19078624b81e094230cd41fc4a0f82520a62506c60d141717fc2c641e1810a07822edc24f05210a1e2ff85da850b0a1c03082849413094c14b4a078a2204a414a46098c1618220c8c5390c2105de25d819108a505d60ba805b02ed281602d80610495) (q (ReplayFast.packedGroup 6 0x2d5603d8079090d0d6e063835a96a712d41998b518932121a1a5c493065e0d2a538c10d14e12d3e23b84710b4e175c1b984c50889085610a8b4d817e17ba2a2ca69049a1512251c32106110f9e0898172845f017c1f34229845e120c114420d894608325a3cb4702c92d2e05e8a609693043454783f8968f15943084b4581862d0e0368a228bfb0f5407945b98bfa16e41ee4b4180c201740b94b3f86a6022a59ec32106fa0c1a59dc42b02e92c7e0638b1e96730dfc060809c966f10bc0ba41fd86fa02720f9c1f308fe07f259ac0c301150c0e1878302966712f428f4b3180d602ec045435b86b6022a597c5e70ba61122596c06f00e2121a088c3d102212c260d88b08812f0dc404b4a0b8936282a088c111151d087e01980c300cd085610a821f090d2cae1e380ec9653016c03183ab09320e9a54bc323089a2a5a593c38315292c961c383069647007c04d40058b3217f4002830294f302d453c482580620c542fe45e38bc6209409c882a964307d40fd80c501151f1622d87c4963f0d740454b1d80d6027a58dc05d00b60a3258cc06300ca0a3258bc10d02e50f6e07685b707b52c5622b87d09623042c5884b138a920252588c0d701c92c3e045801d01c92c360de81f6954b0ebc1f54a0b848a137217ec32505f90a4e3068a0b052529e62a08a7884a32a9411b422b947e08aa0ddc1bb0309037e06f825104bd17ce1b885f296170cc41f645438a860f6a584c17b03052c1e0628a22960b114c553844e960712740fd4b01822e28ba1d0c4990742030c1b547fd89aa133c24344e18ffa28ea26fc4e108f6137a57fc499073e135a2f5c4390bd52bf626283728a8f17242a34afb83920a4257cc17b03250cfe19a833f05f90db603580bb1446022c576809b06661304563436786da11f41b34af786c60d5c24344d183ae0a9a1acc35905f9132e26884cb090d15f6193849905f908e629f857d04710f9e02d83e695a30184568400b81d6002c0c6430d86460c32563c49d158d172e08c85ca86bf0194124435386a60d7c2434af580da022a179c2f305fa0e7c2324af380f204ba578c5210a521f02577c52f0fc12bb603580bb013916760dc8184801b17f402685530b3a03bc006830295d71cf437c82ad0ed92ba608a828c84e709cc07a4a1b857a19622b0c2d30396286c2b0829495cf14943ec4a7383a20a9a152c1d10549058e53983fb02c52b960e982a68fd70dc41e6416382c61fac3ec416382c61f6a571c10d01e92b8605e80a095bf01cc0974add85ba12b428d48ad82b622b20b1c16315a610243d94ad38f7a2b4c3ec4a7382c61eca527c2bf14e51e3e170878f149d2b6e17082a295a3016c1244acf85be074c1544ac9865e0d3a547c0db01e529ae5478195003e04ba135c24d04d5293e170851e8f1f120c154416382c61f64200867b0f1e0494249832f07da14e43028a690e71058e3ec81630fb61fae29287bc8fcb060421f4745886e17a22edc2b10bb5058e3a281630ed2094c16787d9159e19ea0b1c74504c2058a3a2c7450fb112fe25f8a4e88db0b4c0e585e4852f11b414b47458fca1da40948745081a10043c787eb0cf6124c29c82b70c0a145a3a2c7e50ed204a4535851f097a12fc38b82d30e8929ae3f2876902521d6416582e50e2e072c3a284150f520ebc56485c714ce29aa3a2c7170f7a1e7c568874495b307340fc4ad7839a08b256ac0db04ed2b1e0e6848694d7281c15b867a8fcb1f643ac82e114a229b428f8483093e12f41548121158e103420087e514d6170c2d387170f9e1e7c3d4809306020dda563cad30f7929ae3f583ed082a1f9227fc331095e0dda0b1c75902c610342078ac7059629b433d87cf0f521e7c27f8125060203a41d7833114d60fb2563c401158e1d643f585c70ace294438b87a901d2059c049879e82c7058c16c8a510e2d2b4e29787d682c7058c563c1250cf5058e5638a5102c52b1e1f6833107d60ebc56941638f7a1c5c2e3856715a2058c0748ac715a71ea420a879e95a305bc33d458594260fb219cc339090d13be2c284ee959f0adc0938a1c959712545654ac995920faa566c4ab14311ff62498a4089ff13fc28087fc81e3042c0784acb8576145a564c129024a19aa2fac4af0be91fae1f683eb065e0ebc3f547e586620cbc3f24ac785b21d12532c1c9056a2992562c093095e0832561c189042115162a285fa9583094c13743cb81d214041e54abf8662024c2578374957b094c1494a1d943a0a4a3c0c11101e91d16198809307da05942b385c68e531ca43a282af0f011ca615e82b70e512aee1998416957312fc28f4ab785fa0f0a2bcc119051508f62bc823c875b016c1d64ab582460a4a559c29b02612ac603a80a2955f07441504aad80de288a2adc6050ab6052a555c2f3060d2aa625c8453089e06dc2324aa7836e064a1f4ca4d07d129a615e85168b7f14e42df45d980e6026a141c1bf050516d619883af0ba617645268a690b6a0fbc1bb815b07990f261e485b10b812a962be853e953f04540724a9d83a60a82542c07301452a0e29f857d047529de20084349483290428b4a73892a145a537c0ef0a9f153c29a4a6180e60272521c0c1014128f62d385c294770ebc507c32f07d1282619883e8925f049419783ec8c1714fc2be823c8bff123c28b45f9817e02822fac1c70b91) (ReplayFast.packedGroup 6 0x160420e86530c9e1ebc1f0800f0a8606741368293024a2be2007c4f50b2607143b78261050a1cfc03582c902fe1e5415e84930a2e180c2d086010b7609342bf825f04ba03840be87b9032e037c24d81d909861434329864f0a16203422a81a90a8a270c29e860b07621e944e7823f03da1c744308b97010205e40074197832e142c18d83170695065e18a8319069505f60e8849b0986194c32783fb080e1e940be823f03da1c74431813b12de0a6c35e82d913cd05f6196817d03b227440fb81a500fe0d3c1a68313175505fe130839f02fe1ee41fe833514ba2cac1b682ed03da1c7446889e7040a27420bfc41d057a093428686530c9e100440789ed032e097c12e80e10f9a123c0bf8545075e1ebc1f089ef0632150c05980b910c607b44e841978afe1804534848f0f9901ae39f82bd049a164c1308285038a1dbc294822913c61bec03584010f2901ae0e8849b057a278c405850d0caa19441a284930a2e180c300857f04ba05f41fd8b2f164207ec53a87b9047e090c00e806b165a065c38e82cd119227041038b970f4914a629787c284530af41268acb0c0215fc12e81810f990716130828f04521f8455e87c30a5a1f6c14285930e7e0b14294849b0d020adc12989e308020fec3ca87b90926049c28b896d0c0217ec2bf8a1504ba166c0be81c516f114a637d85290d792af61148aee8a77126429d4a6382822e1a0ebc1d716cd1f9627c8bb286d312641b4449189221f92232c05d08c91c1e29687da8b2709fc39f453b873e1372294c49514c50f6e04988d883c314ec0f0433984fe1c1a166c4b506710a4e08083da8453148411487b70a521f0416884f517760a4c53385930c261eb42058bb8852714841148bbb0cfe0b4455e82af0e7908a629085290f820b4428c828f04c219fc17486bb024608a41fe84050f5a03a44a78a5912f908a6290867f0246149c3ec85290f822ed41308293093608a438d82cd14ce184c2038acd0f450a4e290867f0a521f0427a82530df20acc20382930f452ed6578852105560b445da8407177a2ed429084f5080e1edc168867f024e2edc2c9ca670c26164c29c83af0a3611bc1f74bbd957a2eee3db81270cfd2ed629084f504a60aac3d18bb50cfd2ee65d987a2976f102c3d64bb585261aea5d9c4ab0a352ec642f8997026e25b225dc4bb08a1078e0f181eb090d2ebe2eb8446975b024c27f426b84fe09aa5b2c1d1048d299657887c28533094c14c4a1789361362148ca170521298e15a8a65142f298c28b45e5804604b22b9cb650b6511ce23b8473142e1792245c2cf04a604a423a41df891608d43f2857303bd2cd60368b34852712ac09182d70526146a2c7cb5502590ab612782ad14d606042c745cd942a17325cbc331172d2eae1c8860a9753120c0fc4ba7893607da5a3c49b03f117d62fa85c2845308fc1144071811e2d8c03883f8921304d4484410b82162d1a52dc4b714b52cae25b8b2a974b06cc123435f80be0d7a5d1c2cb13652e860918560973f0a742434b9d91b2253c0aa89a686d30e641998368906b051c41a436b873e12641fe833506d516ae25b82ec8a9b15342d5431d863a16e23f5c0e90a021fac0b34b9b863615025ccc13b10a12e5e25785c8972b011c0248452831b06342b7c56f0aa505ee0bd827895af05ec0ca443d892210f226dc4b109b527a61a389e8944304d44b74229839a08a456b8a2103e92e4e25c845088eb144c2e085c70bd2299c23a82988b6b0c042da85e087e304a419883f0972300dc01981f2971f0084012812c944f12645134b8d963628925c5c06100b6091a046c0c501192e2648588690282268a5c3c14713452e1609e89548517017402d828a86c323f44b5813b10b90d561aa8361090d2e0e4b7899b026e218a5c0cad116d52dfe19783ee96fb2cb40454b7b828605144144b79964201b40fd4b77818a02425bac8d7134605544a5499185be2a7242cc8591321292e0108a4a92a7254c09f884490b3216409b8968872701342d6839296e7017c031817296e324044b7813b10c52dbe0da819496db031c5a14b6b819205ca511c071144508a60fc8b3104512b5e0fc8b3115ad2da6010809c96cf2bec1544449894e0c042da844896cb175c22443e987d218325b1c06d011d2d8624d84dc96bf15d42c14b59950a028c03a82a6968f035c079443f891e10fa597c49b03a207d2268cafb09a12cae0e6849b090d2c761918306962712b40498b470a35167624e8b030b3a07e257dc01f004604ba57cc32f143d29d600f81cf1641214e04282b910a50e8e1d18a74956b093c1578ab494d7093c1568afa8b1f16442c785d10afe10fc282825c833329ac0cc4ae788722cba000c3110001167e197859e86430c745ac42f386420bca538c4b9160900160808004943701145384097815a025a2f5c101165514ae2958ae686b30aec50d400d837a0032194c32906b1178625385ea84e7043c139457781f61782166c513059908ee055823b162615da555c1b115f102ee05d8b1c863f0c7c5554a2182f628825aec2e105412b660a088fe942708fc56c45359426146a193c319017214d2020c0c7012100361938460800b0f1c06a80ee800301041e3800d000a00042a980ee96b703041bf8a6096b306bc084854089b7126c26d4b57818a2d0a2bdc47b090607d22b5c57b0ad5))) (q (q (ReplayFast.packedGroup 6 0x2cb459f4015807a0014188854e8017132405c8396801304041ee85b70029001e0cf800b0a9602540038009139d10fe3e8843b894a13da0d8c1b115ad00be0178638875301b409642cd8682287a017c48f005e17fa0eac2b703a900be2fb802f00621102008c01105990e8e00883a2874f004450d43998022177a014c0110051019e0088066871304044e5425f895a097a1acc09308d907760ee860a869b12cc2d5434981fe03aa1a2c2bd0ab50cf6093834c83c307240f0429185620a4218bc50d07310bd616985b484bf13e412f42c385ba284a156c48105e90966253831683fb03040fe4013867a004a0cec0a7033908d65aa8a2c8003040400041f7835629e20f2c2bf0576198a02ac055057e0af436f41d582460a520e3c98711ba056c4a8419582a2225204fc347135102661c48383090d01f61e8878080b317e41c48b4c80af0dec050809d07560e9c03a84b716a101561ac865e80a703442f5403986b62c7c1e1403780da0fd4097403589e61284180845b088a16941b94033840a080c4e64017918e230410088d8802b0404076401383aa026403e40118c96004431780170c4a173c31386290576005c01984550b9e014c02b8013049228f400a803700aa08d431d8457030218f44da84b91726147c16182e1032500ce00886290026192c31780170c4a0aec0e340178b9e014c02b8013049207dc1628b908023005c3188a37095e0cb402980590026005c1a283a90022173c04f8629006a00cc01b8039032a079446d881f117221fc1a4825b06ea168c29b85170c9507960498618832b0e3c02ac0130c81005e37d865100261904325840f0a6218da009c6290df6194402b8055051a192c31d86430026015c02c8461032a18b425985cf002a005c02c852f150e18dc20782591609065624785cf0c4e0ac40e58ba30521004e31d848f002618b40f28ba309360ab431240138c7612cc2e780550026005402b81950c7a1754227819305c217f413b41958b9e189c00a805708860654481862b04fe10ea0f2c4b3002e01645d181e50a5e18f431b844f0657103c12cc40d060d07962e786270bb6072c31d8035095211642e68625091e10dc28685910ba2172421f832b04b2121c0f284d892070b8413a443b831610ea0e3c5cf0c4e18ec3148625038e190212cc25913ca096c4814a3d8df619420f0c2b303020784535425984aa09620fbc5cf00a600cc01b8057093a074412481f6946f173c3134745849a1d122e7c5cf0df71bec3254a1f87f60fe2429c03d14dd18560c088528b9f194430c864b00aa014c009801102e6185452886430c5a04b409182b7143e0b1c2e7852d0c81287e01a8033151524b62498af8915b2564456892c91e323dc5cc896291cf20ac478813711cd08de11b8170943b1c74509c2d70e1524360f38aac84b309644864a118e7a148439d4a07878e1eaa4e7c18d01d5218605f88608ad702fc53042378ad608da4e5c3c70a85070e0e18a368d9f107c3df423b80d208ea295c5210d9d148e295852293870d740204861843617621f3c0bd07cd203e14d82c4901704a450e47c38fb6202c3e1400f801e1f7a2a2c76f0a8a1f822e6c4910b9a29aa406c1b70329202e29887e0886710cc0ba41df84ae09644dc41c7838e077a3e6c7cd084a108c50047cd935e107c4d644d988fe120c26c47bd8fc21f6c29687de8637148418d47078e0e29943df47078e0e1f7429287de8e0f2bc457745238f7a148c3e046fb8a42190a24ac4b917290e6624a83988ca71da43b6852d0ed5161e16e8b1281e3022c048849b1659035e06b80f0842309bc5af821088e306ac2c3420f94f6167a087c10f151d082e107847104150a5e14b8a688c9f0b3c56043778662020451e83768c0317ec2de8b7e8523093c14845bb89f2146a2cfc4fd0b3d13de27b851a8b6b072c5628a7f140d0a560e5829485eb114c22882f51639156e2ad8aca89cb234c4ce8155128d11be464815512810fae2de860907da0fac23784e50a35167e2538a4488f3124c5344287894e0c0421c8479050e291c2d18afd0bc1003e007875e8b37117422c87ce8723144c1c843ef875e04a41f7446d8b360fba1c8c12906620e442c885c308da13b41f7459b8b8e159c0b34593975e170a2bfc4b1160915ee24d8a128ae7079c583456d8ede151615b86808a7b10bc46e45358a421aea294c49d06c9142e4c8875c852b0b4c14a4475896e08fc29d43fd93aa235c10189ca83f304c457a81d103f10ec621583f88733071c143439183962e5a1a7c47507dd0d3615b8a1e8697126c2bd84dc866715cc1e6431b8a461f5a18bc4fd0b690c4e06683a8852714c43df426d87fa284212fc5350a1d097658384dc80e701cc0964229873e0d9a103c497010a167a0d4c5a706ed002e2a8856d001506760348094832f07a4584417f83da2d5a0bec32f092e02141a68313159105e60898a2e81c30ccc1cc8364801f003c3f040df803a020e02d80e4801f1a04007870681030ebc504406b8932296a007c529038a1dbc03582c90e7e0af4126859304c20a1427a817f0f2a124c28b86030c0216842bf825f04ba03840be87b9065e13843d7800f01060d341c8840b0f49003e27a8593038a1dbc13082850e7e01ac164817f0f2a0af424985170c06168430085bb049a15fc12f825d01c205f43dc819701be) (ReplayFast.packedGroup 6 0xaf439f47818f661dde29687b4850f0c0414346e18e8e0ae438242b3855e0acc37044f989e213e43bb44ff86020ebc3c08a0e8413082427f484b8a421ed2424c5210ed520b6290879090571e943ebc5210f411f1e29087188f03170c1bb85d70412167a2f0c5270fb109be1d784f30602282413785c30bae140c2f0427b96de09ea055c7810155166e0e98b6489ef12dc260c23f16c10a6627b8299109604d441640ab91de211c09d8954800f02ac003445d88fa120426b4423860209ba124c4d30491107e22e87c70b361f5a1d6c02d005620aa1d5c06300b60eaa0afc84d109105760ae88d9129e056c4be415d82be22940ae8894864b108c20f422b839a08aa0eec1ab03b909461e18325156d092e56884c100c203341258ad1158e0eb2109c21305d507f60fe802116790806100819f04a1107e20f895e909b21340a9814f129921364bd815712491ca60a8814f11150d2613283488d2722844268b9c8083031c0208aad06a501c61ff80708cc31ca43308693056219aa462c0c715e9119602f84649183055446846dd857e1b723e0c7c10cea0af439948b980aa19fc37c82b90e7922ce06c858e85072b4414148b18936294a457c7d70eb209fc39c46398c7222d2456c35309b9229e487897d027621aa02bc0c100ad228e2598b60823b047452f415f82be0584493472d8e5a1aea44fc91b113205544aa4663913e198a450c8a102ae055446c48a1929e056444a489f913e055c0a7897c913f249c0a9894e913b22744ca80b110a1227605a80af10b91cb629786b8848b1d3413f872c80cf090c1228066912f11f424084dc91270b5c3b6423b840a08ea405ca4f0bfe1bd22f2c01f0bc90a5e12781490ab2157450a8607052d0876169880a8427084c10e84869123223c458893102b62572447c88f11420554491488f82a2053c448444989fa1122318c6310ebd0b0e50e82c305a61dba443c913130204ec437488384ca098c49e40cf819e220a3e2c8870f8a23dc09c88ec8f8b221c0a187c4910f242c4d1813512f122165ab863c84ab242c480825511f1027e04f8850907f2204411813b11491b9e3738aea8a671e4c296879087130e24299482f8e2a195a3c0c781026e04d4414463b8c7623ac41f895e8c7718ec41f8137105d18ee31d88f491072c3403345df87ea2aca108c2d904210cd619a8aba871302d41c444d989b2220c0a885de9107228c0a7889290ff23144b4815b127d20d64a488d502b625d237dc21b0bf1131e263867c8dbf1bec36f89a28c4f26b44c2813710e1131e296867e898b131426345b7915e189c0a8814f111d16ae0f68b76898b132426289dc898f27642638a0289b324cc459815b12bd06562d588f0806716dc26c81951519005e0198017106a275a42dc91510e204ec4c243b787660eda427c2c9054d213649b8161116921264d2893302ba257a41ec9d5107a2652003c0ff000d1bee37d8869026e25e237dc1390df521164228994907f04d40a0883e8c7318e4440484590ba050447e483d828a217241ac2091379209e1fa84028f871f0c35c47c5827a258a3e1c52d0d75001e13380068b6f136449345ab952223b409b88308b4b16dc2d285ab106a238a3c0c8390282239238ac6a5056e1aea387c67d0cbe09fc33246fb828a210a36fc851027e258a331c937134e05744b140338066005a328c2af057a1db2325c1e703de121a321c9b110ea05144fe4641920e04d44ba447b88f62ea231ec6410c7a23da320cb89028a050c418463d94c621421dbc3b706cd18ee09d884c8c730504411463780ee028a318c2d714f918be17082768c5b0aec372462b9282277c13489c08c17256c3d140b98c1602e222ec45d0f8a1f22305c0b50c1502e630580b9016221322c1c26504d2271223bc58308ed117622e8b148c5305744ab41b3807a06ca313c89f02aa248223bc8ad08ee225c0b08918836700fc01d8886808f011c0d980668c4b232c0ab88888c3300ec44a458388ee160c0ac81571105182e30580af016e216a305c8450166264a299c533114e029c42240a98152182c05980ad102d182e42680a7116502a605780b70152207a168c6a505a21af2299c0af0152206a149c5330a5a0a4a2fec7a30fa609643db45278986149a2fbc6990e261c4438a82590e1d149e3de831b0a4e1f722f5c8df11de055443d45e38986148e29187c28a671f0429987dc8bbf05544924389815602c440b41af807a0e22070c49901c106b6427813f12c1068e0d781a3035a067c4e341a3835e26ec0d189d2835f06840d781ab137d17564c781a11335173e0d78b9a8b9b08642e4c1b3032516de2d281450bc516d6455895702b624aa2d5c13d027e209a2d2c84911cd160e48f895902aa227223bc47702be054c0ae888488ef22b40a8814f1119001e1018006879f19a432b81290ce508460c5830104210f264af895d083e0f3c4b0426f875e0f240404211812612bc13782110b0611dc0d4455b817a2c941c38b688387012419181c28a9f2ad450685ba89ef23a44ac814110790a1e5a7828689b3039c546814f02aa2292252c983084a258214cc13b026e23ca0dbc047036e019a0fbc10703ed07260e482988323024c0c8445986020dda22bcb2303250886110837b090d113e1cf8a76888b028c050801f00ba064a220c147108d0eb603183ac872f)) (q (ReplayFast.packedGroup 6 0xdc01c80590e0e0a8c28e82930082031439e82a68083126445684dd03a201020b7c059006e01ac38381750f8a031c473406b845e016416481f103da00e40e88707052612cc4564037852601640bf803701b60fd457d882706ae0d8c090807f007220340358af7173e2924556829f1172017458d82770326098c3a986a30dca1c943ae816f068905fe149817f02ea016401c81ad0e0e12cc5438237050a1f343e0882913c506b60bf817500b200e41b68b010e0e0ecc2598a8714a20a1411b823f16ae06b426d8829048a23bc19c423f89ba2d8424c8b62846f2db446281d106a505fe1498039045e0a7402c817f059207c445684b30e0d08be14980590592020c3834141906e216202cc059052502ae24380990c6d01c640a814110ed01661d9803900e2016423f849b109d016605580390e0e294411780df00b20dfc3dd8098845f02ac588807102ea0efc01940ab80721c1c543828502ea01c405588290b4a065452a8a5109660b241d981d1146205bc1f98731080604945a9833506a20cdc12280a30c760f241b88878827f04fc5d841ef8d3a1ae413f86a283cf03fc0848934824f05d40a888290e62049409341c3896a121c1bc84dc82a3227c0a888a902b624a20a8c151029e222203cc37f148501c603c81c30526209c1fa8847166601c20e1c29300720a7c03c882703860fd457d8175101a12645a98487046a10641a880d916ba0a141db84410b3a20a445c89f4839b09ec13b41c3852601e4413803905360a741fa84bc80f30a4c38389b302ea01e438384b30c7a28bc02d80d9162200e417182350bb2126c45c864280f301e4149409180f60fdc097407980720a6c164849b0e0e12cc5cf83f7108e0b2424d80390e0e12cc5aa8b9f07ee04bc06d829b053a05d404c8693076501c620c83bd06d100e614981c300e220340e18039058201e40ba809111ce1264596804104b902463e289c3080612643ea84dc80e300e416086e700f205d442f807107fe1c1c4e180910822190458d822f0dba1b3c15c415391d6054c314892a838700e4160817500f216941df86de824f0c942524087824e1aba01cc47d00720d7438382931622203404183bb03de10544d983d7010e126c0e681e70c9608fc11b845d152e070a0e6c087093622b450b81cf039a11340e1c1c304f20b9a0f7c80d082e07bc2c5447d80f20b140ba86df077e0d721d9c72d0d610d761628079007205d42d287c508060d5c1ae87070526203432588a2818f0a4c041c49b09662df40638a0a807301e41ff82c502ea00e41df83f90dbe11f4242834110ce020c0c28b2080730b1403c83ff02ea22ac3e283b30e0e0a4c24d84b316fa00e450540798526133416081310bca2a640ba88f901b228bc5808841025a018403c81830e0e104c259858f144e2ca43e686f291f30fdc44288ab16c62db438384990f761efe2598486899b04c41fb8a9902ea1efc06c8a29160221041628651052604b403c84cd168d1efe0988175058a22ac1d480db15321c1c328841315da05d4321c64316ea1cb2321c17516ea1ac2269c8f70a0e2792266c0790ffa1f343df84cd11ee190a266c4cd09a62d5247bc5050a06278247ac46f132d22ae2d283f50c7921f643e88aa91e324740aa889a91df05bc04988b482a7055c0a9891c91d726744a3814f12e1037e05180df01411cce39989ae91cb118426f48838a0e042423846cf8a0e1b3a434c4dd09be12c4230408b82de16d2041c01f0046020c045486780ba0184587485f87fe239a420c0d9075112f65a98846835b12f420a81ee8273219c0d6814502722102423c9b3083120e6283896c901b12cc25a841883df07bc0628b7d066a192a115c22b161113ee27d800e8dbb1b7447847bd89be137419184b106110f7628383dc8e7b0744556462b8fba1cf413f875c8bc31ef418d85e085270a4c569426384c618ac4a3826713911eee23f8a808f17123c1484733826e21ca379c78b0e661bcc30a87ba84c718ac132826312751136226880c8b07160c441894489b724044cd814313c508ee0d5823a872f2a9c26d819a846f031c1cb4007800e25ba05ac0b5046d20a63df88f70e651cae016802b105113ee27884fb0eb5110642f8b7b088104fe395813f108d1cae09c814510711b764728143170911062208996827f04fc4aa450990d21cac4bc413d93c6240409e896e800f249c452896b000e259a19cc70906721c6218ec509063919064758640857323bc4d042b385660ae436e48679342219c4bb4135933a25c409a89048c8319044cf48ef921225da220c44111dd219e09b886690cb21944ba8137133d2396472813911dd23ae47a8139028623aa47ac95f027a23d247bc27f0ea51d263b5827f0e9123ce18c8542848b09143d048f192da23fc09a899690fb21f409a889a8fab03144868af68e5704ec485435586aa0f0a01ccb2d00711c9e09d89168dc7245c4d7814110e51b863d283010fa91b7615b86dc8ca3194439382b70e790ace15c82b30e550ae615c82af057a1ba20f2c6e103ca0af437148e9826a2202426c84d0fc1239e04780df0121238e4ca896b026e217246fc99b1442240246ec90113360504431483792a604e40a2883690bf217c56c899691b7065414d8a9291431e4427087aa8e631cc43a8827f0f69180630084788e8b0ebc2808744909b) (ReplayFast.packedGroup 6 0x16c42b38a670c0a293c375849b09ee135c3868455157e075412c87610f1a2a1c536874b05961faa017c08b006a103c20484b3081a1074249802f026201c419680a900ca126c451808309ee282c2f780410e160cf43894065818a01c409884b3058e1b9c032895712ea2cc4078808f1136017c02d8021003a0dc40798307111d02a638a82a30d5d0106062804080e31d8c15b81e080830104049810b00e221e2032c131029a0b1c37380c510ca25cc1a3883a805f2a1c1428a87096600bc24d88a3010613dc5058a3109ae16a422a80f701220194156845f036e0efc08f40658bf217dc0bf80410d721ab435a826f0d5d01060af85b70126054a017ca87029a02a452888b900ca058c0a681e1005e024c0c382c9038a042c47380b9027e219409c8141008206ac1c68507033719141ef41878bf22ddc5c580f50b6e13640a9c347102a204c0a7881680cb2bec525857f060e017c0328323048e137a0a6c6af02a60a8a054ca51150e053445c81e1065a066c21c84a702c600bc04980a909be11540c384470ba6293418b82b50de102a62fc8b771716163405480f502be06cc2db8151071a0d1c02088211032141c152419b85461ec20a6c16303360afc15e814d0dda1bc439b8301012612bc1bb419b82c62bec0cd8a85024207840f28093035212bc049832d0f561ed43e8875b01d213fc1d7846c82c7058c38941e5950a29642fb818701260b640f285df119222f4133888a83cb232c45f8267111907861518798838b1694598887c8353140c28288ce810f031404386a4830f1d3c3a882590ead05fe3cb874d0f321e742c98a3a8117022c0bec67f02fe1a020b5c7dd0eba07143b6408b811610140b5823f011605ac01a816d0fc21edc3ee879309e2049419783ed0a72184456e871b0556102c27b87a30dce2b34285416d82da1484426416d857a1cea0b5c16b026a1af40b5c08b006a1014205816d02fa061c27b87b7024a1f74278816b161614e43088add0e35061e3db81250f4612ac58585c70a72299c30884e714321f742788add0eda1d7438d82c9132105f642581250a4224b43c8416d8fc210143dc8125125a1e520b5c7fb0fce1c7c092832f0b0a2b720a9c695057e1aea0a6c6ef057e1eb20a5c6bd026b14d435c40e38352180a069c2dd0e31022e1fd8035083612d4069849b16c213040718a99011620bc2a282c1056e2122045c41b01161af412f835081170bac16181350b56022c14c4135826a042c0a940e3883612d45b082430982126c0e8814b054e0aac07183350f6e0ae41a8414b82422bec0c28b790556038c19a83450d75038e3f08795053a1ee2069c3fb08360dbc4028035098610740c38a99058e1b9c071833501a60d42071c6e70fc209ec0f240d38566034c3f8877d10021d0438082d703c1034e09280d3066625dc2e185c70ba2299c27387830efe1ba4281849081a7049419985c30b82171c2d0855d14ce139c3bc87710efe1ba427c83af010a05f421b85e9040e052c0a6816d02d6034c071854d0729097e29585210d7e138436441e58bfe145c37a84970fe9061e1fd803503ca22e416484d1030e098c19a87b706a2049412f8977159e0a1441c87dc84c71f84164841b04c61af2160c7b70573049412f41e587f6201457d8b630592061c0f282b9064a0d4409083330b82097c4c88a110f5a1f2c3a2875c83cb2bec0c382c902420b0417381e485832bec0c382c911720cd416043518a6a1b621a2c7b704bf0ccc29c86110e360b7412f8add09e21ffa19ac84b0a42228213dc5fb0b7a09ea199c3ed0a1e0cbc3f643258fe220043a086150e010bf647b84d313f50ae615c87f685cf148434b86bf0da6185435041e58da21b040f2892c854b06841ef426383ca0b045bb84df1512115424485170c0617ec2e885bd054a098c40184910e850b060f282c10a72181440542c1854a098c3f988030c2a1d0a14cc2eb058611dc08582988573201c38286150e8d0a76270829d12590a8e270892d024a1ab20b1c6990db6049415f892c806b00d40b186b6806b131c1fd82a30f6e1f0c2f082b9024a0a8c3c9832f081e10341f687a30f5a170c2e084a1071e169c2c0803506e62afc3e982ff0e3612e422984bf14a206243ae864f0ed90ae63ee82a385460fec3bb42a38a5a0a8a15ac125154a2c2c1f6832f0fc50a960928aa516160fb419787e908161fba151c5e1081a1f0c09285330f560ebc300873a850f13f4143429d824a1b2a13dc7af0f7228ec3ca42638dfe1bf451d870284bb294432e415f89b21bec0af424985b61d7211fc6bb057a1a7211bc2db0e1108be2e483968383070412440158202005210ac4fd066506be18881ae83e322143e241ed85ae153a0f3c7670cb60ad434841bf8cfa14bc33a41ad856e1daa0bfc5210cf905be0df8ae8824f19cc33c86570ce209643374107959e0b12063c0db0751031609281230ec902ae55880aa81170e0c25a837f042a137203ec4990afa0bf426f406b890611fc4594059826e215a020c10703cd00e64398727130d00be0178648806f00dc02c803906da0104035870715b603144e1807d16220ed442f8285024e0eca03ec059008203144e188b900d600dc01c870715b60a140ba836d0dba07bc414808b00fa27d2062c70700d6010401b805900720a940e8851d15ee031a020c16f00d6)))) (q (q (q (ReplayFast.packedGroup 6 0x35401383490aaa15c407f826500a6069c14080698a0e0eec3994053931a04dc42a404d906604dc49b40279622198a004c3e7000f001c0ca8027009602f40b98b73023600e4593804d07f20022026c06903290026003819502ea1074013804b01aa02f40b9811b007210c442d8319144a2dc42838009024a1ed2025c8e1027620ca003c195017a05cc0ca817501f20654086892711da210c00380d100fe03bc2ab8597023600e408c8b710096014c026407f832a046c01c810d124e018c034c3c5078e156c44340538342069c4b38a3f12c9012e20e804b07b9013607c8195021a249c4768843000e03440778553083a00f408d803902322dc4030802b10a60c74412831906222624488898505e6221a003c0dd00fe04ec07d8006804f02f458b400783ea04ec03f80dd16e206540cf8007162e249c1338967107e039c1308b73168205cc0ba811b007201342a58431004d013609d826712ce029c01d80e704c201fc06e802d0aa20c842bb805303cd001e03f80dd16e2040c0ca819f107e029c01d80e704c204ec016805f00ba0324065819106c2216c20e804d00d2259c003820315c606741e2854b03ca150401c830f07a6221a034c0dd00fe04ec0cf8261009a216c081883f014e00ec073802d004e152c2a485410b9e07e4193830f1312249c01c888707a60c2a013c07f10b620fc03480a7012a025c0ff888703260bb4013832a83f3040c053803b01ce098409d807f01ba00b42a885410b9e15dc18781e783ce26220c8c07f01ba06420cfc19f03eb01fc06e8261032a07a608c828b02e5067e03f80dd114e039c41f819516e2067c06480cb06c2216c264823a833f037403f819502762dc41328b17124d039e03f80dd033e20fc05380e6833f037403f813b01f7065405e8261168205cc512810d16e2249c133826512ce229c111845681cf037403f81950322039c217803881cf037403f813b0322107441f803b032a03ec0cf81e5124e10c442d80e700160d820f2c0dd00fe06545a08b73020a00b408681e5074e2dac5b8885b06c206ac479419f832a2d045b9883f04c2229c0ae82db15c60e9c205885b07aa10344c083710f4906460ba819481f70f1413080e915c6249a073c0dd00fe20fc05981470a12065409d80c916d628940ba80f9021a046c5b8841d02ba00e418c850701ce06840d3896712ca085c0f48ba481cf00ec01683de801701fc06e813b107e039c0ae8319016603ec016803d0016259c0cf81f504e22dc40d581910a0e2a820fac13b0016259c03f80dd099208cc0ca8175083a02cc1c580d101f600b43ac804d09be17cc42981e7910e0f14185419f80fe037409d819502ea10745a080fb005a00f413080e9009a16e4283857916e101360ca81ab034a2dc42e58964801701fc06e80a7032a03ec0f38b710406067c016803d02ea289420e80cb085e216c01c84c90632013411c85ad010a002a0f3c203032a099c0ba8431085e216c01c84c9110507962ee805d1449073e169833102520e4427484e309d60d3a0bdcb8b16d504fe0e88b7909a204fc0c2412f8d720b5c3b540cf85860b5435e4067946a06c40fd4051839e05ec0fa404f89660562022c04511c9006600c806680930064067401180320042022c0190745010e00c821e805300641cc401b8052006600c80450c99006630b8037092a1024206840f0032188430e861b0c3e09bc31140198812103c2068495009e01440b98019003604bc021863f0c6a0c0431940458caa148432340438092010c022889083c320b43ca41ad8cfa06b43ee41d58a5e1d6a0e4c72f0e9e09fc3d541b98ca206e433f41c5895a16ea0dcc65103660ac433441b7899e11ea0d9c6510cbd058e0e5816283531f2439a827f0ea9064618c81090a7d062e22583850619061e4608944805f00bc21a417f85a20b6c167876e828303a40a0415f8856057a0b1c4fd060210e428983af0662179c57385470b460824233415f884e04e20acc49b1461054e27b8b2b06f616520a6c0930aea169c55f84c90419050627a826a827f01740dc81f8827310a4017412781d21d7208fc2dd032103ce2cd87fc818b06ac11e82808153089c110408b824a2c2a041c2d90ebd00be200802e808311fc24184d6806b1f0c35b402f877a00bc33f802f0cae00bc336802f011600d4204840f010601043398a6d0596103c05484f70cb217c433440a9892619bc334865d0cee10dc1c8404189261434259840d150e294412e866f0ce619c433b8041065a28ec21b85f50cb1020e2078409081a02a4041867d0ce619bc0628670810712cc206849b0106135a062c4e104de079a054c40f081210345438a510cba02a434586870d06199c047c4a906020844074818b011d02a6543840f081a197433786650cf219c40c5844881071154093402f805e1e4c01780830d75023e2768214810700d4045802f081e1024259840d0fba1eb43db87a309e60204092832f0b8617042e385750b4e16c453380830eda023c38d84bf09ee1d7437c82cf0391023e3b687a3095e024c5d682d303960bfc3058ac308a5020e3d683af0f462a1c3ae80e9079a182c5368a5105960d6438d407182b2250a032c5fd0f59010624d8a31055a08bc013801f068500be0458035081e1024259840d005e1e2435487870f0a0ad409283af0b8617042e385390b4e) (ReplayFast.packedGroup 6 0xea032c4c30526178420487c300ca1f7201dc4c30526178401d840f0f4500ee3e180a90e361d7416c87ad075e00ec0498331016711b409284c68153130c52885e0814f130c3c087b6814b14843ad409f84a60b3c1d7847307de0ebc24540858f6a1dac0e787a080cb1f4c22d806481072a3c030819880e318940aa807080a70b74041404b846e1c72021c6a701261dca01ec5010b7e2a9201dc1270f5900e61bd80c114b600fa018c05310a100b609a802b8d7a00361d9840d0d5a1aec00686af081e1aac32b80810a721814359823f0bfd009e00c8b60801b052c20483b28017092c1d5400582ea057c002400981261c62003c00701261c74290871a800f1e9429087a2800b2dac0b980cb001602cc5b98b410086001400385e1112e0e84013800d0012149c01580cb09be05d420e842f122e280402589db0072051c0d589f90be60b244ff8b61073a126c0c587bd080a292a006c5e10296141c39d87dd0fbe1e4404284790dee17ec5b084f70c1212c4006843e804f032c004803b0296149c0528175083a10bc418887110ba21cc025802d063206ac5418093026500563d287d70f45002606585e1112e02f4052817502d22cec1d0853d0296149c20e850702121cec00a87dd0f22021423c8881118e17ec09d80090151005608485071022207c40d802d03560c640cd400d81a61f7a004c7df05b60312003c0cb0bc21eec05e80a50e56002443d80a711862074466813b058a0b2444c88d1053607645d38b6109ee10cc46584b1119e06c418c8105000e22ea004c1750012057c43140098196178444b8b3b074224044f68b710f76137c0a389e313a20b244078ba716c213dc4f384b1040a00344f4870c800b002c0a58b7302ea2c440bc80dd001605cc0658b41008602cc5b580150596009c06581750bc2225c1d88031003a032c2f087bb0a4e05a4004884d0e7e1f8400281490ede156415385bd05922c2c1ce87a4801300f40ba809f016a03fc00440b582be25ba04fc15f12d500260ba815f019605a44c2884307d600ac2ac842f0292261c18c8008806305d40af8926804f057c09285e1112e0fe400ec0270f7100560bc8b1102e602f40ba815f02b9002e0ba840f081a1024217815f02e6032c05e80a516e62d04021841d01662dac00a83c3063e002c0988afb151e18bc5288a710326239423181a3098a1d64018872b128a27ac0d789ee801700745b8878f03de1cc407a8125130a25ac0058038802b05d4207840d0812057c0b980cb16e62dac0bc80e5004a0cac04f87bb00ae0b2445c82a7002a25e204fc09f08ca131204fcaa9013d012e0848103122d007616286510a11002e00e800b02b6012a005c84311da002c49340b396820a32058c1df136e096c4f140af91fa23ec10188808153157c0b240a7903a21ec0a388c8813f107c3d4879f0d6e1ecc12c87ce813b1024175409b82ea10bc1e1409783c21e4a033c49b09ee019a04ac17f0d45021e4f9894b02c2235a03fc03d0c3101e6298867a80ef19fc20081be80eb14bc33e40698a0e0f2a02cc453163a114202bc49b1512228c20d4053906605540a7882316b6210a026c431006d00fe05084b50bdd00c613088ae804f212c3db401f91b618f200ec001107d005604383ce8027057c413400981620772003c03f0401001615782968007160c034400186da001c1f380031086258c05786df000e2c44493802b000a008400e807700ea2a7c072896f00c6045c4c380150002259c13380271622249c07e803d01be00244c2842111e606bc1e283071301002601e8057083a06bc4c08b3d06120f1425d844b0a86121c18a832912fd000600380030dbe001400e8a9f12de00540728117130e016c0308063003e210c4b180af1622249c07e802b0062238c00080df03fe088c1128663045625940ed80b5083a108402b89848003007c42180af00560dbc009800903262614130837d00022602018c5cd04320984050802786de0024000898506fa260200ac1a1034e06ac4b38965032e25aa004c421035e0e1c4c04005967201fc21a80368007001c00486df00062a7c00e82851636041c04d4003806e00245c180070062025400480270df6238c0d5889d000e2c4402680ff01aa0304521809d03fe088c010805904ce10b43998003012e07f425183c5088603bc2b7818e800700540028003031900c62058387001201e45c180071622013407f837f0c4e103c203836f007a10740138097061e029c1e387330772014c09b814f016e21b40b880310ad207dc2e788e310ea02fc10d81c080a72e0c36f8851005602cc04f839300a61752053c009000e2c4402680ff01aa009c16580a7024a1e9a053c30f0d961b1407685530b320c0c18282ef05e20fa421d4097935604dc4374095877610d203cc027012a02a403c4095801210d403fc3bb000d014e0d381ab00a6065c4714069939a160c4a7826713cd009e013800710d604dc1f389a6804f001c0048b11009a01a45c18115004e09841348059036a0a2202cc059131d009e004800700d22e0c0b7889d11c62a7c0118b11009a035401e802707760f0439981bb0202014c07581a50aa620944d4813710d901a600480071622013406a80270dbe09f413280ff069215542b8807f00d20a040d081ab11c6065c02c85d480d30024034800680ff00240038b11009a)) (q (ReplayFast.packedGroup 6 0xac43a440858f8e1c6a021c003006d008e4f9894b010e055c5a589a2801b0a4c05c840d005a032c0af80430ed2005c03a840f001a1c5c3ac879f016612e40748093010a008c0534043815e00b43ec80b900060b2c05a8759097e103c38b879f0396010a066c2dd038902fe06680f2815f1ecc05780b98fb60c6c3ec40af88122b4a054c479065a038a04fcb0101b200bc26a84cf0469023e4c588b702aa24e2041c3fd015e095c46889c504062742040c0b916b60e22014cb1915120e6c014811d005d01e60a985e080eb0b8400140478b6a1ca44784033806e00d2015c67102fa00ac01984090ce900ae339802b006b00cc33a402b8056195c334851300060b943328501013d00ae33f86570cd219740e582d3006a19cc0158675081e19bc021c1cf0a2a023a015c02b0cd100d632e867f0cd2102403c8674805701e433f401785c6000e55c8003002e00ac2048a6d03ae020c0e640179536000e01a802b1366057c204851f093e000c01d8a6d081a103c3c780470086005c34d812901ba25f2023c77b0d9a1c843fc82d307b5005e00b818900ea1b5436380470d8501d609482d312f9011e107808080871c2c3b380430ee611643ba40359366057c204803b14da10342078aed150a2b8406983d907760654346868f0d1202a405f402b881e1034536803b1366146403a802a801b00d4065400393661034001804714da0034207803b00e9011e06489b315a2011a001c9b30076000c20785f914da103428f849f0812035406f84770d4e1a6c36b86cd0daa1b0c363869f0562093c0b140df80761024001813081bb1c5c35b82d30ed10356204800302621034085815f0812000c119840f0cc20b143e286570d0a197434682f50cd5000e536840d136610240af81d715a20354001875881ab29b4206878f151e0732001cad104c2163407a82830005020e206810f14da020c481404786be011c52f827481a701945708138811f0ebc1f8407580ea1ea2020c7bb14ae010201ac03b006a01d63ac87170f9e023c3cf403380ea19fa000c00100660652068c75d0c5a1c92065c03b0f5103062038b2714c2287a058cb110d2500ce5888032815b16241544077929227c40b088d4802701dc009407f81620952037c7bb00de15ca02ac8b50066229458888e880972a1455882a88013015406080cb081a102c0af8405003a052c092808501a205a4415808b0b8e159c00381650596012a003c0070011012e205805502be0304202840d010a23640a580cb01a201fc5c68277009501fe0298b8d04ed01965218ae10869015603280d3085e10c406080cb0816057c20283c5083a13dc06a807f01ba04c457d8b451682037c4c881e9000a01540c1817901f2235c4fb89e313f226e41d680ad0a0e0c640d385b881bf13dc16440dd82be034c202840d086213dc00e814b024a0b244bc8ae50dcd03565a5800081a70304065840d0816057c20280d100020f8406940d182961a4c0198ab302da2dd2062c00100650306206840b080a00740a581250f461f743f0833109e2030438d83e101a10306062840d0fc201940a580c10596224c4c881530591030603284b7081a1f843ee84f108161e8c255814b080a00740af851b0c1e18342e88a4d125e025c23a80c115fe1f2c06a86f8818b10343f080650fba13c420587a30956101400e8331029604940af816b0492146c307860d0ba2293449783e1012e03441cf871b09ee1f2c25b80c50df22bfc06ac2f708aa10f2069cb5b169610d2068c587023e05a41c5802e81972c4406883d1005e10340af84050196113c2f040d1821a0012065c3c304a20084525835b0329031606284b703a6289c06080e101960b8c20c40cb83a60aa454e8b5b0b2a0b22062c4b709320d941b384dd09ee0cdc58340c1896e126423a839f0a7608a41b28241144502fe2638684817b014c02540b78dc21eba04ac17f0c62025203cc0b70a621ce412782b100f21ecc10e86b680f314c405b87390562107429181cb082600b43cf82d3095e024c2ed85910b4e0a442358375084a2e8403c40b78a5e072c14780b7017a26cc01682cb0f6a06b455140bd816e14940e581ff051e00b406787b90ada2a8a05bc0b7083a1c1a05bc9b3059600b4209828f0372072c05b81230cbe1e2c33b40b783960a542c88a670b4e181c2ff87350f360a4425780930ac211ac212837480e301c449488a902c22662059c03b0cf502a627e8422814f057c44a4085950a0002012c12514822a92011c0f501ee018401280230326016201dc4c30bc20a4c01d852d010a103c3d0408589860a4c2f0840d005a00ec26185e1052602dc01d852d0f56029c3ad80e90a02021426185e1075e0cc405487d114da0b2c1718719012602ca054c331075e12342868301050e16cc1e640a7810a00ec29684c305261784207840d05c21e3c3e187a10f56102453685ed014e1f440c48448810b00ec246852d09860a4c2f080a9097e103c38c87c308120212054c03b0a5a1dac26182930bc21d6c05487ab0f8602d405bc4090f0102d6280850d013d02a6261829300cb10342f0403b8986178401d840d052500ee26182930bc2103c26187ad052617840328a6d0596102405387c30fba144427987a3066200ec32983ef0b8602a438d84bf013e1d72054c1cb029900ee26182930bc210240538a6d05c2) (ReplayFast.packedGroup 6 0xb2c332867f0cde19f43398671049a13d42868093075e050440484ee8003004c0be80010032004c015400780660052000c01302fa0004002810d004a0044215811316822dcc5c6803b0862026c13c833f02120ec4059829b0036019a000c02502be009401d801d0002029c0114001803a004416f8019005a004c00a8007004a0b2c0008b01003e231400d4001805a000405d805480030004016401d80220b7c00c802d002600540038025007600bc03280a700aa02bc0e8829b14562314083401983a2006401d80f6803300ec012815f0816004c01681d1015e03cc05c80e3014a02641c08019171a2dcc217802701be044c0868b7d007e071c0be801d110e2dc40928507140e249a00cc0af004a029406e8019005d00fe008829b027d00960098706802300fc0ff802503a20aa4009802d0e0e004400a804b000e010c023802d0e7e07fc00a84af000e1f8400a803b015e1c1c0158a2b016602dc0548097022a029c00d404780121c1a021c2dd02be236201fc013007e01e4042401180261c1c01d81d10552004407b81d6807f004c38e801300f100960be8013805a074401d804f0f1e0b8403a80af008605d404880db002618bc58d80250d2500e632f80830cb900ce1b78006805302bc01f8039020900661f183e50031009608b80991529006e01d802307f610d459a83f70a520bec24e806d003602245a081188037008c1fd8435166a01bc07380b3080e0fdc0728405169214a403682f9093a030c0b48121005a1024005812b155e006c1658a2501de014413c82330312005400381650ac6159c2ba85d70c26082c38887e50b3e1c8a011c3e307ca0094011803b004e006403480e9016606f42304025885e0f941f18407004a0f941f18a1f090200ec013402587ee00ec01380af01ca00640348483150a0122011c42f005a0fec2038aed00460444407869280470f941f18a1f04da0d0401d848101f6009c046400b801605d4011803302620274019800b004a008c5c6800500522dcc5a08b8f02621024004840705d20c1c0bb843100760402014c217021a04c4204827905d1008e019800b004a0b143288005021a05d4098802d07ea101c011400b806604c4012802d058a002c023865107ea01ec014806b00c62c4406c884100a601cc41e847b011e132403b4029801600a203dc00b00f600a6001802880f700cc0988025058a002c3288047005a01ac2b58063162228a42728277012901ae20385e2808f00cc03580b901962a14023800b058a00940168651019e018c58884e480d700a4019813107ee0fd4023800b058a0094203865100c62c04035805301c210d2031c13107ea00b445580c70045014e012865100160b14019802d162203640358073045a033c272404781aa002e019800b06da009432880c7058a00b409883f516e9002e0198131004a0b1445582c5006617940988a2f01b201ac0318061025a01ec045808f008e0384029800b1606101c078408f80660364096807b004a19441628b11005a01cc517806100d62c0451485e50306023c01d810305fa1cec3e481810ded022e019813107ea2c0421a802880a707ac0f1851d0425011e0c281f280670b14019815f005100ce01981b9004a00b436f87c516220db4023403d8076029a019c2c502ea00f4001851d037200940af8431085e2e34016800500b604340898509027a0db400782e500a6046c01940538a1201bc1aa80ec807b05d40dc802502be10c401e800500b6044c284803b020a033201ec1750372057c17580cf13e500ce43f84c9106900ae20c8009083500a601b802582fa00ac2068034802302bc0148ad50021003e0168033001e00943988707080e0914255862b0a421d6c01d8053019610140e48a11159a183429b817d03da11e4424809703a6039a019c033004a10243984025807a0094383840b007a003c31585210eb607bc16d84fb048a2ecc3068a4d011605f201ec025081a00ca012c03d039218ac0d4848f004a07ba04fc4090065003604f800c805300a4006404180820032027c04f001901be037800c8237130c5c0411990d2003208bc7bf001900e601c800c804f009c006406780ce003201fc03f0019015e02b800c822b0dac0064045808a0032084c1590019041e0db800c817f02fc006410589ee003203ec07d0019040e265800c8203239400640ff8386003207ec7bb0019002e261800a81f7225c00640f786760032079c8b10019006600c800c81e3130c18940ef869a0032076c0f1001903ae2bd800c81d30d2c006401180220032073ca2700190396595800c81c72d4c00640e18ffa003206fc39d00190376544800c81ab26cc00640d384620032068ca3900190336234800c819712dc00640b9896a003205ac4b3001902ce258800c815f126c00640ad89862812053c39f001902961cd800c810f0e94006406989be0032029c407048a0ce40f7840905da014c034808701462a1416640878372024c16288d280d310140e481ef0672102400780cd0c22159412282ed02be014c049862b015a04840b380e901490096012870e807b07241d781ef007a021c5088069001e16bc2078a4d14120912043c62b057a1c3a01ec62b010e0aac0e483af0a1a20a429781d50e7609340538a73024200f421b81a8814f18ac15d86f704fe0342034c73b00d21c92043c62b0366))) (q (q (ReplayFast.packedGroup 4 0x2184000803b0b8a05ec069800f13c5004e0f88a2f0dbd0046008807500150046016840d0016005c000801d0042006c0098b8b01ea0042009c01b0042002c0af801d0002000c00b840d0046035c13982c90f8a004a011c01b0042002c00e80110059006e010800b003a0004016840d0006027c5598a591172006a010c00b0002005c04f843116e62d040bd810100422bec525832b14e100860058001002e05ec21880fd109d0076207801700ea103405a80a10bf21114051805f00ba016c01080590089006e007828511e90046142800f02a1000600081d1002200b400d803702be0024007828500322dcc59b80c915c60074011803b002e103c05781171466251446889eb13de0f1c38880930f2d008e01180190022013400082ed00760412011c0110002003c142803702be00b4001807913ce000c05e401b80220064002805b02ea013400d801d807600a200dc15f00020a14007802d03a200ec057810501fe03ec08b800711a100660008285001e004401b815f0012006400e801b13350076016815106da2e0a00dc15f003600b451780d900b6061c0608ade803700b446e88df06da01c42f5829b028611ba00ccb1114b2237a009c65f00722aac03f4011806a05f40008285001e197c01d80b5002e103c2068003081202bc055802d0cba) (ReplayFast.packedGroup 3 0xc407843102be004c00b863c802700ec588802d16b610c40af8011010e0294009801516ea00c40a288b5006603ac45c4003805a2d6c218815f0162000c00bc03d1189000e001802d00122d6c216843102be1b8c34986391526036c547810f14b2024403080f911ba0984283803b002e02fc09787de802f0204422820508e1004e42080011685003600580110056003400088b8801b02e40af8a4b001a004c0bc8b3701a201f41e1401380160a7c0718009014a003402b8b6302be0b2c00f8b01005d0036005829b002e00645ab803702be18f400980ad0019005e00b800b153a2abc0bd401782ea057c00580c9144a)) (q (ReplayFast.packedGroup 2 0xa9c01d805b0081001e001815f002a001c16487c4800f000c016815f0012042c06240038076002c003815f0006005400682c9002a26441508af301fa03640bd81f0801b0034003c0150592101c0af800b00ea0054016899116b2001c45c88d6802b00040054013802614640be401380761a0400880348007) (ReplayFast.packedGroup 1 0x1300760004008803680031c1c0af800b0002000c142800f059222e44f14003806e000c0038431002a0b2400580051322)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15444 : (runProg 6 (evenMask 217) (s15444,get4 s15444 0) p15444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h106 h111 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15444 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5826 u114 114) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1134,(R Z7833 u46 46),Z1134,Z1134⟩,(R u106 Z2385 106),Z3876⟩,⟨⟨Z237,(R Z6897 u46 46),Z237,Z237⟩,(R Z1419 u32 32),(R u117 Z2744 117),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z555 4),(R Z7124 u46 46),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1782,(R u57 Z3015 57),(R Z5170 u126 126)⟩,⟨⟨Z882,(R Z7379 u46 46),Z882,Z882⟩,(R u111 Z2014 111),Z3575,(R Z5582 u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6726,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1169,Z2472,(R Z4104 u79 79)⟩,⟨⟨(R Z332 u79 79),Z6925,(R Z332 u79 79),(R Z332 u79 79)⟩,(R (R Z1495 u89 89) u125 125),(R u53 Z2809 53),(R (R (R Z4949 u79 79) u90 90) u124 124)⟩,⟨⟨Z599,Z7180,Z599,Z599⟩,(R u68 Z1851 68),(R u64 Z3265 64),Z5288⟩,⟨⟨(R u4 Z978 4),Z7448,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2072,Z3675,(R (R (R Z5605 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z6774,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1218,(R Z2585 u58 58),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R u68 Z367 68),(R Z6967 u46 46),(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R (R Z1547 u78 78) u90 90) u96 96),(R u117 Z2848 117),(R Z5001 u79 79)⟩,⟨⟨Z663,Z7238,Z663,Z663⟩,(R u117 Z1917 117),Z3353,(R (R Z5395 u90 90) u126 126)⟩,⟨⟨(R u68 Z1015 68),Z7578,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u122 (R u106 Z2182 106) 122),Z3737,(R (R (R Z5636 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6834,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1341,(R (R Z2716 u114 114) u124 124),(R (R Z4795 u78 78) u90 90)⟩,⟨⟨Z452,(R Z7049 u46 46),Z452,Z452⟩,Z1592,(R Z2911 u128 128),(R (R Z5086 u90 90) u126 126)⟩,⟨⟨Z722,Z7302,Z722,Z722⟩,Z1969,Z3462,(R (R Z5509 u32 32) u96 96)⟩,⟨⟨Z1101,Z7692,Z1101,Z1101⟩,(R u106 Z2269 106),Z3823,(R (R (R Z5652 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6057,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1146,(R u111 Z2430 111),Z3880⟩,⟨⟨(R Z275 u78 78),Z6906,(R Z275 u78 78),(R Z275 u78 78)⟩,(R (R Z1444 u90 90) u124 124),Z2753,(R Z4872 u78 78)⟩,⟨⟨(R u4 Z566 4),Z7132,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1814,Z3072,(R (R Z5209 u32 32) u96 96)⟩,⟨⟨Z917,(R Z7393 u46 46),Z917,Z917⟩,(R u111 Z2023 111),Z3586,(R (R Z5590 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6737,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1176,(R u111 Z2482 111),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨(R u4 Z339 4),Z6935,(R u4 Z339 4),(R u4 Z339 4)⟩,(R (R Z1499 u89 89) u125 125),(R u53 Z2819 53),(R (R (R Z4979 u32 32) u79 79) u96 96)⟩,⟨⟨Z615,Z7191,Z615,Z615⟩,(R u68 Z1863 68),(R u64 Z3270 64),(R Z5336 u90 90)⟩,⟨⟨(R u4 Z986 4),(R Z7464 u46 46),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2079,Z3686,(R (R Z5621 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6783,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1233 u96 96),Z2639,(R (R (R Z4461 u32 32) u96 96) u126 126)⟩,⟨⟨(R u68 Z377 68),Z6982,(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R u64 Z2879 64),(R (R Z5026 u79 79) u124 124)⟩,⟨⟨(R Z675 u46 46),Z7251,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1943,Z3382,(R (R Z5418 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),Z7588,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2210 u47 47),Z3756,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6844 u46 46),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1358,(R u53 Z2723 53),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨Z512,Z7059,Z512,Z512⟩,(R (R Z1602 u79 79) u96 96),(R u57 Z2926 57),(R Z5113 u126 126)⟩,⟨⟨Z758,Z7333,Z758,Z758⟩,Z1973,Z3471,(R (R Z5517 u32 32) u96 96)⟩,⟨⟨Z1113,(R Z7708 u46 46),Z1113,Z1113⟩,(R (R Z2316 u46 46) u47 47),Z3837,Z5662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6713,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1155,(R u111 Z2439 111),Z3885⟩,⟨⟨(R Z280 u78 78),Z6910,(R Z280 u78 78),(R Z280 u78 78)⟩,Z1469,(R u53 Z2760 53),(R (R Z4896 u78 78) u126 126)⟩,⟨⟨(R u68 Z581 68),(R Z7148 u46 46),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u4 Z1827 4),(R u57 (R u53 Z3122 53) 57),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨Z961,Z7424,Z961,Z961⟩,Z2034,Z3594,(R (R (R Z5595 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z6744 u46 46),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1181,(R u111 Z2489 111),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u4 Z346 4),Z6939,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1507,(R u117 Z2833 117),(R (R (R Z4984 u32 32) u79 79) u96 96)⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z7195,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,(R u53 Z1885 53),(R u64 Z3278 64),(R (R (R Z5344 u32 32) u90 90) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z7484 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u57 Z2100 57),Z3719,(R (R Z5627 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z6789 u46 46),(R u68 Z161 68),(R u68 Z161 68)⟩,(R u57 Z1245 57),(R (R Z2661 u113 113) u123 123),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u1 Z389 1),(R Z6988 u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1566,Z2897,(R Z5035 u79 79)⟩,⟨⟨Z707,(R Z7283 u46 46),Z707,Z707⟩,Z1952,Z3425,(R (R Z5435 u32 32) u96 96)⟩,⟨⟨(R u117 Z1058 117),(R Z7639 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u111 Z2222 111),Z3780,(R (R (R Z5644 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6870 u46 46),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1372,(R u53 Z2729 53),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z540 u79 79),Z7072,(R Z540 u79 79),(R Z540 u79 79)⟩,(R u1 Z1674 1),(R u57 Z3000 57),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R Z783 u32 32),Z7353,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1984,Z3527,(R Z5530 u126 126)⟩,⟨⟨Z1122,Z7735,Z1122,Z1122⟩,(R Z2321 u47 47),Z3854,(R Z5685 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6718,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1161,(R u111 (R Z2451 u79 79) 111),(R (R (R Z4070 u32 32) u79 79) u96 96)⟩,⟨⟨Z323,Z6921,Z323,Z323⟩,Z1473,(R u117 Z2782 117),(R (R (R Z4924 u32 32) u79 79) u96 96)⟩,⟨⟨(R u68 Z589 68),Z7173,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u4 Z1836 4),Z3211,(R (R (R Z5244 u32 32) u96 96) u124 124)⟩,⟨⟨Z968,Z7435,Z968,Z968⟩,Z2059,Z3620,(R (R Z5600 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6768,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1205,(R u57 (R u53 Z2518 53) 57),(R (R (R Z4445 u32 32) u96 96) u114 114)⟩,⟨⟨(R u4 Z353 4),Z6953,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1517,(R u117 Z2843 117),(R (R (R (R Z4988 u32 32) u79 79) u96 96) u124 124)⟩,⟨⟨Z655,Z7205,Z655,Z655⟩,(R u117 Z1909 117),Z3337,(R (R (R Z5348 u32 32) u90 90) u96 96)⟩,⟨⟨(R u68 Z1008 68),(R Z7527 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u106 Z2177 106),Z3729,(R (R Z5631 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6819,(R u68 Z167 68),(R u68 Z167 68)⟩,Z1302,Z2668,(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z418 65),(R Z7005 u46 46),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1570,(R Z2907 u128 128),(R (R (R Z5054 u79 79) u124 124) u126 126)⟩,⟨⟨Z713,Z7298,Z713,Z713⟩,Z1962,Z3451,(R (R Z5439 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z7674 u46 46),Z1076,Z1076⟩,Z2242,Z3791,(R (R (R Z5648 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6886,(R u65 Z218 65),(R u65 Z218 65)⟩,(R (R Z1391 u89 89) u123 123),(R u53 Z2736 53),(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨⟨Z546,(R Z7091 u46 46),Z546,Z546⟩,(R u106 Z1743 106),(R u57 Z3011 57),(R (R (R Z5125 u32 32) u96 96) u126 126)⟩,⟨⟨(R u1 Z817 1),(R Z7358 u46 46),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u111 Z2005 111),Z3547,(R Z5557 u126 126)⟩,⟨⟨Z1126,(R Z7759 u46 46),Z1126,Z1126⟩,(R (R Z2346 u105 105) u125 125),Z3868,Z5728⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5827 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1135,(R Z7838 u46 46),Z1135,Z1135⟩,(R (R Z2398 u78 78) u126 126),Z3877⟩,⟨⟨Z243,Z6901,Z243,Z243⟩,(R (R Z1441 u90 90) u96 96),(R u117 Z2745 117),(R Z4851 u78 78)⟩,⟨⟨(R u4 Z560 4),Z7126,(R u4 Z560 4),(R u4 Z560 4)⟩,Z1787,(R u64 Z3069 64),Z5171⟩,⟨⟨(R Z911 u90 90),Z7383,(R Z911 u90 90),(R Z911 u90 90)⟩,(R u111 Z2018 111),Z3577,(R (R Z5584 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6727 u46 46),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1172,(R u64 Z2473 64),(R (R Z4112 u79 79) u124 124)⟩,⟨⟨(R Z333 u79 79),Z6926,(R Z333 u79 79),(R Z333 u79 79)⟩,(R (R Z1496 u89 89) u125 125),(R u53 Z2810 53),(R (R (R Z4953 u32 32) u79 79) u96 96)⟩,⟨⟨Z602,Z7181,Z602,Z602⟩,(R u68 Z1854 68),(R u64 Z3266 64),Z5306⟩,⟨⟨(R u4 Z980 4),(R Z7449 u46 46),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2073,Z3682,(R (R (R Z5606 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z6775 u46 46),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1221,Z2613,(R (R (R Z4458 u32 32) u96 96) u124 124)⟩,⟨⟨(R u68 Z371 68),Z6971,(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R (R Z1548 u90 90) u96 96) u126 126),Z2859,(R Z5008 u79 79)⟩,⟨⟨Z664,Z7239,Z664,Z664⟩,Z1919,Z3355,(R Z5396 u90 90)⟩,⟨⟨(R u68 Z1016 68),Z7580,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u106 (R Z2184 u105 105) 106),Z3738,(R (R Z5637 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6835 u46 46),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1346,(R Z2717 u124 124),(R (R Z4798 u78 78) u90 90)⟩,⟨⟨(R Z464 u42 42),Z7053,(R Z464 u42 42),(R Z464 u42 42)⟩,Z1594,(R u57 Z2920 57),(R Z5087 u90 90)⟩,⟨⟨(R Z728 u47 47),(R Z7303 u46 46),(R Z728 u47 47),(R Z728 u47 47)⟩,Z1970,Z3464,(R (R Z5510 u32 32) u96 96)⟩,⟨⟨Z1103,(R Z7693 u46 46),Z1103,Z1103⟩,(R u106 Z2279 106),Z3830,Z5654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6493,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1150,(R u111 Z2432 111),Z3881⟩,⟨⟨(R Z276 u78 78),Z6907,(R Z276 u78 78),(R Z276 u78 78)⟩,(R (R Z1445 u96 96) u124 124),(R u53 Z2754 53),(R Z4878 u78 78)⟩,⟨⟨(R u68 Z574 68),(R Z7133 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1815,(R Z3076 u58 58),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z935,Z7401,Z935,Z935⟩,Z2030,Z3589,(R (R Z5591 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6738,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1177,(R u111 Z2484 111),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u4 Z340 4),Z6936,(R u4 Z340 4),(R u4 Z340 4)⟩,Z1500,(R u53 Z2820 53),(R (R (R Z4980 u32 32) u79 79) u96 96)⟩,⟨⟨Z644,Z7192,Z644,Z644⟩,Z1871,(R u64 Z3272 64),(R (R Z5338 u90 90) u126 126)⟩,⟨⟨(R u4 Z987 4),(R Z7470 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2081,Z3691,(R (R (R Z5622 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6784,(R u4 Z154 4),(R u4 Z154 4)⟩,(R Z1234 u96 96),Z2645,(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨(R u68 Z378 68),Z6983,(R u68 Z378 68),(R u68 Z378 68)⟩,Z1553,Z2891,(R Z5028 u79 79)⟩,⟨⟨(R Z676 u46 46),(R Z7253 u46 46),(R Z676 u46 46),(R Z676 u46 46)⟩,(R Z1945 u46 46),Z3385,(R (R Z5431 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),(R Z7593 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2212 u47 47),Z3763,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6852 u46 46),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1364,(R u53 Z2724 53),(R Z4822 u78 78)⟩,⟨⟨Z514,Z7062,Z514,Z514⟩,(R (R Z1603 u79 79) u96 96),(R u57 Z2927 57),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z759,(R Z7339 u46 46),Z759,Z759⟩,Z1974,Z3472,(R (R (R Z5518 u32 32) u96 96) u124 124)⟩,⟨⟨Z1115,(R Z7714 u46 46),Z1115,Z1115⟩,(R (R Z2318 u46 46) u47 47),Z3839,Z5676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6714,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1157,(R u111 Z2441 111),Z3886⟩,⟨⟨Z301,Z6911,Z301,Z301⟩,Z1470,(R u53 Z2761 53),(R (R Z4899 u78 78) u126 126)⟩,⟨⟨(R u68 Z583 68),(R Z7154 u46 46),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u4 Z1831 4),(R u57 (R u53 Z3123 53) 57),(R (R Z5239 u32 32) u96 96)⟩,⟨⟨Z964,Z7428,Z964,Z964⟩,Z2052,Z3595,(R (R (R Z5596 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z6760 u46 46),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1182,Z2493,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u4 Z347 4),Z6940,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1508,(R u117 Z2834 117),(R (R (R (R Z4985 u32 32) u79 79) u96 96) u114 114)⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z7196,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,(R u117 Z1900 117),(R u64 Z3281 64),(R (R (R Z5345 u32 32) u90 90) u96 96)⟩,⟨⟨(R u68 Z1002 68),Z7490,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u122 (R u106 Z2174 106) 122),Z3721,(R (R Z5628 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6796,(R u68 Z164 68),(R u68 Z164 68)⟩,(R u57 Z1248 57),(R (R Z2665 u113 113) u123 123),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R u1 Z395 1),Z6992,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1567,Z2898,(R (R (R Z5044 u79 79) u114 114) u124 124)⟩,⟨⟨Z708,Z7295,Z708,Z708⟩,Z1954,Z3427,(R (R Z5436 u32 32) u96 96)⟩,⟨⟨(R u117 Z1064 117),Z7641,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2224,Z3786,(R (R (R Z5645 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z6874 u46 46),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1373,(R u53 Z2731 53),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z541 u79 79),Z7073,(R Z541 u79 79),(R Z541 u79 79)⟩,(R u65 Z1689 65),(R u57 Z3002 57),(R (R Z5120 u32 32) u96 96)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z7354,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R Z1998 u47 47),Z3530,Z5538⟩,⟨⟨Z1123,(R Z7737 u46 46),Z1123,Z1123⟩,(R u111 Z2323 111),Z3860,Z5686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6719,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1163,(R u111 (R Z2453 u79 79) 111),(R Z4080 u79 79)⟩,⟨⟨(R Z328 u79 79),Z6922,(R Z328 u79 79),(R Z328 u79 79)⟩,Z1476,(R u117 Z2783 117),(R Z4933 u79 79)⟩,⟨⟨(R u68 Z590 68),Z7177,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u4 Z1837 4),(R Z3237 u47 47),(R (R (R Z5245 u32 32) u96 96) u126 126)⟩,⟨⟨Z969,(R Z7440 u46 46),Z969,Z969⟩,Z2064,Z3647,(R (R (R Z5602 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6769,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R Z1207 u32 32),Z2576,(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨(R u68 Z361 68),Z6960,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1518,(R u117 Z2845 117),(R (R (R (R Z4989 u32 32) u79 79) u96 96) u126 126)⟩,⟨⟨Z657,Z7217,Z657,Z657⟩,(R u117 Z1911 117),Z3341,(R (R (R (R Z5349 u32 32) u90 90) u96 96) u124 124)⟩,⟨⟨(R u68 Z1010 68),Z7567,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u122 (R u106 Z2178 106) 122),Z3732,(R (R (R Z5632 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6823,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1305,Z2671,(R Z4763 u78 78)⟩,⟨⟨(R u65 Z424 65),Z7010,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1572,Z2908,(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z716,Z7299,Z716,Z716⟩,Z1963,Z3456,(R (R (R Z5440 u32 32) u96 96) u124 124)⟩,⟨⟨Z1088,(R Z7678 u46 46),Z1088,Z1088⟩,(R Z2264 u42 42),Z3803,(R (R Z5649 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6890,(R u65 Z219 65),(R u65 Z219 65)⟩,(R (R Z1393 u89 89) u123 123),(R u117 Z2737 117),(R (R (R Z4834 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z548 4),(R Z7103 u46 46),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u106 Z1749 106),(R u57 Z3012 57),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),Z7364,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2007,Z3548,Z5562⟩,⟨⟨Z1127,Z7761,Z1127,Z1127⟩,(R u106 Z2375 106),Z3873,(R Z5730 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5837 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1137,(R u111 Z2428 111),Z3878⟩,⟨⟨Z248,Z6902,Z248,Z248⟩,(R (R (R Z1442 u90 90) u96 96) u124 124),(R u117 Z2751 117),(R Z4855 u78 78)⟩,⟨⟨(R u4 Z561 4),Z7128,(R u4 Z561 4),(R u4 Z561 4)⟩,Z1790,(R u64 Z3070 64),(R Z5192 u126 126)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z7384 u46 46),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,(R u111 Z2020 111),Z3579,(R (R Z5587 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6732,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1174,(R u64 Z2474 64),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z334,(R Z6928 u46 46),Z334,Z334⟩,(R Z1497 u125 125),(R u53 Z2817 53),(R (R (R Z4966 u32 32) u79 79) u96 96)⟩,⟨⟨Z603,Z7182,Z603,Z603⟩,(R u68 Z1857 68),(R u64 Z3267 64),(R (R (R Z5314 u32 32) u90 90) u96 96)⟩,⟨⟨(R u4 Z982 4),Z7455,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2076,Z3683,(R (R Z5607 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6781,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1224,Z2634,(R (R (R Z4459 u32 32) u96 96) u124 124)⟩,⟨⟨(R u68 Z372 68),Z6972,(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R u64 Z2876 64),(R Z5021 u79 79)⟩,⟨⟨Z666,(R Z7244 u46 46),Z666,Z666⟩,Z1924,Z3357,(R (R Z5413 u90 90) u126 126)⟩,⟨⟨Z1023,(R Z7584 u46 46),Z1023,Z1023⟩,Z2189,Z3739,(R (R (R Z5638 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6842,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1347,(R (R Z2718 u114 114) u124 124),(R (R (R Z4800 u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z7057,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,Z1597,(R u57 Z2921 57),(R (R Z5089 u32 32) u96 96)⟩,⟨⟨(R Z729 u47 47),(R Z7316 u46 46),(R Z729 u47 47),(R Z729 u47 47)⟩,Z1971,Z3465,(R (R Z5513 u32 32) u96 96)⟩,⟨⟨Z1104,Z7695,Z1104,Z1104⟩,(R u106 Z2281 106),Z3833,Z5659⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6513,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1153,(R u111 Z2433 111),Z3882⟩,⟨⟨Z277,Z6908,Z277,Z277⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),(R u53 Z2755 53),(R Z4879 u78 78)⟩,⟨⟨(R u68 Z577 68),Z7135,(R u68 Z577 68),(R u68 Z577 68)⟩,Z1816,(R u57 (R u53 Z3110 53) 57),(R (R Z5235 u32 32) u96 96)⟩,⟨⟨Z938,(R Z7407 u46 46),Z938,Z938⟩,Z2031,Z3591,(R (R Z5593 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6739,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1179,(R u111 Z2485 111),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u4 Z341 4),Z6937,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1505,(R u53 Z2821 53),(R (R (R Z4982 u32 32) u79 79) u96 96)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z7193,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u53 Z1874 53),(R u64 Z3275 64),(R (R (R Z5341 u32 32) u90 90) u96 96)⟩,⟨⟨(R u4 Z989 4),(R Z7475 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2082,Z3696,(R (R (R Z5623 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6787,(R u4 Z158 4),(R u4 Z158 4)⟩,(R u57 Z1239 57),Z2649,(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨(R u68 Z379 68),Z6986,(R u68 Z379 68),(R u68 Z379 68)⟩,Z1564,Z2892,(R Z5032 u79 79)⟩,⟨⟨(R Z677 u46 46),Z7259,(R Z677 u46 46),(R Z677 u46 46)⟩,(R Z1948 u46 46),Z3415,(R (R Z5432 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),(R Z7601 u46 46),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2215 u47 47),Z3775,(R (R (R Z5642 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6859 u46 46),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1365,(R u53 Z2725 53),(R (R (R Z4826 u32 32) u78 78) u96 96)⟩,⟨⟨Z515,(R Z7064 u46 46),Z515,Z515⟩,(R (R Z1604 u79 79) u96 96),(R u57 Z2928 57),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨Z760,Z7343,Z760,Z760⟩,Z1976,Z3501,(R (R (R Z5519 u32 32) u96 96) u126 126)⟩,⟨⟨Z1116,(R Z7719 u46 46),Z1116,Z1116⟩,(R (R Z2319 u46 46) u47 47),Z3840,(R Z5678 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6715,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1158,(R u111 Z2444 111),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨Z302,(R Z6913 u46 46),Z302,Z302⟩,Z1471,(R u53 Z2762 53),(R (R (R Z4908 u32 32) u79 79) u96 96)⟩,⟨⟨(R u68 Z586 68),(R Z7159 u46 46),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u4 Z1833 4),(R u64 Z3173 64),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨Z966,(R Z7430 u46 46),Z966,Z966⟩,Z2055,Z3596,(R (R Z5597 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6764,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1186,(R Z2506 u128 128),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u4 Z351 4),(R Z6942 u46 46),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1509,(R u117 Z2835 117),(R (R (R Z4986 u32 32) u79 79) u96 96)⟩,⟨⟨Z653,Z7197,Z653,Z653⟩,(R u117 Z1905 117),Z3319,(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114)⟩,⟨⟨(R u68 Z1004 68),Z7502,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u106 Z2175 106),Z3722,(R (R (R Z5629 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z6802 u46 46),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1299,Z2666,(R (R Z4468 u32 32) u96 96)⟩,⟨⟨(R u1 Z398 1),Z6995,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1568,Z2901,(R Z5047 u79 79)⟩,⟨⟨Z710,Z7296,Z710,Z710⟩,Z1957,Z3428,(R (R (R Z5437 u32 32) u96 96) u114 114)⟩,⟨⟨(R u117 Z1065 117),(R Z7648 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u111 Z2233 111),Z3787,(R (R Z5646 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6879 u46 46),(R u65 Z213 65),(R u65 Z213 65)⟩,(R (R Z1389 u89 89) u123 123),(R u53 Z2732 53),(R (R (R Z4831 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z544 u79 79),Z7076,(R Z544 u79 79),(R Z544 u79 79)⟩,(R u65 Z1698 65),(R u57 Z3003 57),(R (R (R Z5121 u32 32) u96 96) u114 114)⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z7356,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,(R Z2001 u47 47),Z3540,Z5555⟩,⟨⟨Z1124,Z7754,Z1124,Z1124⟩,(R u111 Z2325 111),Z3861,(R Z5697 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6720,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1164,Z2454,(R Z4088 u79 79)⟩,⟨⟨(R Z329 u79 79),Z6923,(R Z329 u79 79),(R Z329 u79 79)⟩,Z1481,(R u117 Z2789 117),(R (R (R (R Z4939 u32 32) u79 79) u90 90) u96 96)⟩,⟨⟨(R u68 Z592 68),Z7178,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u4 Z1838 4),(R u111 Z3257 111),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨(R u4 Z973 4),Z7444,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2066,Z3651,(R (R Z5603 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6770,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R Z1208 u32 32),(R Z2581 u58 58),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u68 Z365 68),Z6961,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1519,(R u117 Z2846 117),(R (R (R Z4990 u32 32) u79 79) u96 96)⟩,⟨⟨Z658,(R Z7223 u46 46),Z658,Z658⟩,(R u117 Z1913 117),Z3351,(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126)⟩,⟨⟨(R u68 Z1012 68),(R Z7574 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u122 (R u106 Z2179 106) 122),Z3733,(R (R Z5634 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6825 u46 46),(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z1310 u58 58),Z2677,(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨Z440,(R Z7027 u46 46),Z440,Z440⟩,Z1573,(R Z2909 u128 128),(R Z5074 u90 90)⟩,⟨⟨Z717,Z7300,Z717,Z717⟩,Z1965,Z3458,(R (R (R Z5441 u32 32) u96 96) u126 126)⟩,⟨⟨Z1090,(R Z7683 u46 46),Z1090,Z1090⟩,Z2267,Z3805,(R (R (R (R Z5650 u32 32) u96 96) u124 124) u126 126)⟩⟩,⟨⟨⟨Z225,Z6891,Z225,Z225⟩,Z1394,(R u117 Z2740 117),(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124)⟩,⟨⟨(R u4 Z551 4),(R Z7114 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z1761 u114 114),(R u57 Z3013 57),Z5137⟩,⟨⟨Z864,(R Z7366 u46 46),Z864,Z864⟩,Z2010,Z3550,(R Z5564 u126 126)⟩,⟨⟨Z1128,(R Z7764 u46 46),Z1128,Z1128⟩,Z2376,Z3874,Z5807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5862 u114 114) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1141,(R u111 Z2429 111),Z3879⟩,⟨⟨Z270,Z6904,Z270,Z270⟩,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4868 u78 78)⟩,⟨⟨(R u4 Z563 4),Z7131,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1813,(R u64 Z3071 64),(R (R (R Z5195 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z7388 u46 46),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u111 Z2021 111),Z3583,(R (R Z5589 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6733,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1175,(R u111 Z2481 111),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u4 Z335 4),Z6934,(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R Z1498 u89 89) u125 125),(R u53 Z2818 53),(R Z4975 u79 79)⟩,⟨⟨Z609,(R Z7184 u46 46),Z609,Z609⟩,(R u68 Z1860 68),(R u64 Z3269 64),(R (R (R Z5327 u32 32) u90 90) u96 96)⟩,⟨⟨(R u4 Z984 4),(R Z7457 u46 46),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2078,Z3684,(R (R Z5617 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6782,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R Z1229 u96 96),Z2635,(R (R (R Z4460 u32 32) u96 96) u124 124)⟩,⟨⟨(R u68 Z373 68),(R Z6978 u46 46),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R (R Z1550 u78 78) u96 96) u126 126),(R u64 Z2877 64),(R Z5025 u79 79)⟩,⟨⟨Z669,Z7248,Z669,Z669⟩,Z1937,Z3359,(R (R Z5417 u90 90) u126 126)⟩,⟨⟨(R u53 Z1027 53),Z7586,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2198,Z3741,(R (R (R Z5639 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6843,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1349,(R u53 Z2722 53),(R Z4805 u78 78)⟩,⟨⟨Z493,Z7058,Z493,Z493⟩,(R (R Z1600 u79 79) u96 96),(R u57 Z2922 57),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R Z731 u47 47),(R Z7328 u46 46),(R Z731 u47 47),(R Z731 u47 47)⟩,Z1972,Z3467,(R (R Z5516 u32 32) u96 96)⟩,⟨⟨Z1105,(R Z7701 u46 46),Z1105,Z1105⟩,(R Z2293 u124 124),Z3835,(R Z5661 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6517 u46 46),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1154,(R u111 Z2435 111),Z3884⟩,⟨⟨(R Z279 u78 78),Z6909,(R Z279 u78 78),(R Z279 u78 78)⟩,Z1447,(R u53 Z2758 53),(R Z4894 u78 78)⟩,⟨⟨(R u68 Z580 68),(R Z7141 u46 46),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u4 Z1825 4),(R u57 (R u53 Z3116 53) 57),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z942,(R Z7419 u46 46),Z942,Z942⟩,Z2033,Z3593,(R (R Z5594 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6742,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1180,(R u111 Z2487 111),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u4 Z345 4),Z6938,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1506,(R u53 Z2822 53),(R (R (R Z4983 u32 32) u79 79) u96 96)⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z7194,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,(R u53 Z1879 53),(R u64 Z3276 64),(R (R (R Z5343 u32 32) u90 90) u96 96)⟩,⟨⟨(R u4 Z990 4),(R Z7479 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u57 Z2095 57),Z3718,(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6788,(R u68 Z160 68),(R u68 Z160 68)⟩,(R u57 Z1242 57),(R (R Z2660 u113 113) u123 123),(R (R Z4465 u32 32) u96 96)⟩,⟨⟨Z384,Z6987,Z384,Z384⟩,Z1565,Z2895,(R (R Z5033 u79 79) u124 124)⟩,⟨⟨Z706,(R Z7261 u46 46),Z706,Z706⟩,(R Z1949 u46 46),Z3422,(R (R Z5434 u32 32) u96 96)⟩,⟨⟨(R u117 Z1056 117),Z7638,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u111 Z2220 111),Z3778,(R (R Z5643 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6865 u46 46),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1367,(R u53 Z2728 53),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨⟨Z517,Z7071,Z517,Z517⟩,(R u1 Z1672 1),(R (R u57 Z2929 57) u58 58),(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z762,(R Z7349 u46 46),Z762,Z762⟩,Z1977,Z3503,(R (R Z5520 u32 32) u96 96)⟩,⟨⟨Z1118,(R Z7723 u46 46),Z1118,Z1118⟩,(R Z2320 u46 46),Z3841,Z5679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6716,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1160,(R u111 (R Z2449 u79 79) 111),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨Z303,Z6917,Z303,Z303⟩,Z1472,(R u53 Z2763 53),(R (R Z4918 u79 79) u124 124)⟩,⟨⟨(R u68 Z587 68),(R Z7163 u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u4 Z1834 4),(R (R Z3183 u46 46) u58 58),(R (R Z5243 u32 32) u96 96)⟩,⟨⟨Z967,Z7434,Z967,Z967⟩,Z2056,Z3613,(R (R Z5599 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6767,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1203 u32 32),(R u57 (R u53 Z2512 53) 57),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R u4 Z352 4),Z6949,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1510,(R u117 Z2836 117),(R (R (R Z4987 u32 32) u79 79) u96 96)⟩,⟨⟨Z654,(R Z7198 u46 46),Z654,Z654⟩,(R u117 Z1907 117),Z3331,(R (R (R Z5347 u32 32) u90 90) u96 96)⟩,⟨⟨(R u68 Z1006 68),(R Z7518 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u122 (R u106 Z2176 106) 122),Z3725,(R (R (R Z5630 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z6814 u46 46),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1300,Z2667,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96)⟩,⟨⟨(R u65 Z415 65),(R Z6997 u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1569,(R Z2906 u128 128),(R (R Z5052 u79 79) u126 126)⟩,⟨⟨Z711,Z7297,Z711,Z711⟩,Z1959,Z3430,(R (R Z5438 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),(R Z7656 u46 46),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R Z2239 u105 105) u123 123),Z3789,(R (R (R Z5647 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6885,(R u65 Z214 65),(R u65 Z214 65)⟩,(R (R Z1390 u89 89) u123 123),(R u53 Z2735 53),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114)⟩,⟨⟨(R Z545 u79 79),(R Z7078 u46 46),(R Z545 u79 79),(R Z545 u79 79)⟩,Z1712,(R u57 Z3010 57),(R (R (R Z5124 u32 32) u96 96) u124 124)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z7357,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,(R Z2003 u47 47),Z3545,(R Z5556 u124 124)⟩,⟨⟨Z1125,(R Z7755 u46 46),Z1125,Z1125⟩,(R u111 Z2336 111),Z3866,(R Z5707 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6725,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1165,(R u64 Z2471 64),(R Z4092 u79 79)⟩,⟨⟨Z330,Z6924,Z330,Z330⟩,Z1487,Z2806,(R (R Z4948 u79 79) u90 90)⟩,⟨⟨Z595,Z7179,Z595,Z595⟩,(R u68 Z1848 68),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z5266 u126 126)⟩,⟨⟨(R u4 Z976 4),Z7447,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2070,Z3671,(R (R Z5604 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6773,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1212,(R Z2582 u58 58),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R u68 Z366 68),Z6962,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1520,(R u117 Z2847 117),(R (R Z4999 u79 79) u124 124)⟩,⟨⟨Z660,Z7228,Z660,Z660⟩,(R u117 Z1914 117),Z3352,(R (R (R Z5351 u32 32) u90 90) u96 96)⟩,⟨⟨(R u68 Z1013 68),Z7576,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u122 (R u106 Z2181 106) 122),Z3735,(R (R (R Z5635 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6829,(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1311 u58 58),Z2698,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96)⟩,⟨⟨Z446,Z7042,Z446,Z446⟩,Z1590,(R Z2910 u128 128),(R (R (R Z5075 u32 32) u90 90) u96 96)⟩,⟨⟨Z719,Z7301,Z719,Z719⟩,Z1966,Z3460,(R (R Z5442 u32 32) u96 96)⟩,⟨⟨Z1098,Z7688,Z1098,Z1098⟩,(R Z2268 u42 42),Z3806,(R (R (R Z5651 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨Z228,Z6895,Z228,Z228⟩,Z1398,(R u117 Z2741 117),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126)⟩,⟨⟨(R u4 Z554 4),Z7118,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1765,(R u57 Z3014 57),Z5164⟩,⟨⟨Z879,(R Z7373 u46 46),Z879,Z879⟩,(R u111 Z2012 111),Z3566,(R (R Z5575 u114 114) u126 126)⟩,⟨⟨Z1129,(R Z7823 u46 46),Z1129,Z1129⟩,(R u106 Z2379 106),Z3875,(R (R Z5814 u124 124) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15444 ok15444)
