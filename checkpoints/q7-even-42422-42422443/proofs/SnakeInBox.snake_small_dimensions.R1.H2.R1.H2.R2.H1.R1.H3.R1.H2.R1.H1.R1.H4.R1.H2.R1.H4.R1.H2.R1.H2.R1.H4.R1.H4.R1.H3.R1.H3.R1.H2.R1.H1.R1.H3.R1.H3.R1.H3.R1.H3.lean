import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s17782 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 786522) (lf 90117) (lf 90117)) (node (lf 34637904994319) (lf 7969885240535582031904) (lf 34637904994319) (lf 34637904994319)) (lf 811043) (lf 3457359)) (node (node (lf 1812045835) (lf 1152999579327774732) (lf 1812045835) (lf 1812045835)) (node (lf 66524279136309) (lf 1153040264479834172) (lf 66524279136309) (lf 66524279136309)) (lf 2089135) (lf 3441021)) (node (node (lf 117657945956486) (lf 1153024868229808142) (lf 117657945956486) (lf 117657945956486)) (lf 56630687948871) (lf 16577781975) (lf 1035945571099918422)) (node (node (lf 11208532131) (lf 7674701301061115166742) (lf 11208532131) (lf 11208532131)) (lf 14430134419) (lf 3178765) (lf 131953475846196))) (node (node (node (lf 1597579) (lf 15301836900) (lf 1597579) (lf 1597579)) (node (lf 11216124826914795094032) (lf 1153022670682914852) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 15638257863) (lf 3342681)) (node (node (lf 7600842263877932630150) (lf 1153022669072302092) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124557991190806554) (lf 999917877820325958) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 974965) (lf 927837189810274350)) (node (node (lf 14563877015) (lf 999881590580625428) (lf 14563877015) (lf 14563877015)) (lf 7047094345) (lf 141303956185273) (lf 139647037456508)) (node (node (lf 56628540203047) (lf 6493974574551758274586) (lf 56628540203047) (lf 56628540203047)) (lf 122610110881991) (lf 3522847) (lf 16107044918))) (node (node (node (lf 581639) (lf 126452159529050) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 999907980068044838) (lf 12148170899) (lf 12148170899)) (lf 108807751488355205353373736) (lf 3408231)) (node (node (lf 11879456911) (lf 7010438366023221690382) (lf 11879456911) (lf 11879456911)) (lf 12685058221) (lf 1728691) (lf 12483338298)) (node (node (lf 1319067) (lf 5903651740395191353366) (lf 1319067) (lf 1319067)) (lf 1712269) (lf 1711436586065690684) (lf 98967723868206)) (node (node (lf 7046766629) (lf 1153025968546758682) (lf 7046766629) (lf 7046766629)) (lf 66526426882133) (lf 3522863) (lf 1080966172667183162))) (node (node (node (lf 1253511) (lf 846777891659677752) (lf 1253511) (lf 1253511)) (node (lf 134702591025301) (lf 1153024871048380472) (lf 134702591025301) (lf 134702591025301)) (lf 811051) (lf 3482023)) (node (node (lf 12013723795) (lf 7231844330904412749838) (lf 12013723795) (lf 12013723795)) (lf 17047216314) (lf 2023543) (lf 1089660)) (node (node (lf 4228128795) (lf 1153009475603660822) (lf 4228128795) (lf 4228128795)) (lf 13893165199) (lf 141304358969585) (lf 927837189072076846)) (node (node (lf 3959808043) (lf 7010555469509138186272) (lf 3959808043) (lf 3959808043)) (lf 1558312547386998810) (lf 3506491) (lf 737364)))) (node (node (node (node (lf 155659) (lf 16643981402) (lf 155659) (lf 155659)) (node (lf 11142112669538808283150) (lf 999913477223612448) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 107598678076773038304280612) (lf 3260753)) (node (node (lf 9597722763) (lf 7674521151578461880332) (lf 9597722763) (lf 9597722763)) (node (lf 11511308765289616048152) (lf 1153030369009254462) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 62129454063665) (lf 3359103)) (node (node (lf 2214797335) (lf 999906878945787918) (lf 2214797335) (lf 2214797335)) (lf 7896134315035445444742) (lf 13872496543863466164280) (lf 9060483162)) (node (node (lf 55528894341157) (lf 999906879482658838) (lf 55528894341157) (lf 55528894341157)) (lf 46734814781461) (lf 3326221) (lf 1026919677798547508))) (node (node (node (lf 7158066364012550996100) (lf 139653412798566) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030833297) (lf 1153018272770555942) (lf 132503030833297) (lf 132503030833297)) (lf 1108013067185733798) (lf 3473755)) (node (node (lf 1140973581) (lf 1153025967607234572) (lf 1140973581) (lf 1140973581)) (node (lf 104466222637210) (lf 1153049061244076102) (lf 104466222637210) (lf 104466222637210)) (lf 974947) (lf 12080685108)) (node (node (lf 12416458905) (lf 7231862348601457147924) (lf 12416458905) (lf 12416458905)) (lf 14564270279) (lf 9445854497302812360888) (lf 102266124582956)) (node (node (lf 783718705347707014) (lf 999887088541499418) (lf 783718705347707014) (lf 783718705347707014)) (lf 135804250415255) (lf 3227941) (lf 131948912312374))) (node (node (node (lf 1630343) (lf 1144046255204171888) (lf 1630343) (lf 1630343)) (node (lf 31339638579221) (lf 140752387883046) (lf 31339638579221) (lf 31339638579221)) (lf 132506789388489) (lf 3539303)) (node (node (lf 11879587985) (lf 999881590177972238) (lf 11879587985) (lf 11879587985)) (lf 4228341815) (lf 8121131109) (lf 1089620)) (node (node (lf 1548443) (lf 7674539171474529533974) (lf 1548443) (lf 1548443)) (lf 44535523106831) (lf 1720444884832141374) (lf 11677384750)) (node (node (lf 11342766245) (lf 1153035864151556122) (lf 11342766245) (lf 11342766245)) (lf 103972048106303450790821912) (lf 3309873) (lf 1080966173472718906))) (node (node (node (lf 1253509) (lf 891816086956720188) (lf 1253509) (lf 1253509)) (node (lf 9002839869819446395028) (lf 1153030368606601272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8389533805) (lf 3424627)) (node (node (lf 1220629) (lf 1153009475066789902) (lf 1220629) (lf 1220629)) (lf 4765294659) (lf 8121147447) (lf 17046757502)) (node (node (lf 1812127759) (lf 7674593214670058078230) (lf 1812127759) (lf 1812127759)) (lf 62128917192783) (lf 3162371) (lf 1026916380874407982)) (node (node (lf 33538393350157) (lf 7010591498306157215776) (lf 33538393350157) (lf 33538393350157)) (lf 14967029966) (lf 3547567) (lf 16107044948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15435874400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155279) (lf 1044957170078908448) (lf 105015240155279) (lf 105015240155279)) (lf 134155989721284) (lf 3424599)) (node (node (lf 1206973497100812292) (lf 6493974566855176880140) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 136351858458776) (lf 1153040264614051902) (lf 136351858458776) (lf 136351858458776)) (lf 16175145169) (lf 3473791)) (node (node (lf 3825410069) (lf 1153035863346249742) (lf 3825410069) (lf 3825410069)) (lf 4899528773) (lf 136905775456473) (lf 126452897726560)) (node (node (lf 125905692565667) (lf 1153030366324899862) (lf 125905692565667) (lf 125905692565667)) (lf 12544308436063486509076) (lf 3277077) (lf 12482723894))) (node (node (node (lf 565253) (lf 16644014200) (lf 565253) (lf 565253)) (node (lf 1080961229026295952) (lf 8560118003799113007142) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 57731273498665) (lf 3375457)) (node (node (lf 2214731789) (lf 140752387670028) (lf 2214731789) (lf 2214731789)) (node (lf 33539064504365) (lf 1153049061915164752) (lf 33539064504365) (lf 33539064504365)) (lf 811059) (lf 1089590)) (node (node (lf 6107389979) (lf 1153018271562596372) (lf 6107389979) (lf 6107389979)) (lf 15638012101) (lf 9445854496202495295672) (lf 11543461932)) (node (node (lf 1035923583015338118) (lf 7010555466210603302938) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9076798002144061571270) (lf 3211559) (lf 12482986042))) (node (node (node (lf 335889) (lf 846759199962005526) (lf 335889) (lf 335889)) (node (lf 33538661720085) (lf 999903582692556848) (lf 33538661720085) (lf 33538661720085)) (lf 8855486620552901755048) (lf 3309929)) (node (node (lf 1204243) (lf 7010456380421731205134) (lf 1204243) (lf 1204243)) (lf 8523341883) (lf 8389566549) (lf 1106010)) (node (node (lf 1319053) (lf 6125039690877872898070) (lf 1319053) (lf 1319053)) (lf 1504245711217672206) (lf 141304358953183) (lf 117659421818926)) (node (node (lf 11879653541) (lf 140752387784730) (lf 11879653541) (lf 11879653541)) (lf 136354006221000) (lf 3211577) (lf 13825163342))) (node (node (node (lf 1384593) (lf 1044938474623098940) (lf 1384593) (lf 1384593)) (node (lf 34638441930791) (lf 140752388030520) (lf 34638441930791) (lf 34638441930791)) (lf 1974503) (lf 3408249)) (node (node (lf 10182981059645284720644) (lf 1153012773601722382) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1613893) (lf 7986798679) (lf 9060434004)) (node (node (lf 1288063580436119566) (lf 999895884366217238) (lf 1288063580436119566) (lf 1288063580436119566)) (lf 14027448465) (lf 3547567) (lf 1035926877187260468)) (node (node (lf 103365905588388) (lf 1153024869437767712) (lf 103365905588388) (lf 103365905588388)) (lf 139652943757518) (lf 3260741) (lf 14362034262)))) (node (node (node (node (lf 1335431) (lf 17046683744) (lf 1335431) (lf 1335431)) (node (lf 11745419407) (lf 7010510435711887654948) (lf 11745419407) (lf 11745419407)) (lf 1892455) (lf 3211609)) (node (node (lf 5301985295) (lf 999889286625263628) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 1153030369411907652) (lf 1531963) (lf 1531963)) (lf 16174948529) (lf 11543085063)) (node (node (lf 5973155865) (lf 140752387686414) (lf 5973155865) (lf 5973155865)) (lf 5436416069) (lf 136905641238745) (lf 1080990363466727526)) (node (node (lf 6641602578041397330052) (lf 1153040261929697302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12618104419557713788950) (lf 3277079) (lf 737334))) (node (node (node (lf 1613957) (lf 1080977168588996686) (lf 1613957) (lf 1613957)) (node (lf 3959873587) (lf 7231979452087373643814) (lf 3959873587) (lf 3959873587)) (lf 66527500738633) (lf 3391845)) (node (node (lf 5436088337) (lf 5903633721598635327502) (lf 5436088337) (lf 5436088337)) (lf 1423171021246464044) (lf 2007251) (lf 9060433974)) (node (node (lf 102264984453258) (lf 999907978860085268) (lf 102264984453258) (lf 102264984453258)) (lf 6107553867) (lf 1007675) (lf 131952938975276)) (node (node (lf 3825541159) (lf 1153024869035114522) (lf 3825541159) (lf 3825541159)) (lf 9076798002144061472918) (lf 3408175) (lf 131953878499386))) (node (node (node (lf 598057) (lf 846767996055027750) (lf 598057) (lf 598057)) (node (lf 101716973740197) (lf 1153035865627951152) (lf 101716973740197) (lf 101716973740197)) (lf 893027) (lf 3285391)) (node (node (lf 10134659219) (lf 1153006176531857422) (lf 10134659219) (lf 10134659219)) (lf 8523341871) (lf 7852433461) (lf 15436144742)) (node (node (lf 1548429) (lf 7231844335302459260950) (lf 1548429) (lf 1548429)) (lf 14966989007) (lf 141304358756543) (lf 131953073193006)) (node (node (lf 15637815465) (lf 6789149504627947126816) (lf 15637815465) (lf 15637815465)) (lf 1117012018962432152) (lf 3359035) (lf 131955220676686))) (node (node (node (lf 1646761) (lf 5903597691702104670220) (lf 1646761) (lf 1646761)) (node (lf 93696104730989123407855654) (lf 1153029269363392572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2089191) (lf 3219847)) (node (node (lf 84023517546404981246148614) (lf 7010591488410552565774) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 97926681115941660810297348) (lf 16712130791) (lf 136348502523988)) (node (node (lf 6509830161) (lf 999900282412793878) (lf 6509830161) (lf 6509830161)) (lf 5839167571) (lf 3227913) (lf 117659824472116)) (node (node (lf 1433647) (lf 1153025968949411872) (lf 1433647) (lf 1433647)) (lf 193520556703776) (lf 3211591) (lf 131955757547606))))) (node (node (node (node (node (lf 90119) (lf 15301640282) (lf 90119) (lf 90119)) (node (lf 34637770711055) (lf 999907979665391648) (lf 34637770711055) (lf 34637770711055)) (lf 1876069) (lf 3490127)) (node (node (lf 2885787659) (lf 5903624713299868942348) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136281) (lf 140752388063292) (lf 66524279136281) (lf 66524279136281)) (lf 1695919) (lf 3473789)) (node (node (lf 117657878806662) (lf 7674701296663068655630) (lf 117657878806662) (lf 117657878806662)) (lf 98530627489893313900199942) (lf 2039929) (lf 1080981567373705302)) (node (node (lf 12013838499) (lf 999903580947726358) (lf 12013838499) (lf 12013838499)) (lf 117661905731730) (lf 3195149) (lf 12080611380))) (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (node (lf 11216124826914660876304) (lf 999902482375606308) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 15638257831) (lf 3359067)) (node (node (lf 927837190414786694) (lf 999902480764993548) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015911276699) (lf 1153040265150922822) (lf 105015911276699) (lf 105015911276699)) (lf 958563) (lf 95666572099630)) (node (node (lf 10805780629) (lf 6789122476433113088020) (lf 10805780629) (lf 10805780629)) (lf 7047159881) (lf 141303956054201) (lf 95669054717996)) (node (node (lf 88858040197222780681601030) (lf 7010483408616565243930) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 135804653084887) (lf 3211553) (lf 16643981366))) (node (node (node (lf 1171591) (lf 131949717749850) (lf 1171591) (lf 1171591)) (node (lf 12550824099) (lf 999913477626265638) (lf 12550824099) (lf 12550824099)) (lf 132506789404901) (lf 3424615)) (node (node (lf 14026940559) (lf 7231799294908138962958) (lf 14026940559) (lf 14026940559)) (lf 103916332548268) (lf 135256306499762) (lf 12483354682)) (node (node (lf 10403094669) (lf 6493947550754970746902) (lf 10403094669) (lf 10403094669)) (lf 1613965) (lf 14020088513050675347516) (lf 7600869301964008489006)) (node (node (lf 3825606697) (lf 1153029267081691162) (lf 3825606697) (lf 3825606697)) (lf 66526963769431) (lf 3211569) (lf 1080966172667232314))) (node (node (node (lf 1384583) (lf 882806688678707256) (lf 1384583) (lf 1384583)) (node (lf 6936804533563976614036) (lf 7674701319752812838968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 614443) (lf 3539313)) (node (node (lf 14161207443) (lf 7674566188674247294990) (lf 14161207443) (lf 14161207443)) (lf 139650796044462) (lf 8523817079) (lf 1015815)) (node (node (lf 2214780943) (lf 999889287296352278) (lf 2214780943) (lf 2214780943)) (lf 14966972559) (lf 17249059064) (lf 95665833852974)) (node (node (lf 1417261) (lf 7674638256163890004000) (lf 1417261) (lf 1417261)) (lf 12765696388194831515674) (lf 3522875) (lf 786516)))) (node (node (node (node (lf 286731) (lf 1015898) (lf 286731) (lf 286731)) (node (lf 105015240155303) (lf 1153035864554209312) (lf 105015240155303) (lf 105015240155303)) (lf 107598678076771388835266596) (lf 3342673)) (node (node (lf 10403045515) (lf 999881590043754508) (lf 10403045515) (lf 10403045515)) (node (lf 136901614280873) (lf 999913479236878398) (lf 136901614280873) (lf 136901614280873)) (lf 1657386792527921232) (lf 3383707)) (node (node (lf 3825410071) (lf 1153029266276384782) (lf 3825410071) (lf 3825410071)) (lf 8486430125394151096454) (lf 13872496543863466033208) (lf 126452897726554)) (node (node (lf 88253503491431971867082756) (lf 1153029266813255702) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 48933972254741) (lf 3178773) (lf 1080962874132348980))) (node (node (node (lf 106501) (lf 136355548954736) (lf 106501) (lf 106501)) (node (lf 797232803100295312) (lf 7010591501604692099110) (lf 797232803100295312) (lf 797232803100295312)) (lf 1908841) (lf 3490139)) (node (node (lf 2214731791) (lf 999913475881435148) (lf 2214731791) (lf 2214731791)) (node (lf 103366643826842) (lf 999917878491414608) (lf 103366643826842) (lf 103366643826842)) (lf 974931) (lf 12080021511)) (node (node (lf 14563942553) (lf 1153011674492731412) (lf 14563942553) (lf 14563942553)) (lf 15638012103) (lf 9445854497302812229816) (lf 113261241024556)) (node (node (lf 8486285992611741450374) (lf 8560009910810986151962) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 122609976631495) (lf 3260709) (lf 1117019159478976566))) (node (node (node (lf 204807) (lf 846753702403866636) (lf 204807) (lf 204807)) (node (lf 33538930286629) (lf 1153022671488221232) (lf 33538930286629) (lf 33538930286629)) (lf 136904835899561) (lf 3178857)) (node (node (lf 14027071633) (lf 1153003977508569102) (lf 14027071633) (lf 14027071633)) (lf 69823216705591) (lf 8121131093) (lf 1106004)) (node (node (lf 10805747853) (lf 999883789738131478) (lf 10805747853) (lf 10805747853)) (lf 1504246261309063238) (lf 1720444884832141374) (lf 102266258800686)) (node (node (lf 11879653543) (lf 999917874867535898) (lf 11879653543) (lf 11879653543)) (lf 103972048137830297584074776) (lf 3424565) (lf 9372026955618059157562))) (node (node (node (lf 1384581) (lf 936852083230507068) (lf 1384581) (lf 1384581)) (node (lf 9002857884217955877012) (lf 999913478834225208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8389501029) (lf 3473779)) (node (node (lf 10182836929063844724740) (lf 999889286759481358) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 13356277955) (lf 8523800679) (lf 1035941173053407310)) (node (node (lf 4228079639) (lf 999890386807996438) (lf 4228079639) (lf 4228079639)) (lf 62128917192777) (lf 3195139) (lf 1035923580129165358)) (node (node (lf 33538124849165) (lf 999900283083882528) (lf 33538124849165) (lf 33538124849165)) (lf 17047478486) (lf 3178821) (lf 16643981396)))) (node (node (node (node (lf 1335429) (lf 16107044960) (lf 1335429) (lf 1335429)) (node (lf 12819243183) (lf 140752387833888) (lf 12819243183) (lf 12819243183)) (lf 134155989721252) (lf 3473751)) (node (node (lf 1206988890263601156) (lf 7674566187574735667212) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1116994424494424216) (lf 1044957172092174398) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 16175145137) (lf 3506559)) (node (node (lf 5972893717) (lf 999917874062229518) (lf 5972893717) (lf 5972893717)) (lf 5436416071) (lf 136905775456441) (lf 139647037456480)) (node (node (lf 125906229436579) (lf 999913476552523798) (lf 125906229436579) (lf 125906229436579)) (lf 1761367) (lf 3293461) (lf 13825065014))) (node (node (node (lf 1155205) (lf 139654620758136) (lf 1155205) (lf 1155205)) (node (lf 1080961228892078224) (lf 1153022670817132582) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 66528037642343) (lf 3408225)) (node (node (lf 3288473613) (lf 999880490666328078) (lf 3288473613) (lf 3288473613)) (node (lf 68723570860085) (lf 140752388292696) (lf 68723570860085) (lf 68723570860085)) (lf 679987) (lf 1105974)) (node (node (lf 10404369013426299748362) (lf 1153022669609173012) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 14564335817) (lf 1024123) (lf 11543511084)) (node (node (lf 1384489) (lf 999895884634652698) (lf 1384489) (lf 1384489)) (lf 8191327264458147414166) (lf 3260711) (lf 12483035194))) (node (node (node (lf 598033) (lf 846761398985261082) (lf 598033) (lf 598033)) (node (lf 93091568025198314593337380) (lf 1153025970023153712) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9150634525732254580904) (lf 3342697)) (node (node (lf 1543675923) (lf 7231817309306648477710) (lf 1543675923) (lf 1543675923)) (lf 4228309039) (lf 8389566517) (lf 1106016)) (node (node (lf 1548449) (lf 6493974572352735019030) (lf 1548449) (lf 1548449)) (lf 122609573945543) (lf 141304358953151) (lf 11677679662)) (node (node (lf 12416524453) (lf 1153049058291286042) (lf 12416524453) (lf 12416524453)) (lf 119311374549144) (lf 3227961) (lf 13825212494))) (node (node (node (lf 1646737) (lf 140750105632828) (lf 1646737) (lf 1646737)) (node (lf 34638441930775) (lf 1153049060304551992) (lf 34638441930775) (lf 34638441930775)) (lf 2089201) (lf 3424633)) (node (node (lf 12147925139) (lf 7010555459613533536270) (lf 12147925139) (lf 12147925139)) (lf 55531042054213) (lf 7986798647) (lf 125353251864660)) (node (node (lf 1288063580033433614) (lf 1153018271696814102) (lf 1288063580033433614) (lf 1288063580033433614)) (lf 16174948553) (lf 3383707) (lf 102266661453876)) (node (node (lf 96768634421388) (lf 7674701306558673305632) (lf 96768634421388) (lf 96768634421388)) (lf 53332287299617) (lf 3293509) (lf 14362083414)))) (node (node (node (node (lf 1597575) (lf 126459138850916) (lf 1597575) (lf 1597575)) (node (lf 12819226767) (lf 1153012775078117412) (lf 12819226767) (lf 12819226767)) (lf 57731273252903) (lf 3227993)) (node (node (lf 113811198713999) (lf 7674638245168773726220) (lf 113811198713999) (lf 113811198713999)) (node (lf 33539064422427) (lf 140752388128836) (lf 33539064422427) (lf 33539064422427)) (lf 141303419314353) (lf 11543830572)) (node (node (lf 10268893333) (lf 1153049057485979662) (lf 10268893333) (lf 10268893333)) (lf 5973286981) (lf 136905641238713) (lf 126452159528967)) (node (node (lf 8412490009117514285188) (lf 1044957169407819798) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12618104419007622332438) (lf 3162395) (lf 786486))) (node (node (node (lf 122887) (lf 1144046255204073556) (lf 122887) (lf 122887)) (node (lf 3959840787) (lf 7674701309857208188966) (lf 3959840787) (lf 3959840787)) (lf 66527500738601) (lf 3424613)) (node (node (lf 5436219409) (lf 6124994650483552600078) (lf 5436219409) (lf 5436219409)) (lf 103916399665325) (lf 2007219) (lf 125353251864630)) (node (node (lf 10805797013) (lf 999913476418306068) (lf 10805797013) (lf 10805797013)) (lf 6107521091) (lf 1711436586065756268) (lf 136350985551916)) (node (node (lf 7046766631) (lf 7674701303260138422298) (lf 7046766631) (lf 7046766631)) (lf 9076798001593970114710) (lf 3440943) (lf 12483264570))) (node (node (node (lf 79791760605869320014184452) (lf 846773493613166640) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 101716973740181) (lf 1153040263674527792) (lf 101716973740181) (lf 101716973740181)) (lf 893003) (lf 3375473)) (node (node (lf 12013707411) (lf 6493974567954688507918) (lf 12013707411) (lf 12013707411)) (lf 140200551866543) (lf 16712114405) (lf 16107217008)) (node (node (lf 846764701211852940) (lf 7674566193072293806102) (lf 846764701211852940) (lf 846764701211852940)) (lf 122609573945487) (lf 140204310257855) (lf 136351119769646)) (node (node (lf 15637881001) (lf 7010510433512864399392) (lf 15637881001) (lf 15637881001)) (lf 136354006106264) (lf 3391803) (lf 136353267253326))) (node (node (node (lf 7379454317793767374980) (lf 6493893502061884063756) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93696104730989123407855638) (lf 1153030368875036732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892559) (lf 3375485)) (node (node (lf 83573018345606) (lf 999900281875922958) (lf 83573018345606) (lf 83573018345606)) (lf 15369543875) (lf 16712130775) (lf 9060712532)) (node (node (lf 1297089471455625232) (lf 1153022669743390742) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 6107603027) (lf 3260681) (lf 12080332852)) (node (node (lf 26941189349391) (lf 999906880153747488) (lf 26941189349391) (lf 26941189349391)) (lf 827491) (lf 3293511) (lf 136353804124246))))) (node (node (node (node (node (lf 155655) (lf 15435874394) (lf 155655) (lf 155655)) (node (lf 11142112670088899674126) (lf 1153030366995988512) (lf 11142112670088899674126) (lf 11142112670088899674126)) (lf 57731139018789) (lf 3211601)) (node (node (lf 5033271307) (lf 6051198665889813790732) (lf 5033271307) (lf 5033271307)) (node (lf 11511025036863824265240) (lf 1153049060572987452) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1974385) (lf 3506557)) (node (node (lf 1253401) (lf 999903580410855438) (lf 1253401) (lf 1253401)) (lf 98531217821732469624815622) (lf 66527500640313) (lf 1117010364392734806)) (node (node (lf 97867676287139) (lf 8560145016600784257046) (lf 97867676287139) (lf 97867676287139)) (lf 48933972369477) (lf 3244301) (lf 139650057355316))) (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (node (lf 132503030849709) (lf 1153024869706203172) (lf 132503030849709) (lf 132503030849709)) (lf 128108608413863) (lf 3391835)) (node (node (lf 927837190347636870) (lf 1153024868095590412) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 104466222637234) (lf 1044957172629045318) (lf 104466222637234) (lf 104466222637234)) (lf 958547) (lf 1080959577141149742)) (node (node (lf 12416393365) (lf 999887088138846228) (lf 12416393365) (lf 12416393365)) (lf 13490512069) (lf 136904835801273) (lf 98967589650476)) (node (node (lf 88859811084653856798556166) (lf 7231844337501482516506) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 122610110881943) (lf 3244321) (lf 1015862))) (node (node (node (lf 1237127) (lf 1080989262411497568) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 999917875672842278) (lf 12550824083) (lf 12550824083)) (lf 136905372803303) (lf 3457383)) (node (node (lf 10805715085) (lf 7305586271203111387150) (lf 10805715085) (lf 10805715085)) (lf 1564735) (lf 2007157) (lf 1026922978548154426)) (node (node (lf 1269909) (lf 7010456384819777716246) (lf 1269909) (lf 1269909)) (lf 13960249484) (lf 2089087) (lf 810743596478529582)) (node (node (lf 7046832169) (lf 1153030366593335322) (lf 7046832169) (lf 7046832169)) (lf 66526963769429) (lf 3244337) (lf 1080966172667281466))) (node (node (node (lf 1646727) (lf 855787289937690684) (lf 1646727) (lf 1646727)) (node (lf 9002857885867424759972) (lf 999903583229427768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 13355992207900459745322) (lf 3359091)) (node (node (lf 12013756563) (lf 999887087736193038) (lf 12013756563) (lf 12013756563)) (lf 17047216302) (lf 8121147495) (lf 1106044)) (node (node (lf 4228128791) (lf 6789149499130388987926) (lf 4228128791) (lf 4228128791)) (lf 999913480378695822) (lf 17249059056) (lf 1080959575597514798)) (node (node (lf 33538393350181) (lf 999895885037305888) (lf 33538393350181) (lf 33538393350181)) (lf 140202699579599) (lf 3244349) (lf 15301640276)))) (node (node (node (node (lf 548875) (lf 17046683738) (lf 548875) (lf 548875)) (node (lf 97318524477583) (lf 999917875270189088) (lf 97318524477583) (lf 97318524477583)) (lf 134705812644005) (lf 3424597)) (node (node (lf 1155085) (lf 8559964867118130970636) (lf 1155085) (lf 1155085)) (node (lf 101716906541208) (lf 1153035866567475262) (lf 101716906541208) (lf 101716906541208)) (lf 1657386792527921200) (lf 3408255)) (node (node (lf 5972893719) (lf 1153030365788028942) (lf 5972893719) (lf 5972893719)) (lf 8486466154191170060422) (lf 13872496542763149099064) (lf 9060712538)) (node (node (lf 88255274414891845003001860) (lf 7674737329858134196246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12544308436063486623812) (lf 3195157) (lf 8855464075059188760628))) (node (node (node (lf 172037) (lf 16107143280) (lf 172037) (lf 172037)) (node (lf 1080961229026328744) (lf 7231952430489609371686) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 62129454243941) (lf 3539291)) (node (node (lf 3288473615) (lf 1153035863212032012) (lf 3288473615) (lf 3288473615)) (node (lf 104466155454618) (lf 1044957173300133968) (lf 104466155454618) (lf 104466155454618)) (lf 974899) (lf 12080701492)) (node (node (lf 14564139161) (lf 6789149498030877360148) (lf 14564139161) (lf 14564139161)) (lf 14027399365) (lf 9187586568371679461560) (lf 11543412780)) (node (node (lf 1035920284480454790) (lf 1153009475872096282) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 122609976533143) (lf 3309861) (lf 113262180548666))) (node (node (node (lf 335879) (lf 846754801915494414) (lf 335879) (lf 335879)) (node (lf 33538930286613) (lf 999902483180912688) (lf 33538930286613) (lf 33538930286613)) (lf 136905372803273) (lf 3211625)) (node (node (lf 14027202705) (lf 5903651735997144842254) (lf 14027202705) (lf 14027202705)) (lf 4228341807) (lf 8121131061) (lf 14362402902)) (node (node (lf 1319061) (lf 8559982887014198624278) (lf 1319061) (lf 1319061)) (lf 1504246261309063182) (lf 210015244730430) (lf 113261375242286)) (node (node (lf 12416524455) (lf 1153040262198132762) (lf 12416524455) (lf 12416524455)) (lf 103972048137830297449857048) (lf 3408183) (lf 13825114190))) (node (node (node (lf 1646725) (lf 972880880249536572) (lf 1646725) (lf 1646725)) (node (lf 9002857885867424645268) (lf 1153035866164822072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7315693613) (lf 3252619)) (node (node (lf 10182981044251920580612) (lf 1153011674090078222) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 14161584323) (lf 8523800663) (lf 113258019799047)) (node (node (lf 4228079631) (lf 1153012774138593302) (lf 4228079631) (lf 4228079631)) (lf 12396644407632502259728) (lf 3416479) (lf 1080959576402952238)) (node (node (lf 90673421238059478307651620) (lf 1153022670414479392) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 17047478478) (lf 3195205) (lf 1015892)))) (node (node (node (node (lf 1138823) (lf 16643981408) (lf 1138823) (lf 1138823)) (node (lf 11879702671) (lf 1153049058693939232) (lf 11879702671) (lf 11879702671)) (lf 127558718357668) (lf 3490135)) (node (node (lf 1206988890464952324) (lf 999887087601975308) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 136351858360472) (lf 140752388079678) (lf 136351858360472) (lf 136351858360472)) (lf 17248952529) (lf 11543085061)) (node (node (lf 3825475609) (lf 1153040261392826382) (lf 3825475609) (lf 3825475609)) (lf 5973286983) (lf 141303956283609) (lf 1080989263955099748)) (node (node (lf 125905692598437) (lf 1153035863883120662) (lf 125905692598437) (lf 125905692598437)) (lf 48934106488855) (lf 3326229) (lf 688182))) (node (node (node (lf 1220741) (lf 17046683772) (lf 1220741) (lf 1220741)) (node (lf 3691421747) (lf 8560136018197622521894) (lf 3691421747) (lf 3691421747)) (lf 66527500754985) (lf 3490145)) (node (node (lf 5435957261) (lf 1153002877996924942) (lf 5435957261) (lf 5435957261)) (node (lf 68723570860077) (lf 1153049062452035672) (lf 68723570860077) (lf 68723570860077)) (lf 111830139851395718072385586) (lf 113258757996598)) (node (node (lf 12550627475) (lf 1153024868632461332) (lf 12550627475) (lf 12550627475)) (lf 15638077641) (lf 1040507) (lf 125355869110316)) (node (node (lf 2751782949) (lf 1153018271965249562) (lf 2751782949) (lf 2751782949)) (lf 9076798002144061571222) (lf 3309863) (lf 125356808634426))) (node (node (node (lf 335897) (lf 846764697520144416) (lf 335897) (lf 335897)) (node (lf 93091568025198314593337364) (lf 1153029268558086192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9150666052579047833768) (lf 3359083)) (node (node (lf 1812111379) (lf 7305604285601620901902) (lf 1812111379) (lf 1812111379)) (lf 69823216672815) (lf 7852564565) (lf 15301910628)) (node (node (lf 1220749) (lf 6789122477532624715798) (lf 1220749) (lf 1220749)) (lf 14027448519) (lf 17249067231) (lf 11677728814)) (node (node (lf 15637749925) (lf 999889287967440928) (lf 15637749925) (lf 15637749925)) (lf 136354006220952) (lf 3277113) (lf 125358150811726))) (node (node (node (lf 1384601) (lf 140750105829436) (lf 1384601) (lf 1384601)) (node (lf 31339772698647) (lf 999903583497863228) (lf 31339772698647) (lf 31339772698647)) (lf 1974479) (lf 3449251)) (node (node (lf 810731505810817156) (lf 999895883829346318) (lf 810731505810817156) (lf 810731505810817156)) (lf 11953868501719538221060) (lf 7986667575) (lf 126452897726548)) (node (node (lf 1318945) (lf 7010591492808599076886) (lf 1318945) (lf 1318945)) (lf 1080978823360086160) (lf 3178761) (lf 113261777895476)) (node (node (lf 103365905588364) (lf 999903581618815008) (lf 103365905588364) (lf 103365905588364)) (lf 193520556769360) (lf 3342661) (lf 125358687682646)))) (node (node (node (node (lf 1204363) (lf 131956697071716) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 999895885305741348) (lf 1450033) (lf 1450033)) (lf 13208400238713586335782) (lf 3277145)) (node (node (lf 783705509597364358) (lf 999895883695128588) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 94905178124558541550665770) (lf 999913479773749318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132506789224625) (lf 11678031918)) (node (node (lf 10805780631) (lf 5903633724897170210836) (lf 10805780631) (lf 10805780631)) (lf 7047028805) (lf 136905641107641) (lf 131950456045680)) (node (node (lf 8412526037914533249156) (lf 140752387751958) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 122610110882003) (lf 3408159) (lf 15301640246))) (node (node (node (lf 188423) (lf 117654187360342) (lf 188423) (lf 188423)) (node (lf 12550840499) (lf 999903582021468198) (lf 12550840499) (lf 12550840499)) (lf 108807456308923179341512744) (lf 3457381)) (node (node (lf 9731956877) (lf 6493929531958414721038) (lf 9731956877) (lf 9731956877)) (lf 12685107381) (lf 2023635) (lf 126452897726518)) (node (node (lf 10805797005) (lf 999917874464882708) (lf 10805797005) (lf 10805797005)) (lf 1712325) (lf 14020088513050675347516) (lf 11543740460)) (node (node (lf 3288670245) (lf 999903581216161818) (lf 3288670245) (lf 3288670245)) (lf 1777753) (lf 3457327) (lf 139650460008506))) (node (node (node (lf 1106053) (lf 140749300326448) (lf 1106053) (lf 1106053)) (node (lf 101716973625493) (lf 140752387964976) (lf 101716973625493) (lf 101716973625493)) (lf 892971) (lf 3408241)) (node (node (lf 14161191059) (lf 6789122473134578204686) (lf 14161191059) (lf 14161191059)) (lf 12819316910) (lf 16712114357) (lf 16107233392)) (node (node (lf 2214813719) (lf 999887088273063958) (lf 2214813719) (lf 2214813719)) (lf 14027448463) (lf 17114587327) (lf 11677958190)) (node (node (lf 3154485291) (lf 7305658338692754096160) (lf 3154485291) (lf 3154485291)) (lf 1558312547387064394) (lf 3440955) (lf 13825441870))) (node (node (node (lf 1138699) (lf 7674485122781442850828) (lf 1138699) (lf 1138699)) (node (lf 93696104730988573316399126) (lf 1153035866433257532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1892527) (lf 3391869)) (node (node (lf 963853893275631750) (lf 1153022669206519822) (lf 963853893275631750) (lf 963853893275631750)) (lf 15369576645) (lf 17114783975) (lf 139647037456468)) (node (node (lf 10805772432) (lf 999902481436082198) (lf 10805772432) (lf 10805772432)) (lf 6107619411) (lf 3293449) (lf 12080382004)) (node (node (lf 34637904994343) (lf 1153029267484344352) (lf 34637904994343) (lf 34637904994343)) (lf 843875) (lf 3342663) (lf 14362312790))))) (node (node (node (node (node (lf 548871) (lf 16107044954) (lf 548871) (lf 548871)) (node (lf 11142112670088899641358) (lf 7969930276531855818784) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 107598678076773038304280644) (lf 3244369)) (node (node (lf 1812062219) (lf 7231790286609372577804) (lf 1812062219) (lf 1812062219)) (node (lf 11511308765289750265880) (lf 1153029269497610302) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 62129722695761) (lf 3539325)) (node (node (lf 1677910037) (lf 1153025967741452302) (lf 1677910037) (lf 1677910037)) (lf 98531217821735768159698950) (lf 13872496543863466164312) (lf 1144031962157006934)) (node (node (lf 1351717) (lf 1153025968278323222) (lf 1351717) (lf 1351717)) (lf 48933972369429) (lf 3260685) (lf 8855364995867386429492))) (node (node (node (lf 1597603) (lf 15436054630) (lf 1597603) (lf 1597603)) (node (lf 132503030833321) (lf 999895885439959078) (lf 132503030833321) (lf 132503030833321)) (lf 15503777959) (lf 3440987)) (node (node (lf 1187857) (lf 999903580276637708) (lf 1187857) (lf 1187857)) (node (lf 855787295844221082) (lf 140752388145222) (lf 855787295844221082) (lf 855787295844221082)) (lf 958515) (lf 12080021509)) (node (node (lf 14563877013) (lf 1153009475469443092) (lf 14563877013) (lf 14563877013)) (lf 14027399367) (lf 9445854497302812360920) (lf 11543167020)) (node (node (lf 88859811120682653817520134) (lf 7674566195271317061658) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 119311441649815) (lf 3195173) (lf 17046683702))) (node (node (node (lf 1368199) (lf 1035953266943115364) (lf 1368199) (lf 1368199)) (node (lf 1482805) (lf 1153040263003439142) (lf 1482805) (lf 1482805)) (lf 136905372803301) (lf 3506535)) (node (node (lf 11879456909) (lf 7674521152677973508110) (lf 11879456909) (lf 11879456909)) (lf 34638576148527) (lf 8389599349) (lf 13825531982)) (node (node (lf 1269901) (lf 7231817313704694988822) (lf 1269901) (lf 1269901)) (lf 1695823) (lf 210015244730486) (lf 8855247898978539700270)) (node (node (lf 7046897705) (lf 999913476820959258) (lf 7046897705) (lf 7046897705)) (lf 103971162662587912732344344) (lf 3260721) (lf 8855464078357723643962))) (node (node (node (lf 1187973) (lf 882808887701962812) (lf 1187973) (lf 1187973)) (node (lf 9002857885867424759956) (lf 999907981276004408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7584194661) (lf 3391859)) (node (node (lf 14161240211) (lf 8560009904213916385294) (lf 14161240211) (lf 14161240211)) (lf 139650796044462) (lf 8121147479) (lf 17046741118)) (node (node (lf 4228128783) (lf 7305658333195195957270) (lf 4228128783) (lf 4228128783)) (lf 1712209) (lf 17249009904) (lf 95665833902126)) (node (node (lf 26941055082509) (lf 1153018272367902752) (lf 26941055082509) (lf 26941055082509)) (lf 139652943757518) (lf 3350935) (lf 15435874388)))) (node (node (node (node (lf 548883) (lf 15301640288) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 1153040262600785952) (lf 11879702695) (lf 11879702695)) (lf 128108474179749) (lf 3408215)) (node (node (lf 9887652990688889487364) (lf 1153003977374351372) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 136351858458792) (lf 999917877283455038) (lf 136351858458792) (lf 136351858458792)) (lf 1657386792527724592) (lf 3441023)) (node (node (lf 2214797333) (lf 999913476015652878) (lf 2214797333) (lf 2214797333)) (lf 1646665) (lf 141303956299993) (lf 139647037456474)) (node (node (lf 99517413499043) (lf 999907978994302998) (lf 99517413499043) (lf 99517413499043)) (lf 12544308436063486623764) (lf 3227925) (lf 9372026952319524274228))) (node (node (node (lf 303109) (lf 139654083887216) (lf 303109) (lf 303109)) (node (lf 1080961229026328720) (lf 7674674288259443916838) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 66527500755045) (lf 3318163)) (node (node (lf 5435957263) (lf 1153040261258608652) (lf 5435957263) (lf 5435957263)) (node (lf 1548349) (lf 140752388227152) (lf 1548349) (lf 1548349)) (lf 811091) (lf 1026919680013271092)) (node (node (lf 1269787) (lf 7010510426915794632724) (lf 1269787) (lf 1269787)) (lf 14564270277) (lf 9445854497302006923448) (lf 117659287601196)) (node (node (lf 1035923583082487942) (lf 1153012774407028762) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 135804653068439) (lf 3162407) (lf 12482936890))) (node (node (node (lf 204805) (lf 846758100450377748) (lf 204805) (lf 204805)) (node (lf 31339638464533) (lf 1153024870511509552) (lf 31339638464533) (lf 31339638464533)) (lf 136905372803241) (lf 3260777)) (node (node (lf 7674638256168252850316) (lf 6493947546356924235790) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 69823216705583) (lf 8389566565) (lf 1089626)) (node (node (lf 12684894349) (lf 1153006177068728342) (lf 12684894349) (lf 12684894349)) (lf 1504246261309030414) (lf 1720444884832141374) (lf 11677630510)) (node (node (lf 15637749927) (lf 1044957169676255258) (lf 15637749927) (lf 15637749927)) (lf 136903762043033) (lf 3473719) (lf 117661569302606))) (node (node (node (lf 1253521) (lf 122058407960636) (lf 1253521) (lf 1253521)) (node (lf 31339772796967) (lf 1153040264211398712) (lf 31339772796967) (lf 31339772796967)) (lf 8389500973) (lf 3375481)) (node (node (lf 83418980840614172431630340) (lf 999890386271125518) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 14161600707) (lf 8523800631) (lf 117656804573268)) (node (node (lf 4228046863) (lf 7010555464011580047382) (lf 4228046863) (lf 4228046863)) (lf 12396716465226540187664) (lf 3514795) (lf 12080037940)) (node (node (lf 97318390243469) (lf 999902482107170848) (lf 97318390243469) (lf 97318390243469)) (lf 139652943757518) (lf 3227973) (lf 17046683732)))) (node (node (node (node (lf 1204359) (lf 1015904) (lf 1204359) (lf 1204359)) (node (lf 105015105872015) (lf 6789149506826970382372) (lf 105015105872015) (lf 105015105872015)) (lf 134155788124324) (lf 3178841)) (node (node (lf 1417357) (lf 1153009474932572172) (lf 1417357) (lf 1417357)) (node (lf 1116994424494424216) (lf 8560181070686570725444) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 17248952497) (lf 11543814188)) (node (node (lf 5972959257) (lf 1044957168870948878) (lf 5972959257) (lf 5972959257)) (lf 7047028807) (lf 141303956283577) (lf 1144039658738401380)) (node (node (lf 125906229502117) (lf 999917874599100438) (lf 125906229502117) (lf 125906229502117)) (lf 12618104419557713788998) (lf 3162391) (lf 14362001462))) (node (node (node (lf 1351813) (lf 1080977167783559246) (lf 1351813) (lf 1351813)) (node (lf 3959857203) (lf 1153024869840420902) (lf 3959857203) (lf 3959857203)) (lf 66528037642341) (lf 3514795)) (node (node (lf 3288604689) (lf 5682272792713718054926) (lf 3288604689) (lf 3288604689)) (node (lf 68723570810925) (lf 140753059430504) (lf 68723570810925) (lf 68723570810925)) (lf 2023669) (lf 8926216246)) (node (node (lf 12550627467) (lf 1153025968144105492) (lf 12550627467) (lf 12550627467)) (lf 15638143177) (lf 1007707) (lf 126455380754476)) (node (node (lf 3288670247) (lf 1153022670011826202) (lf 3288670247) (lf 3288670247)) (lf 9076770979996205891734) (lf 3522861) (lf 126456320278586))) (node (node (node (lf 598041) (lf 846766896543399972) (lf 598041) (lf 598041)) (node (lf 93091568025196665124454420) (lf 1153030368069730352) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 9150666052578913616040) (lf 3457387)) (node (node (lf 1812127763) (lf 999883789201260558) (lf 1812127763) (lf 1812127763)) (lf 8523341879) (lf 7852564533) (lf 15436128358)) (node (node (lf 1548437) (lf 7010483406417541988374) (lf 1548437) (lf 1548437)) (lf 114912858267791) (lf 17249067199) (lf 126455514972206)) (node (node (lf 12416589993) (lf 1153011675298037792) (lf 12416589993) (lf 12416589993)) (lf 1117012018962432152) (lf 3309881) (lf 126457662455886))) (node (node (node (lf 1646745) (lf 5682236762817187397644) (lf 1646745) (lf 1646745)) (node (lf 34638307581975) (lf 1153025970828460092) (lf 34638307581975) (lf 34638307581975)) (lf 1974447) (lf 3187075)) (node (node (lf 5838921751) (lf 1153018271159943182) (lf 5838921751) (lf 5838921751)) (lf 11953940559313576148996) (lf 17114800375) (lf 131950455947348)) (node (node (lf 6509830169) (lf 7674674279463350894614) (lf 6509830169) (lf 6509830169)) (lf 1728595) (lf 3211529) (lf 12080283700)) (node (node (lf 103365704188044) (lf 8560145022098342395936) (lf 103365704188044) (lf 103365704188044)) (lf 193520556769312) (lf 3162439) (lf 126458199326806)))) (node (node (node (node (lf 1335435) (lf 136354743648356) (lf 1335435) (lf 1335435)) (node (lf 62125695688749) (lf 1153018272636338212) (lf 62125695688749) (lf 62125695688749)) (lf 13208400238163494748198) (lf 3293529)) (node (node (lf 927820697673220230) (lf 1153018271025725452) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 94905178115550791936065562) (lf 1153035867104346182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1153054011328954544) (lf 11678048302)) (node (node (lf 12416393367) (lf 6789077440436839301140) (lf 12416393367) (lf 12416393367)) (lf 5973352521) (lf 141303956185305) (lf 1144046255808168048)) (node (node (lf 8412526040113757855876) (lf 1153049058022850582) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 119311441748119) (lf 3490079) (lf 15435874358))) (node (node (node (lf 319495) (lf 131948912312410) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 1153025969352065062) (lf 12148170915) (lf 12148170915)) (lf 108807751456828358694338600) (lf 3359079)) (node (node (lf 10805715087) (lf 6789077437138304417806) (lf 10805715087) (lf 10805715087)) (lf 12685107373) (lf 2023603) (lf 9060712502)) (node (node (lf 12684894363) (lf 140752387735572) (lf 12684894363) (lf 12684894363)) (lf 14027366541) (lf 1711436586065756220) (lf 139649520484396)) (node (node (lf 3825541157) (lf 8560145018799807512602) (lf 3825541157) (lf 3825541157)) (lf 53332287348821) (lf 3506479) (lf 8855364999165921312826))) (node (node (node (lf 1187975) (lf 140749300523056) (lf 1187975) (lf 1187975)) (node (lf 134702591025317) (lf 1153049059767681072) (lf 134702591025317) (lf 134702591025317)) (lf 811083) (lf 3457393)) (node (node (lf 10403111059) (lf 7010483402019495477262) (lf 10403111059) (lf 10403111059)) (lf 139650796044462) (lf 16443547829) (lf 16644087928)) (node (node (lf 2214813711) (lf 8560009908611962896406) (lf 2214813711) (lf 2214813711)) (lf 122609439662223) (lf 1153061708849987774) (lf 139649654702126)) (node (node (lf 3959791659) (lf 1153012774809681952) (lf 3959791659) (lf 3959791659)) (lf 1558312547387064346) (lf 3473723) (lf 139651802185806))) (node (node (node (lf 1006739467) (lf 999877191997177868) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 999917877149237308) (lf 1515577) (lf 1515577)) (lf 2089167) (lf 3416479)) (node (node (lf 963853893275631750) (lf 999902480899211278) (lf 963853893275631750) (lf 963853893275631750)) (lf 1026930679425286276) (lf 17114783959) (lf 117656804606038)) (node (node (lf 2617548835) (lf 1153024868766679062) (lf 2617548835) (lf 2617548835)) (lf 14430134467) (lf 3326217) (lf 126455917625396)) (node (node (lf 26941189316623) (lf 7674737335355692335136) (lf 26941189316623) (lf 26941189316623)) (lf 811075) (lf 3408207) (lf 139652339056726))))))
set_option maxRecDepth 524288 in
private def p17782 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8629c82a0853f14e414f453b8a6614ea2a0c5330a810f8629b83e087bb14dc1ee43df8a6e0f7a1f1c53707c510261fd84088ba701142e9420f8396083a55ec04715d509b6024826c877301141dc41a9808e06a20d5c047035506b602381ac8363011c0d8430d80920c32185c04906150c260248308835f011c0d7419b806e066a050c0430141029602180a481ff011407f4103808a040a080c0450201028e02180a2813b010c04e409f8086027a07ac03501e903ee02280fa833300dc0cc419f806e067a0cec03703390bfe01c82fe947314cc5644689806e1a2250dc039157915a62b48010935f26bc4ef815f11e1286648d815f13a52696416875d043e1cf24acc37f070200a249cc9f114fa0fcc54048e189b6104c29481d311c124be04c854f15da08220f6c46d031207b2177c2ef108f01241d9453187f60ff442342ef89f60ecc1da82ef061514be29784b70a6123862938529025a0a32344c0630032067233ec93b11660d2449c45d991c225640b489a4883b0ff4279841c8a932c4433e441d83421072256c5330959150e267846b0a7b14cc29e405d8dc214cc01c8b3900ba2ccc2a186d50d521a5c23584cf0d622cdc36081df056a11cc37385d90a91150e02e85430c8b1204373454380ba1b8401c8b390daa2ccc34b86b1056e11ac26985330a9e150c34445db944a24d41278a6085bf0ce455f405d80722ce401a805d002600dc035892f15de151450d86d50d3a1b0435483fb03c20b3c0d486b105be11c427782390dae068451c8a19080a107432086450cfe19842ed85cf0a9209e4157827f01b92cde15e8a2b806a00dc26e8ad0943700d401b86a909ba2cea497c039167211c45778a1b0a8a01a4123806b051a017400981a9006a00dc16f869d0d821ac436b82cf034224ba50dca1b0da924be515892f049e286250dc6b10d3a1b5c0d0805d00d6004c0d48037166e1a5c0c48a1a8a7f14cc29f4ac383c22b0a577c4730dcd12b629e8aef0959180633086008bb3150c2ec4b3f8a720784163829c966f00cc01b8b36967b00d401b8b3b847a0af41354b33806600dc11281f28bbb177425a45bb89e606842dd820694632ccc02d4a1780b62ccc04a4631806e00e450b8a31080a28b2311c6230d1618c41fa4b3989b6111c2084b37857e07da31ec6610c792cd616b87908af319b42bc805a965b2cb402d45978cee165a333c67f0cce12d2394cb350e520acc3924b35856a0adc3b9457b8af6016a2e1c6190b1b19e42c645838b06170c1114b33966215da30dc61b0cda16962d2817a8ba7048407d45c58ba61712334c6750cd212d2302c605166319e42c14b2f8256032403d457b8af603b432c8590965b15e433686068b5319b42d44b2b818601ea594c12d00f52c9e55f84d108b614ea592c0cb02fa01dc1ba4b23857e0aa22f1c5e30bd218b22a5c5390596152a56acad50c4509f627a827c964303240be46118cea1842301c6370c052c7e2f485e2963b173c57bc6610c89152629c82cb15ed12b634485d90a6a1524256829c963718cc1fb4b1995ae19ea58bc37d07b92c5629c813107c12c4e03c8232962319fc3194b0f89d6151a13ec0f704f9166e33b859a9403280402d45d38cda174a586c469091d175e31785d68caf0df41cc44658cae11922b9c0f7133915b62b6867c8adf14dc1e885730add2c0615f8a07812e07d22b9c6230a8e15cc250867b0a7518d634586228adf14dc58083de8a9713bc2a543d18a661a2434685730ada19ec31283d0897b15bc31a43d580b6281c14443d187c20f7c22d84a50a750ee606f8102845f0f4403b83d4845b08bc038822c87670ee425e83b2961714d427782d50a912c2629a84eb0a91107e1fe841e8cab15cc32a84648c5715bc3154b078a6a2c1429d8acd8cf615cc311868915992c1619c8535094212942a38ad307b92c0e33f862495a72b4c31246438c861a3a580c4ab0a8d2bfe1b48a8c95fb19f433f865c95f714d42a445c195de1a222b8c5710b8116ee20e85bb0c8719d43214af9812e07da57bc239053907ee22e8463091e07ec1a64af586d20824231834c95e7078411c82a08a8f14d42a34af18c462bbe345867a8b7b19842de4aed8b7a198434840fd814a028c00e806f01f92bae0d4847d03592ba6143805b140f1754500c6590af509b6175830a841f011c211820f0355098e01b81c90302067206ec263097609b206dc0dd01b6130a1d1c23d05490e761ce83a3098527fe4ff8a010626281a4ffc315063e27fa573c035024a01ea0f8c1cb039207c2572c2dd09020b822e1c6790b852b8e024832b00f52b8650a84891415169e33c85a695bb072456e4adf825205f256ec047030206b2000c00d0006000402d83030aea17de33b85f68a8715cc33d854295b714cc2ec85e10ae615bc33d862b07be0f84252845b0a8505c6166809902e1153e29a84ef05ae153a2eec6690cea177256cc06f07a52b5e34585d895ab1a2c3184ad38ada1a32205c3fb09ae11b42054ad1847a09aa567c3bf07e92b3629a83390a8e12ac1ee4acb82620a82564c4d308de0adc29e454d8a6a1532563c68d158b19fc2ed4ac3846e0a72205c18908152b0629a86250ada1a342a34291826207841ef84b305410a3e1488075051d2afe29b837b07b92af6175832509b60bfa55dc68b0d112ae603780750465) (ReplayFast.packedGroup 6 0x1042338c4c90ce1228e4518a2303ce293261ec0c7019a0d1261dc0bf16ad30e61be83e2986f0f1458d4c3589da0df45b64c3396ce151a618c37d185d29be1408a6e985f14ec5788ac28c47188c5614ad595aa2bb2616c53b16a6141a27ac23509ea15f2575c369067211a429d86830cf61a143008635097a0d3457583e09857047c08046378c6e19ea614c4ed0a8d16962bc85a4984f10dc2834c258b9618ec3348255070e142a0cfc1d5033d308e5618c218c561a142a04671886e101a31cc6390ce1307e0958c1d819605f2079c24101e6099a60dc4d3056614f260cc4d10a75305e2e9851181c2038c28c85110985062e127818a982b038c07084c29827008c5b940ef8716034c077400f801e0bda608c2430555303e0758593850a175c2c94c0d86220ba40768bfb05e9302e01580b50ad53026058802b007a034c2bd4c0780b20154028861b078d301626f841698070e2c17482f49803010401e898e97ff0fcc5594ab58bce162233ac67515692ee603a8bb897fb03b45fdc5e70b292fe62448ab697ef01e4038837497eb10b417b4bf3819a0dd45f8c07904612d5608d8b5497df06fc017803d021628025f6c3a107a512d657b84b497d7103c17f40e581ca130a5f4c0d301d92f9e0e481a897cb03ac004808e97c70e4c1e94be18a4a0a4a5efc0d501d92f761a983ad06112f6e2c680ec97b316b42c94bd784ea05fc0d34bd5966202425e9c089017a027a5e8cafb158f2b1c14e4bcf83a20672394c0c915bd0ac639487830e7a0ac43dd466f8afa19ba5e6c02d006200bc4944bcb824a09aa220c5770bda11025e4c11f05292f1e044809c8ce70c943394bc582fe062a0f7c1ef03352f0e2778b96978311bc2a04bbf823a04025dec0bf0145237e0b488de8a8b15144034bbb8b0e16425dcc06f04612ede500861d07912ed606f80fe84f708d413d4bb383ba08125d8c2bf054915164168545105e1fa45b58baf89de1e825d5c62b0d262eaa5d6c18909ae10225d5c2d10a992ea616c854c974f0acc32c460f89a214fa2a2c5450f7204c43078ba707bd183e3d085450f720b2411c862d0c562c7c342865f08ba20b429d84d10fd115162a2860f10592e9e1bd87e8974b0b340f0865e8b930b340f0862d163e197a111c173041202e418981b7044604242e44ba382620a7a5d0c46f0e712e7e1bd83de973b065c135460f8c1e20ba5cdc2bd047a0aaa5ccc2bd07452e3615e8b8c97030744118465786720d42307c7a117021fa432b8b270c1d2e065cc83e50fb212043ac80990fd20b7c31485bd1702068423c88249703082410381dd17012e6616984810eb1195e40987e90cae1fe25c0cb810e712e5e29d85c115f52e5622f83dc97270ab40a482a4972313dc2af4b8f88de14ea58ec1970825190e321841c84f32c7413c4b8d847a0a9a5c5c2c904722e2609882a108c62c525c3c4d30a7d081604c8204970b040c1dc80e1054d2e0e2be867a970308745804a3f834228fa32bc0f709ea0efc32b4b7f867202641a64b7d824204025bdc1cd035d2de625d82a48b8b17141114b77847a099a5bac2bf05552dce08e80fa96e308f42614b2d965a0dba5b7c46b099e14ea5b6cac107ba116c29d85c10a8d2dae593868d0a8d2da631583de96cf170429e4b6585d60c221ccc15d07312d8e0ae8986940b282c502834911d12d860e781a896bf2c0c1ee4b5d85ea179c02d4b5b8c6e19ba17ec2fd08212d66333868c96af022c04e4b5581b203ea5a9c56d0ce12d4606f8b4f823e03ea5a6c1db08a12d2e264842f0a112c6e5938b1a9693131c1e28b270ce2142a5a3c1d7051917262e48576968b022c0524b438aee17241104b4195e214f259dc46f0a792c9e581856d0cc92c5e07c85970ad51a2e27d8075079e14bc345852a9623022c04f4af395e214ea577c0c301452bb61e283f495d7057c1fc43d987420f62565c8e902ca232a564c1d1033d2b0e19c83dc95470e343068626948f037c07d4a1789960f14283492f8aee1724111468b89b6114233fc1e1054119e606080a28cef07742324675948e106c551467385d60c32336c62b07b90f061e085068cd700ac50b4291859a0a42332c533164d1986169892e8b770ff42dd465f8a722b2a32cc5391585194e29b8b168c9f047c14640fd808a03f231fc2c715e5101e1fd840681d700b4075418d805e06320c5c02f03150bde01882f685eb00c417a42f980620be2049c02b0125023e015808e812300ac04840958056025207cc03d01f103be01680ee834b00fc0d241a7807e069a0d1c03f034503c601680f081db00b4076430580820c12181c04106050c1e02083068c7319fc31c457d8d1615f231bc68b0c7d17c632c85f08b6719642d945ab8cb216aa2c3c6590b0d182632c864e8b8f19642e345ef8cb218222f4c66d0bdd163e336858e8b6f17a42db45a18bd2168230ac6370c29167e31b859e88cb198423246518cc2197a31dc6750ce5172e33a85ca8c1b19d430645f58cea18ea2f3c5e70be918be2f386528c43179c310460b8bce182a2fec5e70bf917b631786508b9318bc2e445b58c5e16d22d6c62f0b59004633c80108b5f19e42f645698cee15a22bfc6770b5d12d633584b48afb199425a405b8afe016a2bbc57d00b515d62bb805a8ad715d402d40118ad60042312c67f0c4a0f8a14ec5390539)) (q (ReplayFast.packedGroup 6 0x2bea68bc78305821cf2688c4e9098e20f611c82cb107912d61fe84b508392ece10f8bb298a72f443cd46578132195a13dc28104f52f465e88819102e132c4008d110a7611a462988129a2319ec31a82df1a21314e5e8847310312f4668b8816907b2f44279445986f61162309c0171079177611c85370bb9116668d8459172d0e162348533099614ec30986830d0218f431d8384970711a429d483d80c203d2309c3fb17062dba1bcc37b06f220f220fc41f0c250a8662982a0870b132c21b83849a2b206416b879a8bbb04c468a83e308c6117c2ee865e9a3714cc3338d198d1a2bea68bc4e916d6200268ac2c9047204c42304d1389c6151a334c5370a8e1a3c334868c9a2311fc3e943c189960de41e04d0f86721192686c55f1a1711fc1f44d09885e2eb2579c46f15e5196615986589a0f2bc45cf4d0595ae2e8a106c1cb04192e9e1668ba69a072a04542850514c12eae2af84730acd2e560988bab07bd19a63348b03172933262b6853e95a72b4c561465999921962680ca8114f20e2c49a4cff828e0d1267ec32f07b50dfe1da83b306fe0c2a5f8c07317e133ee612868099f32bcc16f4cf78bc62e7a67ac23d057a139a679c225140d2b561b48ad505bd19be095817c88af325419b845689cf0b6c15243c189ce19bc1e04cf188ee0b92511c4db144519c625d84bf0a590e1628383850ce1181603c81aa86db18141b64cef81aa03aa303c6070bd20bda1e0c4cb09ce0f0222bc07508ad061611f818488c314e4313862d0cd22c7c23082a0984b132c6124ced804a04e25cec4df173933ae0a181f692fb25f40b188fe999727ac665897899d30aec1d14ce7865e0bfa672c42b030e104a671c12701e933861bd83e299bf174c1dd4cdd8042027a614c53706f6199a134c29504d1288e20b8a230331107e57b841e96bf30a41be8b5f0d19336e2de85ce99b32d14155440988d6133c2044bcb979609920c2c18f0309335e11e8b74979f30445ba819a96cf10bc20e45b783ee2f3c0fa41ed856e077410f8a3903da16dc34344f396ce2bea13cc4f3034209e466a4ba798362c645d34cd5885a10725edc28109d214225e1c4691785096e0898bda824b049412d4c0f8222303a148c5390521334e1608cc698970c546254c0982123022345c0770d1533060868cc098eb044463a4cd1815e31e262fc1b518bd0836060820c999f043c0764c03862a300a077c10d01dd062e0df818a969713945a54cc38242330a229c1d508a533361ad8aee833b07540ce435586560d525f0c1db17c1324e0e78c92978b06d45e2467188ce19c25eec32717b907be0e881ee8c7f14e431f4cbf817a32fa622c03b18892d961928b6484db0c941364ccb82c623ea659c2411965170e08985c299932c7c343853e8893112417e4cc7832e2be25e8c45d17a1331604c82d915f61a442de86010412118c1a84b2983ae2ca2625c10d05d20e5417c8c4b0791330e1d480fe88a70cc42294cc1872a035c07c4cbf81122f4c241809c885314042144cbd807a04342bc422b80f201cc1158477046532ee26d8412956b01640288095156a0bda65cc0c306b62c420cec40f033932de08c8578800f00c42f48579000e0bd265ac0c116ad10865988ca686ab10841aa830a996708fc0144be783022f9a658ca1b05d6130c1218028995f0da404c89109557244c555834915412fa60838be8995b0eb407f4cab940218741e540e79662321a072c0e701c9329e03f8ca6995301d4038817c994f02a4048435780620c645004309864e0d5c1844ca586be2f4a651c5fd00b5328606f815a9937030c64d4c9f8a2a143c60a4c89810232225f6c32902562fb264ec585012128c604080b51462322264dc357013d326609583da992f140c1474c95866e0f6a63bc12b18ed2f6e1e48bdb0c31114e207845298870fcc621817a97c304b45f04c93884a06b2648c33105fd323e0968525066e0f5a646c5f7060a0e4c0804c8b865e0f4a644c0b50121321e0408090990b076c03d4c838256320605f817c95c707545714c7f83b60a5a12fc25f04b2130a5f2cb3117c90c36037807307b5098627d84f90619096e07a825b04c2130a63ec10f17bd30fe1d28bb497d70cc45f541c9839230fa2bdc02d0af531ee0168113063e15ea63cc07f011d2ed60908bb498ef00cc062807a98eb035412780ea881b01d403b842508a9098e20682628baf04841d280fe850b15dc2eb828498e701cc03882ff004e06722e1c0ed0b860f1a638c0df0ba531be1af830895b301cc56c4c6d836a05fc0c64c6b86be2c42634c32506be2d92633c523045d083610681ab003e0282632c03106362802407c80f085a2042311c37b0c452cd659a87bd05921e9a59ac2d11669318e05a809498c3093408880ea98bf09445e24c5d817a2f1a62dc037006607da62cc0b10102023a62bc12707b52f2e1478bcb0529315662a857497cb16345f24c558b1a03c2497c0b7125d314e23183e298a30d6c5e94c4f86fa0f7a626c335093a31260668374963b137c58e4c45807a232c020890d188a3122625c5f10c39312601f88f1189601dc03c80ff004631240d64c4b820601044868025061a3126020890d007e109c4784c47982a03ea622c3ad1231310e2d1858d01d5310660a81028237036408d80fe987f06040cc4a4d84860a92511c41703aa) (ReplayFast.packedGroup 6 0xe722efcaaf154e0d2448c45dd943228522cfc03715c516760228049077514e636486cb00f5137613a81a6899709f466d8208895b18d42578ac289572d5c15444a182be2412150c37d0542346221cc63d1759101e2568407094e2b1a203cafb094212b21c6c4690a790a0e4bf8163120109a6240822c801f00140358037006a01a41344005800a1374007843918a60e34203828308f22012002c00f09ba10e46298005071b1e9400784dd08720e3462984ab09d210bc2658b6689570a0c23c882683e307c40d7438f91fa25ec0b189ec871b0e341c784aa800b207c33d86350d02091c26280048957003c21c84dd18a6207c33d86350d02091c26284ab000b0b7c00244ab887213743cc83850f610e3e1418cf5001e10e426e8c53103e1a0412384c50ea610cc002438d8eba0a0c21c84dd19ea1eec1c287a485e714e42554005878a0dec306838d05e60e3c5b78c37164e19ec08786330c6a2bb45cf80b901aa03ac2c885ef06de10dc00244398fda003c3f08b6f0cf618d421c82830f5e2c5419c847f0f9914360988ba309660f7a264cb190a8512ae09883391766177c3148ba509660f8a0b8c131067205c42ce8b03158a0f8c259867e88731f843f6828319ea1374007874f16de19ec31a84390f9a11ec3ca85dd0fcd10e619c8af707c1102615a873e880f139431b433b82b20d12141c4dd05060a1641487a6800b0f1440f86810c1a0cec34284bd0c761a0c31e846b142e101c204850d095613a417981bf071e0a140028c0e87ef2b0416f428389ba0a0c62983f685070a0c1fbc7ed09ba138c00784c508d62e5c16b879485071b8c41e84dd098a138c1e2854f0d1e18ec2858283001e285c21d842f08721a342b6881f09921a4c25e8b030c1a0fd41fb833b0172167c38d805b0c160dbc16f88408b3f137426283c509c6003c2a7868f0c761324346856d103e285c2178693097a0fd41fb8acf0172183419d850b050610ec21c859f16061a442de86ed05be1d8c16b80990cc209d457b81728cc3026416b8cc50cc2081c02081dd125d1bb619d8b2d08f61bb2567c1f9159d20f626e800f0dc6153c5c5868d0ada20f440f87ba907b13743718b8b0f5d1b8e007883d0d1a15b45b787ed107a1a4c25e868d0ada1a3c007881f0dc52b3e567876b08ee2092567c47108fa1db2371c4dd001e18ec2718a17087610e426283c50a161834123833b0dc60a1241ecd1309b9207e2358c188bcb0ad441e44dd959e179426e881f001e11ac2628cf90fd52ece0f08d0e8bcb179426e84750fb52b5e5a082de88c311841f1441f80ee05f21d8c4b9096e337c1d8439b883e0e6a567c4dd101119a62778668957f13b45b545e589ba1e8c2f282d70bca207c26284dd178620aa303c4ef15a5179630384dd0fb611fc2f24607801e207c23584dd098a181c67c88088a930da460c8549159d207e26e88308ccb2ee4590460789ba1faa2f2c4dd1065137e29983fb1a1e1a0c5b7443386f611ac617400f89ba137c007881e869f13bc41e429181322ecc1b4834e82ef18d456b8290801f003c26f87e4801f003c2718d4116d605da1c8c4691831003e00784791a850cee016803107210ae66838c18801f314c26f8c2d001d0a161fb83f5022a02e4142400f801e0f146a084df1636200a007c00f02ef137c401400f878a350426f8247098a2c9c3198aed017205dc007833b0866206a007c37b0c1e2e3c33282b90c4e1794306858f0bd20e3c1c680eb0632003a19dc37b0d0219ec3068635071a2b0c55f831906de0cec3034d4389be208a616c3850f3910ce2728469086630b25afc33916bd350626f88209a7f111c24f4d3d89f614b269dc4d315d534e606482329a6f0f442a64d35803a03fa699c0df1a63022c09c4c85866a3212697c91902c62672696c36908d20fd42a4853a8ccf08d426c86669a572c9c3464d23894a14ea1a8c60106a1331e08080fb09f630525a5ca5b12620e2c52a4b49848a0ab2414c835101a2d2439f84c7171e19ec31a882905be1fba5a4c829068e2d2c3de84e9057e203440c87ef1692348c6638b9a9a530b945d84af7825e2e6a414c7df098e34a457b8475105e10cc4144d298a7611a423a882e95ef1a0c57b84830ebe1074414c47b1051349e1be8ac2998f203409787df06720f843158cc70d0a2dbc4114d0985661e12236c46d1a112eb62368bac996301246584b4b870a2e2c3f7463988da10bc5d6863916953496087857a9a470a043c24d1f95ca157a613c3c518a52f461b4890e8c6f18dc5b7429580d600dc01a8069052a0372221c443082918de217863696b70da42454385984e11cc1c2434f869e180c2df463796a6285a2eecb6f0c6e2d9a265cb5b142d0e1661385dd099613a411c880717a20f1440583851a3e11fc34287d1097a0da41fa4d218242311a68fc53b0a7e2e3c23482b3103a1e0466987389a231e043a0821f0e49309e5c5880d0bbb0dec26584e90592177259fc239167d2e2e2a582cb09d208e45c584c7184e344439684590e6134465c584c7047213a4165868d0ada34446698d1f08b22dbc3f24d1f99a61a3468ec56d16de200a688cb8b1a220acc26382cb09d208e43bb84590ef50a865628b0305412e2e405868d158a2c0c5c54d1b86d2123a613c2b51a212f6e2668bda8cd308e41bd8668899313246134ad395a6))) (q (q (ReplayFast.packedGroup 6 0x28618880a08a8711cc6784539835e2dec0e7852e8a532b2c0b7816712c1137e23584de886f010421b400981620022285c04115d9068e0dc81a282e30b340b8443389aa10ca27cc4d119f113962688ad680a70b6402944d989a61c6a264c46f0ba9001e0838006896b0354630448d86222eca22cc0c11789110e0028b76887300145b840f3800a03ca132c00504c9099e0028266803f00f400f439989da0e62075c4d30cb1004e29b8d0e801b003c19b81d9165d001e06980ea8007001c2c28091000600340094263800a098a21bc0b9165910565098a9502ce246214ec56d158a08dc60d845d0539102e21c8690880f2ce438f43e382ce05bc4ad418b82fa062a1c6c39515550e264c7834913250e160b381651191062e0248043141223941a48a0282ff05fc0c54303874a2df2163c0bf15bd0a5e08f80fb02020ebc60a427f86c619e2047c1e9011d09e6051847706e909ae0078c84849700ac58c424185d20c4417c4235805602d42bb41ed80e601c422a41ab86320c8454b40dd805a00ac441406d823e331c002828c80d7193c5e48005198d01a608980b91885019e002824104d500e62f08b1f0c561a1c1f1845b0a8100de007807b16520764294403589a22d04670401380620c645ae400f80720c0c007806700d21b9c34e86b104720b1c009827f04f211e436b401380ce003c34e80130d621b8401c8035006e037415784c9167d01a618186e708e61b6a033c0670d8100e600980370072301436a4067870a004a019c16310ed004e37080330d2e003c34e86a9002610ac203806903da1b52009c0130db60e3435486e109a611a40198697056e087c4974033801e019c0358013046200ca034c0130db501760b3816f12a5004e354806b00d2017414b800f00ce004c03686e10a66134c34e86df082a10ac12586d5081614e40d586d70d62139401a8039046a0a0425a81a1145a0e24496424b8dbe105421584030496126c21b8033806600dc0f9424b882a10ac12586b10a862d4c5ed4415880e1b5420a84710dad1056007869d002601ac20c81ab0d620a0420a405d86061b9c2b0805c886f1a5c2fa8a16882b0684318424b882a00d401b824b049a24aa20ac035006e2884128893286070c0c3704407806e00e420a42cf85660b3c203441789da30ca203c1e1080d0d8615a840686070d8418186b0881700dc01c8442871b003c34e4303860613bc268800f0d3a1b3c35482d5046a11621c2c00516790c0e181800509de13440078035006e1a7436082d515f62b4434682af19910c0e11c82cb09de134422c86ce852b151c2e08b8285270b5c5e14257924a24ec1f9893c83130dec569400f801e0624149830316660d8432286b10db61b04370854b0b82095c0198037071a0abc0fb4293801e06241b086450d2e1ac412b86e1052613bc2f2425789a21b820c4c00f006e00e435482950312105c36a41898dc21a5c0c483fb06c2191415b85430d061a0433d863d0b96102c35884d90a6a13bc11a857d0712095a14ac00f0066004c01b8b330db60a5436a85b703e60abc10e86e108ce00cc01c85430d061944247836706890a5601b8039082d0a4e59b86c084ab13e42228526801f0d8400786450dc21b7c2718b6b0d6d003e32286df17162c5c37086df0c8a138c00783fb0a6a10dc3548a39056e0a0411a8cfa801f10dc32286e10dbe131c271853500d200e403582950d0218ec0078293070a1bcc35d86af05020adc12a850a870b00dc01c8385082909562e58281046a309412a838b10c50e1614a86810c761b8436f84c70c8a138c215850914561aa4007c6df006e00e40078c050de61aec1c286c4852b1b8421b846f0dbe131c29e82af052a1b8421b8a390d5110de34b8b330db61b8436f84c7006600dc01c846903e6316c10e82af071a1a0c328848d085610dc20a86d4962f003c3604a2b85021ac2129c281046a094a50ec03d162d003e11e800e92d707a450e48df88d21502286cb1508c61432302c16912b915264d188df12ad109e2348548882f136c20b436d88d20ae21b0c06d00d201ac033853886070aec5154219994e0d241b640a185d2016c2fe8be30605007e01d88c9007e25ac10c801f00e200fc4b58c01084e06ba00fc03b119200fc4b58c0117b20d840508021003e109c302830a97b300ec464803f043225aa0c5c18b16872f6463a41a789120c845a1405385a21d2a028c17f00a601442da85ad0bda069c6368281087d0a86277823905412f16108809c97670ba41814009966216340048090975b02c463e8b679776321a596c31314012cae18b8a0095c703045714b1981ce15d257ec0d101fd2bde06a857a95e3010418a85a495cf18dc3f141db83b62b9a576c315196d175615a853c8b6715641f641a3821609d40d182870b6617521e5c3c7184e0f2a047c0810166023a571c21116ad2b3e0958b20958f0324560c11d02f928660f58bc4834706e413a81a2942f1b545d68696925f123457e838c8dc71b8c4174833872a32aa142c2851065210641a8d090f7920f65d685f58bea1a0451c4829862615ea40fc02f037e169238dc2370566094a376c14105551b8e3af821f0e7d00260048cce8d930c34347c33306e919fe1998b2a8cc311a458341e793ae225c0f389e68c6f314c40a460d87be2bc430745ef8ea6087c398439d8a3a) (ReplayFast.packedGroup 6 0x84433c46d78b821b5c0ae89c9155212244cf48db918e26b44b0816b13f1231e46389c102ca253a463c16116c517662ec88c3918e057c0ae88c2911f26545054885910e0574442888f125a262a469c8d902c6253a379c6f311a6057c0ae88bc91a7236c0b489528b832b844f3405d88fe01721ecc91f137e05744c2427384e627cc4ad816b134d09ce469827109120f640b589aa84e327840b589a084670ccc1e9405d8aae25042428ad90d1e01e44d9805d024201ec1978cfe80bb2b644a083e9045e12042e084850d1e273c588852308f201e40d7851f04660174138894c80bb09cc244805c939f04f449783449283155c56c84850d1e273c4a08bd316fa15224a0c48515b21a3c4e7848112820d124e7c92f136305441a2494d936211a43d2427392ce09ca02ec05d13c9170604b894c84cf170413349b380ca01841e9494d929a121456c8079090208c40fa497195b219ba462c03d118925360a4822f12b2155c56c848108fe19bc4a64941865e0f4c090894c91cf2504473848912e205744d94959824225624d8c7950f261e6427c87a4933702d433549938d1e0d124a6c0a30a91247e0b0816512992476216879e87ab04541ea473b923e24720bfc17f0e7522e616488b8931f0adc269872b0e5e30c439849818eea0da43be497788d2119c410496f8e9a087c395492b8b0a329a449c10f15ed221e01680310056221a43ec87d1125248e0b281631205231602088c4923b24ac48e810b1245250e4a1816102ba25ba4a1c9b102ca250a4b4c041007a26324b3c98f122d21f605b887c912721f405d80b31125257e0108cec91cf273c0ae899a87b327dc24489f284e7239c139895e84ef0ca41ec427382de27da0d5c313035509c61388a63130209d451d427184e625dc138896884e709cc13b8a2e916f09cc13b89d88a9322dc2a44947838606dc4ec4941938e05744c948d392a612244af48bb807a22ea463c8d302c6251a1f1c8c707c62602466c03101722b5a451c03d12cd15262a488a3119a05bc4a0495184e2254250bc15d02ca26f21ddc47f09fe11e41dd491f821e247a1ddc26d0775223650b897091132224244888c95af0c642d24ad3826e00a24b3c041007e259a45dc03f007622ea019c15d006523e602381cb00f522fe47c8165117d2aa655489b495632ac44d8816f12852b4647b89b502d225ca558c16d02d225ba554c9e702ba25ca02ec05d117a285c0b2855911e514a6294890713f2058c4c34a9f816a02a44884a21805a31524f1c0b50172225a3adc0b90eb524ae088810f020e2552460c8ad18f22442370c0430dc122de45188c102ce059445b489b93da27f449589ad14160444496489191222ac418b8a9e91230c841898aa890fb21f405880b9113521f644880b513c5196e32d88db0152224243cc87d10f22b42471ca2111c521e605a80af10f12b4644980a911c521f605880b9015621f2565ca2d152f2a5c0b1815d11b12a5e4a78a3182be232a516c9ad11d205a44b04a2b93ce23dc0b1897294430f8c4f94a1782c623d24cac91102c6265248fc1150212247a43dc043017a01ea3adc0ab1221017602e816312dd196e05880ab10f5122e32d848a82ff087c3ad40cf82fe277a04dc09b019d280e4fc89c102be241a4e4c9c9141605744ca48c5807623124eec0ad016621e207cc0d301f1274e29185669347267c0b1891a931f058c4cd492182c62482445c163111525ae0208b2a8eab1ccc10f875492cb085c5f34959993e03fa4a2c3ad0205164e08e8c8081e304442c980f0927b136c208493b890a1592497c12b191524b618c8a309257010401f89dc925328cc0db8a4a91a32fec120481f822a207a0d4c1cb03511a761bd869c918325144d1816311a122e6169874a9147228c0b6816102d622e2451c54902be05744604605913218140ae88c8913326a430288e4910b06dc0e18964910706fc0e18a1e80070c64001427d83420c0413e41dd88de07742998339110611943148683158612945c74883895e128c61748778f7618fc3d242a182620a82135c129019609aa265c4cb0c872c9c2e7c68d0a99132e16b8b6b0c1e13ac33d863505be1e4c23d879e86c3077c1b043518c862c2a13ec09904fa132c2e7846306a1003e021800e90c702fc637835f19b9083e0c0820e8e3f0e54069825a8e3704ac1e9460582be1812379c8cf1342058c4a146e787e62722370c0c100f5067e207819e8dbf04c467b8ba28db7011c0e7807a83cb228c36d81e503d6227236dc96b1131197e5ff8aae847308e40ef865e8daf26d44e4848913a511064a5816311ad01e603c807507a51016202831d08810f7622d84a507b90d3e26982b3069d1b5616881311a6d1b3e4ce8c2b14e11b160e185a48d8301bc14646bb9672208a35bc0d318c11ac601580b314011abe05f8c6a853b0acc14e46a989b6130a34ecb690cfd069e0e281a68d2f049c645466789de19fc315853506f60f7422f8afb0cce1a3233fc6930a99065e15d8cd7047a2e740cb8cea85fb033462682fd06e9191628786448cb300ac0178031005a22141a189288c9f111c58e41d383a60a32322c0db19c518c620789d68beb074c2f2c11f00d5178662f82510b5617562c88006801f003c33f45c1801e32ca2bec00f196115de00789588a97003c5974029801e00a203dc00f00f5)) (q (ReplayFast.packedGroup 6 0x11ac39a4001801e00041b18036801f05240008037090a11fc2b283a5001e2b3c565403782920004242847f0aca00dc0078acf11a500de00080dd090a003c01b8483024203045f8822d046202741ed81950042339c19d40dd8002037423f800f159e12142b2841481bb0004007848501b9033e10a86788003121400085650902121400085650292003c0a98679019e0e942ac8548819f121400786790aca268c4be827280030b7424082dd001e08541f68153082a054c0a4815702b20b741f68037133e0484557824b00020afc1704001800a003c105899f024200dc24280cf0a3a136c0008ac9139e2f32067cab9061a2c4c1ed4001935e0e9c2ef88790a32273c2ee81ab0376033c1d38c450726222400088b085bb05240078153090a08b433c82bf071e0b740f383a515950e3e1f682e308290dc60b08a9486b311a42b741e789fe157a01bcc1f090a003c1998c4903ce11fc2b2803706b2264c2944359890a003c1998c49183e11fc01b84850aca05244694037983e1214007833318920e940f3847f0aca048402283a9074e03341ed80370762007424184850aca027420a41e7890a003c1998c4901bb11fc241822d057e0b8a007c153001d01d603a80dd02d605b446540dd91b205bc4a74075920e261c0b489c080672ac445e400f829200cc242800f0acd00ce0ac8033001e325409083591596121419b8c9500ea1154090812d08ae0c3462b80dd03ce231a1acc4850066003c19b8c9500ea115423d86c883cf11ec0e7c21b0145033e44d892681430ba41888304801f00cc28c83cf04960284067803302920f3c007851f090a2a5c34740cf806614644d580330a3e121405081cf03aa0cf41a08157110e052429285030e76033c0f342738c0a110444c41e78cb6234c2ec83a1071d033e1ae8bf6814300cc28c89ab006602840a48273090a0cdc28f88d308a211ec23c83ec814300cc05085191355028601981490a3e2b2c01981cf03aa056443e814902ae09cc292851f079e272446983a10142249c4f689ad13ae079c06740a191a6075432c81cf036601c419b80a1192200841b1809e8143228c554873b110a23344e289c306d20282139c0330a320f3c1258033066e0f3c28f844b029209cc1ac800f090a1a3c46383d9133d0d66007837100f601141ac899e84e705240ac81570066146413989ab0a4a147c2e080dd8e76037450589e7124e27b444b89ad12c232240e1803d0b0a24b42c789fd18ea18c22e0c51f118e234c1ecc55d07d909ce019851913560524019851f159600cc28f814906c6234a125c3a9188d00ce2e0824b07b21214199833d07b6048408286c9068e32641a0839302921a5c32d8c4513161a3c4a386f3118609cc01983a1038a0c740004697890a264c46945c187b205240a986d687b3092c24285668497054c12583d9074a170450940a1808202822e0c5c106820f641d383a50496055c1c9833d154e222455b8a5d132a1a5a444c51d12651a5e0e280b70082221c2b585750bee16bc54d82e917ea0c122e0c24b02921b5a1ecc149049612141ec85c10d1f234c4c98a2c87b3092c24286d704e605740b188d906ba1a3a139c485129e057c34b89931195092e0a9893b13be05640a481570a2a148c1e78cc70e76239c1d0855904e6250c1ec89bb091207144c68889129225a412549bb92860f640ae8165091226ea125c3170495277e0a9893b08fe121434789df0a2a05241e78cc70a91277e2ab893a93bb2c444cfcd2f1425264e1ad868e8daf1b5c1d2899e92fb13fc69048e791ce264a001c0b500050866189821891e725f44f74605825e1812150c2cb054108e6164823891ab11a45ad48cf836a2f5a07cc10701f106562258194849702c41254219816a08620d3c0bb034d22f647988bd02d6233a000c02b0af216140488ca70102000446a49d989d62daa4b6c9df12da058c47849cf998e174c26d802519cd147628e89aa937f11a427249ab879e331a4d3c51f19291a3e061868e86170ca418549a38a2a159a4d0c0b516cd267e5578bf914b925e608a810912f1264e50889e5091228224c0c0b90156243a173c2a305cd06560ca8cba80bb11fc02e48d394261a5e4e8815d1339017602e848502aa1a5c4d0405d96fa017423f88d317a626044c7c147159526060a888d391a608ba4b3c9671421256e05980b514b1234e685805d090a13dc23f88d3000a256c68f8439047a0aac07282ed1341256e02e88d31a16120415e82dd1721234e242847f13420cbc4698481133d234e242847f132612044ad88d3168a056a469c48508fe268419e8d0b00ba256c0fa848508fe26844698993090222344d2888f150611a44c7898092b7121423f89a112b611fc2408ad9014526864d0834492b70174469848508fe264c0a48aca8cb7256c32d49a195b21a3a469c4f7024203fc01280e301c2234a4c9cad9125e264a4cfcbb907a5223644689e4932b0c7418b8a989267043c08a8932928f18144e848cd8e76251c44289b71386070c4664283850627c24c5c9a3142926164b9816514a5234e3548ce6918b02ac058888084fb0b4c13e42ed85da0e0a1c7c8c5145a0e3c4d788d304ea28c2462c8c5145a0e3c469888315d2057c188890c928f27f444b89e7135a251c496489b9136225a4adc0b713b925360dc8a3492831ccc15b877c923f) (q (ReplayFast.packedGroup 6 0x296c07183ad14ae0c540208073050a06a44da8145126206b45a781491496293c126836303661834441818115790d8e0168a21078a0f520d6c2fb14b6038c1d68a57035226d40a28931005a098c18a8041050a06b42d24263817202c40558a59113e314447b41ad85f6038c1c983af035a292c30681c71106297c131852b14b618dc60341ad80e62d3a0d4c2fb01c60eb452b839300e62d3c0d681a902be23dc52d8315008203a41b1817907e60e24449436394b60c5406a80e9050a170c1b1838996960bf452c41ad949606cc30681c7110606040d6842314bd0d8e05c802d15e10bf61ad832d04f1038e081807381be26d40af88f706c6037c4da815f11ee036449880e301c2034400e802505f6296c04f807300de030c52c83f3063e04041c983af0b862d2c17f86a915cd0bee1818a5c85bb029c05c809f06b62962142c109021e25cc0d4cb551261065652e8bd302ea0d6c52c83f314b6051c1818aa883232a7c63188c0831323ec535834914cd060e1c488c881eb02c405488e480530afc0148b01149a2be40c8818303a2025c07a834518e606241098473046106261098d2881eb2c0410982bf15f207440668499046100a60148245026a2dd2014c097057e16dc57c8b0103a200a45918b75058a084c25f80f508e6125c16e8189050900a604b82bf0b6e2be458081d1026e06540148cf30906084c17d82a5068a12ec17e4195826a04dc07a802909321b9a0c4c2bf012e16dc57c8b0103a2078c69481a9097612fc12280f508ea12642388449092e124c1a2819505ba09b4082828f081a22440c48a7314d229b44508a33037601044cd40f5977208c407a80c9187a056c17d8ad289e70b1427948b1800234f223ec48308fa09b2457c8f104ea232a312c205067218942dc46058c0a0402456c1a11491197e299865e908f011442348a385ca2c8a44ec2e5055113ce097869c85ab0b5427784f28b9f0b4414ec29d0b9d20ee0908cfc881310243de47cb856e1cfa3c7c83b0f9600d43c7437186e2274244dc00517950b2e16587b08a7b2f0c3cc44e9857a110a231cb8309a21f82149c4d105261e6213dc4e904f500d609884d1046e0acc29e80350cf6118c6824899852e14aa44bc4fb0aee10e22e2c1c30b8a0a1a10dc21b15dd1a2e06f8a47169e1a2a445c0c31621002600486188f4f0b4c3d348898fda0b7c3ee48878faa065c395488585d20c1243fc10302020074037809e90fb183c156439b89660e6a43cc16712e9133e267892490570b5c3d246598cb21cba250c82b094226a40b688e4905712844fa460f8976183a409c2d70e9114d616285348b0704bc2c14809805a24b2202c02f08090e6e278839a86c311bc1b0471f862a1c7a047c0b3011d1fae1d681008f5707fc4b640ef81de2fec60147a9951a0fcc54847958f260da43d0460d8c1a24a229ac53502ce058446c4271928609c44a947898f1227a22eec5dd13991e2613a89da8efb11d41f64755837625aa39dc38b150d1cd6000852a83130a1433b822703121a3a379c8310f060a043d245d98bb222ba360c1c71299138e40a86c10ef9103627184ef081912e626083b682ff05fc4154425896e12e41da440d89d61eaa0f6c40d084a07b2303c79b1032200430387d28dcf0bec1a246d792a22552364c1cd15791b06140879a844f089c3ed407180e21b0235dc12d07a51a5e2f788068d1f1ddc3f582810f2919e610f874e8cef1dec3cc82811011197e23786768cb3087c3a8424b87fa092a283c4c70a0d0b2e16587988c87134426987768c630bc449e460f897e14aa28dc7551025080e532898304ea28f2100c2010406289a22ac4550a3627d2306c1b9038628a2206c32b081a1b6a302c07700de0dd22efc44312be099a2c1c5830a9205ac46445dd8dce26b22ecc89707e622b22e0c65f14250dc61b88a128adf27442b78a5c8b0705b42a4456f916224fc541856f14e1023e0f48583011d15be25a8bbb011d115628d84548a9324144de816913050c2610982e28043326c01083088a3b244c0af89ca894314740b084a08a3b26f40b388d68a37147450b894a8a27146c28984c28a6b26b4474816d13f114760b0815d1305146654a81651339133e49088b288cb2254445887e88af24144c1816313e911564d4816b12b90216475896302c62752041c08501061192228c4d1099e134c3c4400f88de003a202c1c10809112e5dc8b4688832c1461a43dd8ef60adc39843d9877e2aaa1d8c8170f660acc3be438f91ca05bc4ae4279818609e2114c0b701622272075c2cd01d5089e3c982810ee906ae2a78790832b089c114807a8003065423980010fd206ac0ca800108fe0abc41688070fb2139415f8ba08357065400081ab08e61fa20d5c19508e6000415787b9105a201c098837b0c1906560ca838f07620abc0d584750f990ec60ca838f07620abc405860f0cf62aec1e7c54f0f310ec60ca838f055e132c1d882df0c561a4c2a787a4871f1fbc157880d077a20d41c784d109ca082c23582f10d750ec623a84cb0fb90e3e23a87de867715041ee853e83571f840d587ec85bb111c470424b8a6a13ac5ac8b0e84170dec55182de83572c14566853e832b000415783bd105a1fa44178195107e2dac27787a8832b183c33d8635100e190c5cf8161163503761bd8baf16d900de23582ce801f) (ReplayFast.packedGroup 6 0x1bf42688433041634b438b82f1080d092e0f7823b040a092c33087030dde11c45b584eb0e01092e0f7820504760184024804700ca211c58283db134e13ec214859d06ee2db427784eb0d7908ee10286fb0e420fdc27786be83df1c34378820500c20124021806509a21c2438781ef04761bfc1e983d8847701840248047108e13ec4d385230b3a10a410483770e16092c11186b9148209bc5334223808e010c20d88ef0692290a104c04900862a9448b834915590816021804906ca1b1a0f7c049008a018403283db0766010c55581ef0df20f0c37741ef984e0efc38241eb8e060efc37b41d38a2631fa0e4c14904e5070611686e300d106d63bc879705021fea0b9c129051905c60b881c10ee905c63b9878305620abc19c8171036a33cc58a87410c5218b42de86010b422c7c0b941b58f0606d43c041c188ea1e0c3218781170619ec3b9848302ee1d020b8c33906fa1dcc35386ab0562078c1578131187218a431685bd0c0216840da878119e61d040f082cd013218940b88b7f0446195a0dac46909f21dda0b9c13103c20b340b88b7f0132081432b8ba50c7e02dc189820902e608ec0db81090d4e28720d6c9fb1212058c4c441a9822a02dc362419191c6248c1f1417f8cee0a3c4f6414f8f5227e2092c17f00d1048e16487b881df13fc60a40d99a420ea45be40cd81be2dca00dc0d901fe330c0924019803224040a480191202054c0228aca803300644748151003502564d2806880370064474814d110206a447e804711e201144658061116a0334476809503a6006c03282ff116a01144658247000e1644304804711e2033447681a911fa0964083801911d20abc024890d00c631142018b9d081e246c0dd841b062e1ac421e8069090a34e204ac881012a091c0774095808a232c02388f1019a23b404a868881df0124486890b008a232c003858b0bee048c07789148247012448680451196041c0698c0d0092243418881a911fa011c478814f1366246c1c9841b110903360f585e0812b242c02288cb020e034c00c88e9035223f4024890d00ca100c04a838b122a3264292893c812b234407640198092243402288cb0032018c0848095019a23b40cc868903c6100c0918881118a184c45a819112160ba455a8049121a242c1888045119606a447e806100ca30241c58915029e24f41ed41918092243402388f1188a103c48d81bb062e19aa091c04502ea263a066c04511960424024890d008e23c401781b5019a242c0c88155116a048c2c8833f086e24420c8c04711e2025402288cb110207ac2f086131169033602388f1036a00bc02288cb021201244868c450622033444088c503d615d42f08b31116a31640a288d8819b03340aa88b4819b011c47881b5005e01144658109009224340918591086e0d044884095812a23141a0875a812b091c02288cb012a22d400385910be2161c2c6802d021206a447e8049121a011c478801b188a1d5448d81ad11da07042ba8beb12160334201814f0481033602388f1036e01a400c8063033607bc0f18881019a06420e0c049121a006c1888beb121506b612380451196025445a80070b2216ac01681090092243402388f1188a06d450c8437140222044888311067e242a04ac247035223f402388f104ba23b40d68155110207ac50c85a90b0a02520d6c155118906a60238045115e1aca066c1b3036e01a4066849d189a120c1184195837209d450e414f8716098c48a412384a2001a041c30d00022b6203bc25d039101a60ca806913ce01dc0418ad1017e048c0be407780d2279c041819515a225cc4da816b14a60b1c5258a5d126201dc44f814f194a31745278a57042e1adc514858b04ea165c6608c8314b501de03489e702a624c403489e7010606545688973058e292c52786b70b1616442cb81a901f20e4c03489e7010625cc0ca89b514ba2b4405f8c8302fa296c03b8cc110c6295a0d4c06913ce020c0ca8ad112e626d40b58a53058e292c52e82751452085c6668be714b2256c50f81a917dd0656034814113cd050e0c08c9281230d6c13c4083810605044da4083823a2b0460e8a59018a227c04185851911020e0a689311952179452581110b1e02440414125873e0492071c3350db5024667784b504a2292c2fa8a1e8107054c527407386a62d92034c17500e62aa4071807312e605d45548a2b14ba051449880d3130a05245278143197229640d4808b05ba057401e828510be21740348a5f093e06b42bc8a011a4a16142c880070a8a121c335809101060adc3148b9f101501a6039897302ea2aa45158a5d028a24c40698149149e065465c8a590382098c52d8b4b00d2091c1288a1f17d6009c0ce4263825a149464a41c1832a05d40398a2b155225cc52e8cb914b2022c16e828501a62fa42c685a302f60fcc52d812d0a4a09dc67e8a57181a29520d6c1c10376287c4b28a28832b05d40398aa9028606b4525817500e62aa4515814312e6297465c8a590352022c16e8043007a0a140ca889f028a052449885df149e1adc2c8858717de280450f860d0392078c6314143805a00ac4988143113d06b6039897314ba05d45158aa901160b741428a4b197229640d4803d103e287c4c285a512ca18320d4c31f06260c6452d8a5714aa0d7c1d08b6480e701cc52e40e3828e227a039c26305f6))))) (q (q (q (ReplayFast.packedGroup 6 0x74070803f10e2014402b886100c616ac0ce859100a900fe5df8393023a003442d833d10d60ffc1fe83fb038a0c84244843d0c9617dc43783050fd621a201dcb55067a21ac006885b07fa0fec01d811d177e2dcc070803f0c1216ac02b8871038a0c84244843c80af00740118025109e014443080630386043c0ce8856807f00ec5b980e1003a008c0128bbf023a00bc4298b55109e164401f887100a22184031819d00ab31d442b40518702144c0e9806704be1404229403f8c3a00ec5df839316aa213c016800d10b60cf443580bb003607141908057079621b201dc02f16aa0d0c0ad402f96aa213c016800d10b60cf443580bb003603345a88c7107722154430886d07260fcc0e1831f005e187c30e85ad0bda10dc500810f021221a401f885710e2050c42c400d867a0032017c01b07950036006802f00760e4c42a886b10da0fcc18f80b910da215400d861b079500ee00688550076213408180df02be214a01dc03b1096003442a808908b2219408180df02c2214a01dc11b001a040c0468ca0805f003442a806b10c221ac090832f005e21c401d80ff0a220f5a01dc3a510dd00be09080b9003610041ff81c7064200bc42b81d1008e1b84063884d109600ec0158c0b00fe015c57e8568805f071c0178057176a046c429884f1686043a006c06b10c20694436832f001a012403088710d82074442c885716fa00bc1fe83fb00aa015c02885fa834b032408e806b10c221ac00d840107fa0c7c0eb88f9008e21640d981d903a200fc4388857021200bc325862f0bda016c2bf8235015e0694425884d03f22f1a0ebc31f023a0ffc1fe8331064a21c44348109191a192a035c11f03ae01aa0e5cb55109d06ee08f8a4702b5067e181886e831b0c6c043410f88020fec127818c82130ff41fd8505038e0c8c21f408787fe0fec1c582f8802300440408151109501860e5804880af0e9c43480410036015418b8ca280ab0ffc1fe8393074e21a418b8304809f0cbc006819f03aa01840fa404b836e06ec42d800d10e1006e025885502122144087884f022a218408b886d020a006a025c04b019a2144083813b109d012e02588610222042c4278b5510a1012e0a6884f020e2144089886d0096001406c404b90a60534427810710a2044c43680d5009e012c02a840107fe097442580c500ae192c2bf8569010e2134125825110b1015e5f0887100ae01541fe83fb04b10976429814d109e044c4368be110e20354027804b00ae015420083ff07fa0fec04080110c9a096664b843e84a310041fe81a503f2027400e85d28497304c364423b820e00b401e8315106508c610a8ccc84530094637422384fa03dc180839a84170da468d845b06990826166833902620bcc25784a3095212c4230420585a20d820edc1db08ea1fbc1028b6f106908163ef867b0c6a0b7a0edc20503b600543de42058382076c3de801509061f7c3c287ef106a11ac3e584e483df14dc19c8654838315940e041db85321fbc0ed84670f0a00d441a41db909211ac3c740e5890a08b403486790e59036e06d80e502b50656336867e8323047460e418b8aae0e8a0c1cb9509660b445c4417d8452279405988948053045c5db4015802a00a203dc015112d019600a826a80c700541334061802a31da006c0150019017e00a81da80a700542bb4049802a152a023c01500f5011602288b70f11011636b895680872a3c1f98a8a803305bc4a540158dca011400c80150d5a0d3c3594015802a011c02286d30d5a1b64361801909d6134c021801506ce151c34686930ada12f451c86d10d3630d41fa8b750d9a0ef40c8404780be0194238847b06e9011602280470032005402f806500a611dc2418374808f011400c801506ce1b9436186b306c213bc34d8afb0d221944023821d09322c3436e40478582281a022cb9b008704bc02180190da21a74365404380320b5c3594019802a017c03286e908fe11cc1ba40178216065200ac6e5002a1ba402486dd08d2005c26886ca802f1b4458382950d8e13ac23d86d8802b012400b801900c2017c021804502fa00545654019803212040c18063008e11fc3518aff0d41011e0318019030611e402180470e2211fc375809906d2240a023c0190d66060c0238a3e80c7006424086b3030611e40238719147e1a9200cc2db0d3e017c03182db046201840be80470086011400c87ab00d1060e0c5804308fe0b4c0c186b483170b1424086a508fe1a843518369031501d60a0807483d72a341a48a88809311d400b86c700c2017c0be80430092281400c8045111e058c1a489908307026400c40178306005c3be8564802f15540c14015802e005409c41918092011425f84b88317018402f8043008a05f40c84183808601241b286c703de07ac38480430306243c1b484730db9060e0218049008a060c030805f02c6062a0f5c1ef08f2018402480430da607ac555820506d22a7431189a70dea088c104420588e60184032871d07b6269c37b84d10866082c318871483d707bc0f58049008a0ef41d986cc83d71b4c0218049008a060c1c981eb06d201741c68a9c83d71b4c1be839308f2349c313861108e61c6418084f103d60e5a0f7c20503de08ec12584410e260e4c0308049008601941e983d90df9092e0f7823b040a0184032824b0e261c1c42383bd07b6) (ReplayFast.packedGroup 6 0xc4c0e1803b1402002451285990726012c07c4011848e000c4bf8041126a041c016803d14c2176c00880690176070c5008357064229e40278a8480a30ccc02889b9000625fc0b4805f150501465418c1f1972000c1414021923e085c010806880830534020404d827a26e2024c07314f101064f881451372000c0ae897e807f05744dc400380062a0a006c00d13e100ae5b2847b0ce50036058800d114900860db8a3680070c0c0014009901224bc53c40038006002401088a5016a064453e400980122294010c151000500260108a611502046400489b9000604740208a7b075a016c656811b004a24d45ee8a7d004600ac5308a810232340401f8c69003624042108574808300244dc8081005600845308a810082142c64e4041803600860018ca90bc900260a0800380120ee4004811b13e2000c18189391372057c4808c5102b5000e0048c2b008229ec00489f100c2298408a80511502016c02b835f18d200845e9811b14f2340453e88a5009201340014057808229ec0288a8100b627c40048061188a046c0244051808229ec61f89b9065200244f8815f0bae08a448040418606002408d8a81062a27c4020800900c230ac024c935005a27c454081170b4a006e53081bf009100264f88393074a0eb45408a7b00820c545aa8935005a018c5308051114a006c0d48009149d01260248a24801324d454083150012340419e8a7d0432240410a827e8013045c00483c680372a0418a80411272015c1188901067a329c53c8d010b0a17a400d405793e22a0449c8a61126a045c034805703861ac417e8cb90b2234045ef89b880a32d541d283ad14f627c4028893918a224040a3815f1371014649a8a81062a0e4c03385c301aa0142031c06300a201940318b55126a0e9454083ad14f60c541c980d50b86019e1a18d0080cb018c1d283411271018e5aa81ba80c302e405880ab14fa2294628890080bf0244480405b863e00bc5ee8a7c80af24044f88a6102be0a0c54189b901be175c54089f100d200ac0e180b7128a29ec285892a80ab04341ca8a79150a0c5c015803d00ae293c02a8241189617ac2f385f70142123420c841b086a0d1c51b805f00b5015601e8a8514f20e540868057149e0c5c01580610bee185c1e4843b0ad602c44f8814d00a9018602b8a4f062e00ac050848d0832106c2178431068e28dc5db805f841a02a44804057862e00ac05981c50aea15ac5db85af0bee090421780a080ab0ef449a8d010e520ef4681871e80a3051c4dc400d81720d0453e400b81d2176c530824912fe00f401689f1022a21d40068165050629dc5418ae3197201a453e80b70386012c07c839312ca28dc02881f9034e2a141e0833703aa0a1c0d1887b0ba2002c5ea88a480a3022c56c809c809709d44b28a36809329840dc81c3038e28dc527820f150900fe0208c4518d229ea01dc935030e29842ed8bef0ba900c60a089b8805f0c5418d8a7b05d629e2011c9a117bd006e174831105e900460e88048801b0034008833d10cd0036006802d0056008c427400d90e60034428802f10aa21bc0b28865006221ac1ff83fd0ab216cc1f5834706be0e4c4348313060e17f400d4031805e2154006805510a100be435800d10a200f420083ff0282214c06b8151109600ac05a80810ad21604643401187fe0fec008802f10da0c6c17b402f80220ffc1fd82f7007e21ac199803110aa04ac0658047036600bc427831d062200ec43888690b6201942cf85a710c2043c42b4031807e00c4435403f87fe0fec008831905ed00be0a6802e80630034428815d02c6214c4268cb910dd0046018800d10a217cc2f585b50022215401f830f00b20c6c18c831d062221b4435887110d20144427804b018601560b1884c80a30034428803d08020ffc069856902c601f464d884c80970034428840107fa049c02f86db10c2137442c403f802221542f3803100370034428803d003605740b1816510a621344328ae310b602dc02d81b7038a06f442c887110ae060410b8b60805f2154017814510a500be006815d10a1008e0aa884a802317ac0188023005e21b41c58011109d00be2f985b5007617a42c285e70bd600c40068851007a006c20083ff005e21ac33780a7019202fc062805b10b62134425804b038606f4668807f10b2218442b81e30ad201dc069884e805f04ac2f985b5007617ac2fb85ed001a21441fe83fb01960ccc02383db0e3606cc2818393087e0284438886900ca1b6c017403b801a21441fe831b06320c74188886d10d621c4434812b0196038c032802f8b3e216443088cf10ad008e2f38595001a21440118be9109d008e2f5803100230034428803d08020ffc0a5813b1096214c04080d70ad100360e58023019a214c06a800d10ce006c1fe8bbf072600442fc80a110d20e9c436838b17fa0632008c023019a214c06a800d10ce00c420083ff0b5e063443683a710d20104008402390aa008c0178b55109e0034433801b06360e2c04385af0bce18642ca83c718fa0e4c1dc8852805f2d54427800d10ce0ff4017886d06360e2c043886f0bd6179c2fb859518fa333c42980d1077225141c9888510d100be017886b02420ccc2e98873193e0f6a006c33d10d600ec0068855005f0fcc011c19f10d90036017885316aa213c006885b023a2efc5b980250046)) (q (ReplayFast.packedGroup 6 0x11b4283879d0856104c2088add0ce619d42a88a4508362a8205dc0030aa229fa05cc0b3016212fc5d8855b0aa62acc00884f7016f0f0c3d140b389ee13fc11740b189ee13fc11780b3002213dc27f80b10aa603dc2b98ab30d9e046c61583bf09d21a3a05ac5670121012e15e804a8167156c058c4bf172502be5a282ac802313f427b84ff09c212fc25b80af0f2e1fdc3fd84c701621cbc059875109ce0abc59d86810b9618ec15e81b50ef218e4284801119ca1fd2059c4ff09ee02c40fc8473002d02c627f84fd0fee1e5c25f80b10ea2068415f82a50ab6154c0f88a48816312fc16d8bb0815f13fc3fe40178ace005a056c1a1044502ae1098b00815327444ce81691231029e1728b988143128422a8b55197e056a04ec0fd168a115204dc33914721a0c33d84ad0cbd004e5c186830ca218042348369185e07ec2578012812b102441a4091845a049200bc22d002d01661ae821a80af016402b408d8ac613fc5d5408b85962032044c13102ee19ec5c184a5094e17241ef40878a522d1446d406380c6255446e816f13d101fe0ed882280fb08b434b806880530b7c0144077859a1e42039c481170207da035c519142500e629f8541094a129c22e8039053d005e00b806880cf08fc0c2818f04ca073444d404d8f5e1f3410487e08037013400d40198b06152400c88d680cb294447a816713c9018e45f816310f10186031805b197e0182031c34100c3225407a80b5141205f41ae80ce80bf24945aa895c80b7260450480af11c9016616c87a680af204c3af405586d2014604c802a809f030c23b8020809b080447781fd11e9012e2a183a2809314d45014047825e0b1469b402988d20ce446a83691a36349c1a6834b07ea0fe40e280ad062e00a2021c15103e901061b3803f808627d201ec1eb120d00ee0ef82b502622b6c286829f0c56129c34284c880632b6c33d86350a1900be2a6868d158a19fc3158182805713fc2af8aaf04362462011c22d0129008623a80a2803728f452881ff1209005e32c87f880231334129400d8a2a1912005c0cd054e09145b9400981f603bc080400789f61cd2001c007001a001c001897f001224040548169009a2292004ca8302a2001c45280b5016629f41188a4e800f001c480800312fe005c14140079506001c5408009061e0c7c0488a7c80130024003800b14f6004449c8141017e26e40a888a50042001c5408041126a000c4bf801b0102008a00dc1b3003604a40234023805a32f464e4021817e107a008c0071502000c4bf804106b62f4c04888a5065a0cd4680805480170024003800312fe002c4f88939197200fa005c35f194a1abc4528bbd1372002c1938090801729f423e8007000625fc0208935020e34040114009800e2a040108a7b008224d40058011000625fc01589f102ba26e4141816514ee2b8c0348009184e08ea015c031004229ec0038a81008224d40058011000625fc613823b02d2006c16389008043002c001897f008224d40038a8100420044680833d14fa0c7c1a188a5020e0f2c0a0861901ce26e2010c041000e00446808343064a0bac0018ae702b600ac50d826105062a0c06d808b075615f409c4011800e2a04001897f008224d406985c3063e0c8c18a802f14fa2a141aa8a7a8017001c540800312fe010449a80d3020e00f41c98a83072a29ec00880ed0b22002c63d8c65009229f2005c00312fe010449a80d3020e004407685950c42001c540839514f62a0c1c98059079a140c00589f10042298468181c30372293c51b849303d900860108a85038a1ca45274021800625fc19588631202005e0b480308023001c540800312fe0e5453d8393008200ac680400b82ea001c540800312fe0e5453d8a83050605740b2835f137229dc0108b44801306dc0de8a3712ca2892003ca83001605040058009000e014453e800312fe010449a80d3020e00b44f88283196a2d14034835f01da29ec2c88437036e06f451b8be71449002e001897f1372002c0ae89f0801726e4004800700a229f4095800312fe010449a80d3020e00f40b4890118ba2ef459082c7114a0d7c0348a61016a29ec0e188288013001c0288a7d000625fc020893501a6041c01e80090256002c4dc816902d6240453b8b21058e085c0348a61146e183405d82750af603b4078830f00221642005c1410013001c0288a7d00060a0c001897f008224d44f880b903f2034c083803d01da16442c681650b8e168c53b817b0422085c0348a37036e34941b58220800f014453e800312fe00244f8828302ba05944dc8a8314ee2b8c0348017009601bc56c83a114f6002c027800312fe27c4541816514ee05744dc8283168a11fc003400b838a070c01d8a84800f0e8453d89f1000625fc0208935020e00b421b85910b32001c00582e70739013e05e806f15c601a44f88a7d000625fc0208935020e00b401e81f9013600840d38437150a16442cc82630016001a025c00312fe27c4141815d13722c442418b56802f000c4bf800913e2059453b828302ba26e457180691506014453e80b9008224d40698107005a00f4117830d07260e845ab8a7b03f2085c18981a7146e2a1400b803b84c62982004c12b00a229f4001897f008224d4083802d007a05040a889b9114a05a40b580b51506240453b8bed16420b1c53d806914c2) (ReplayFast.packedGroup 6 0x1e4c45687d68057005c0018011003a11fc162803500920154028802b0342017420e8cd50856014c04c87dd0faa23840cb804280a700d410385b90b7e15c42b686030cc6082c02940518f261e54028405588f201543eb402b843e000c008847f058a068402e841d19aa10ac244802b0132221c47087d4805711fc015405d8c82191c324856d0c0615c406380538fba0e443e64049802e000c008847908fe0b140fc80350fa620443cd8099009216ec10e8b010a350126215880f197623840c9807b1735010e0fc822d006a11a403e806912de0da406985ff16fd007600b855d0005005e573847f002e00740fc83e9004700d402e8023005a234c30285c080470ee45a2899f0cca02f200bc017006a007402e81f9016a09a4034821f0a363444048828f14de1c9a00bc01d03f2010c23f8035016a005c134802300d211a4263896f186201f2021c23d003a07e415d8cd7077211fc1f48cd90086267a00ec03503f2004400e8439047a0af4155812f026e014c033807d01ca0db4011401d83f211fc147804909c6018c3e9809911fa028c0528b4500de007407d80ec80c707e45de88fd01321f4a024c1f908fe00d40248bbd164a19940348caf002a25ba024c1f908fe0124031801500f9018e23f803503f202dc0318469164e0ae427c85cd02ba05843ed879304f61dd2031c7dd15aa20c2024c28f006a05fc4f682270de6190c575404581560052017c2d1005d00d63f4882d00921ee44038131006a00ec022404980921d6441684d1090220bc06e8806809320b440380490fb210cc0ee881d01be1ce2024c807105a2c9c3468ba908fe20ba022c2b90f021ce42358cd3103900d60988035056608dc22e845b053e178c670402d857e010a006c0490a71001e23f807100e6079c04680750a3e274c23f8071001a001c00a83b0801b1204050847919d22c740f88c7112ce003445c8202801b1e7448e87a0800f079c04680750a3e274c23f807108f202842818481001a001c15281f118e2130445d8063099e259c02683bb038e00b449e81ad063a021c022879d0f4210b43b8408782f20f52003c1e7011a01d423c80a108fe00344e980710902257c185814703ea2fcc06880070312093433e40078fa21f643d680070fb901d60508481028e07d45dc8bf1148e03ba039c9ef11fe059c53a407197a601cc06081f4809b23cc665824d099d012603c81ae807b209c41287d7084e1f9a001c00309ee3432001c003090211fc0438bbd00e9001e04487411a761d32001c03d09ee2e441d2889909b6001c024847f090211e4001804d00e21d2c3b4876b0ec21d8c3b38467085a0da4065848a80e32e44026803d09ee0e9444c84db009211fc4bb880b0fba08243dd404d800e000c01e84f717220e9444c8005098a012423f848108d201c4068804d01d61ec427c87ac80e311a43a582b317061d0c3a280cb0cf500f627b8b91074a226426d8005000e012423f848108e6000c01e8093056601c43a340938f861efc3e084330f8d01c60f082b30f0e1e3426f878a807b1db43e4883910860264061400797220eb41d28b5500920e4c23f848108e6140c157803d105a001c262800509b6033429f807102a61a1425e867b0c6a1a042e582c303c620b405d814902b217742ec808101261624305816113fe282c49389e301aa0dbc4038a0f05be096a05dc12303c60d9c5778bf307f20fd404b865b03e601a408b81870f021ee42e284d880e324dc5488153029205640a789f9138222a419e873b1759001e14b8006807b00f45638070807b2e441d683a508fe12042398071019e2fcc01e81490a6900f60a7803d0fa501c6157804908fe1204239806900e2078c16080bb0fc6205c23487d309f2200205dc2af01761174234880b1a2e1eec05b82370dbd02ee05d880b0fba1eec104875c817702ec3e880d70a822c7c33d86350a1a1eb205dc0bb0f621dec07587528177139405b4071804601f407289bf12dd01265c88049074a11cc23c868b017621f2024c071055205040788b9108fe120403882a9168a0122078c4f700e20a94260847f09020aa45268b79173211cc23c85270a560edc195844b01e203d60a381f480e311fc240800100e2183c5c940f18a4e0edc5a6826d144503be23c847f09fe0dfa03bc8b900ee1d2203fc07f101903b64db89ed02ba25ea074c7dd16be202a073c46f082d01262948c3f0091038e4e8816b133903865f285d10511037e0cb801481b71cdc3bf82b7104d03364228765106e20fc06687c481af18b4343833a8123159c00b83c30121010653a8153008101ee09b807a815708f467480ab1a51010e332804281a72c0c2b68d23158503460b8877a813f34d404f40cd88d60822065c63506722b0c1f084af053607ba063c09915e902d624280b4818b2c0c2b6833a81870b340988907168a270205ec13d027e07d2039c07303e901c65cc807101462b7c29480bb96a22d245a740b99282205a05bc7ed0c861fa43a780130f9902ce28b8296816319644d286971842313a008c4f715ce02c405c80b3002213dc05b872709fe12fc05d82af09ce02f4559855b15220a9c5c2899902ca05bc5078c3b122902f625f84e709fe15442a98a8f054e2e144cb816502de283461d8912817713f427b84ff09c212dc05d82bd0f461e943cf876f14721a0c340863d0c76))) (q (q (ReplayFast.packedGroup 6 0x2e6c1bb812f100213443998af307bd018601d881880bf1f343f087770e5a026c3a7405b80f62ed4250404d999622340e188f304e6051c0a2817d08ca013426781e901c1013e2288b968057000c01a401f98ce000c647802b000e1aec00f80970455007e015801f068900ae0968232803f04b464540139952007c0098141173605ca00fc0c9003d004e00183e90026053465484e9008a054c0a08151182206640f2873f0e561cbc5af8730803f000c00f802d15be016c0158671009d016e307804f82a61bb2024c141006a0062016c003005a004c00b87e31a2a000c00983790c0d00b6001801b000600b4009804f002e028417280a5009201d2027c02d057a000c009801f05320abc02d864300be013c030814902ae05644d48925112a044c06a8081190e16142c0858f0b362f7c09983bf09961ffa027c2af0a7e19ec31a83f30006052402789d10046271a027c00302b2055c0af8063009e008c48c406387e6000c12b88ab175a0efc1c380170f9e2b0c3f8405f941a05244e5851d02ba265c00b887e80b71ff441a880b01560df450681491056272c33f86150731012643f83b90941011e1ee880a803f000c00b801e805b000c00983ea803f000c00f801307e22b644b88047176a048404f84a0803f2df41f48971003e2b644ee8027839e09ca00fc045000600b428785150a3e148c4ac83e900f22b644b8805f003e09cc04880a2803f00b41f48047003e140c09a82a31622130c4b382ed0706008c02481ad004e016c202819b0109011e22a8b11010d0116022803b8006004a00ac37b0329000e0238003007600543f082931019011e023803b011600ec023880d002a1f84268853c808f120400a803b008e17bc400806900cd011e023803b0ea600542348ba70ef600ec3f0880100c60da4033c47f0fa1018e00a83910d06194404b82c108d2123c10e81f4808f1ec401dc015007601c433d8abb00c6011c0d587bc808f018c033847f0f5900ee01d80030906011a038c063002a0e443d74067802a018c2348347008e13e400187ae80c70054098835906da02243f784810e9d005603380150e7a018c41a87a50a9e1a34562880b04721eec03188350fda1a74333812f17361e0a033c063105620d200ac80b0fda018c41a802f0f760afc033823d00c620d401780150f75018e40587ed00061eec0988b9f0c5a2c7c24087bb101604c443b875c80a3164c0384047808e1f343ef8b6b09de1e4a023c469160e13e43f7403b8006011c0318359025e2e6c01d40478006011a01dc0030076011e451812f06b20db43f7403b92760394695893b00c603945d48099099500e6016800b00a900c65b78823007a00c458e8841170e1e12018c09517821cfa005c00b0daa011c0d5868d018a0abc02882b080171ef401d873f001600c41578a06806304c40188038808f01cc5cc8047173501ce36a879109de2dac3d74055805a203440580730f620154021880480e700b440683cf0d1a15b4057877b10162e6c039873108de30643f040af9016173c3d88a390e620afc028405585a208142e78b090e621dec34680551a3902b6587882681571ff41df87ec814304dc44e406580ca105204cc7410eba0adc391409380022272048c93b0035008615980d08033006422a80911276006c010409181c62a52010c0bf0041023625d80d880fb158c469407380e601f2043c3eb00f501f615f807c80f701ec22b407d805203d202fc05f12f227aa03ac3ef00ea01ee1c2838e80eb0fbc22b4073800624ea02fc1150216044402f4071952a05b448c406f973e1fb2034c4691a3619742b680d308c5019e15284f30555000e2428002806b33c401a404b809600d2027c04f00690086010803480cb1df401a4063890a070202ec25500690156327803480a734fc01a405199e600d2024cb390069010e2388034807b111c01a4033888a00d2016c561006900ae24d80348053125c01a4023892a00d200ec4910069006e23b8034802f11d401a401388e600d2008c44f0069003622680348017089401a400986e600d2003c49f0069000e24080030eba11fc001803508d21d4c3a684f90e9d000e00181f9045a002c67480148007001c0fc802d006a002410f8731000607e400689a50a36001c0098b8d0021004e01a821f03f2146c2ac847f03f200d45de8b250e5602645e8400d8282001e003800b8aae000a003c47f006a002410f800303f2001c28d89a50e621cac2348013094a134c6118d11055e062a003c00d00160afc0038b84801b002c00480030ace02cc006801701ea0aa200bc035043e07e428d89a50e622d54221801188fe1c9469d872a801b0abc01a80030ace140c10f81f900220afc28d89a50d2a1a64398853311be031433d85ff0c66197431a80290e560f94397800d06fa194c097845f171a31043938725098a13d2006c035134a11a4058400b83f2002c0068479036100361218b928017002c006801a801707e4005800d8aaa000a005c00d08a9002600185570006002c004855500c9002600581f9001209c4006c47f1689002623f80af014612ec0378008801707e400580bf02a612aa005c1410066054c005400388fe11e401580030fa620443cd80ad0fe5000e0fc8017003a11e4001802b001a11fc1628035008600f43cb879f0602008c1488726807b22b401e87f68087) (ReplayFast.packedGroup 5 0x1cba008c00701d21ff2006c04500be1fb2003c049000e007400f8045001a00445c7401f8006012400e8001005a002c00f803100c205dc33d4007803a134400340158c861534346856d0a7e14ec010845b0f6200543d7400f805e1eea000c017004a0002004c00f0092000c00e803d00122dbc008c67b0c6a001c16f801700cd003e0018033007a10ac008800f006e20843dd87ed09aa19a43d24037800600cc01e803716de19ec55d80430a9900de40d89d90fc900460018055100a1d4c1a88798801f000c0078521002200f411e84e9057a09940a28bce801f000c019803d085601340078045006e14c44108783104e02b43dd84d709d61a3411b8c290fd900de0018045007200dc587868d0ada03145b780210f6900de40d877f0f6e00dc3ab400f8076003c228853b0cf62aec587881b0efe20f439b404d8006015440588030ef61d4c23582cf0f62011441e87308077208439e8783081602b200bc003002d006601d8018806300ec018404b8076029a024c03b1019010e01d8b34806b00ec02b402d8076158a015c03b05c5009e01d83e6804b00ec1f6401f80761ef200ec03b1069003601d873e801300ec411400780761fba000c00102820024054803b0002054c0a6814102a2002400c891f058e15ba000c03b0012000c000807b00e20062000c013000217040048007150605240418026800f00ec000802b0012001c001803d00860b8401d82c500060114025804701b601fc33f84eb0c562224007804e800f000c00380cf133d002601d80010056000c00980090b82305c00380cf0036003425082e3012600b2006cc710b8100260018ac702a2001c0298345001a0bfc0128b72800300ac00e8009183e00041a0801f16aa31c40ad401f8076000c004833304f2307c01a807a801300ac00e8003001209e400f81910076000c01a8064803f109402e82ee803b00ec001801d00920074001800904f2267a00ec01f0056000c080811f003a14ba00fcb7d0076307c015833304f2016c281806307a6007c082804d005a0c22015c03b0ac6004c1f6806900560164028806b111634cc2e0808d17250166015806900060164038c01b168900ae01d80690ac60fb4015841480d300ec1f6802b02820142015c03b0055016601d856307da274403e8a1302be24645e9801300b2170441d834480a300ec2b1801906e201444e8400b8076002a033c03b0fbd018e0a981c880c300ec3af401395ce000c281881500c6018401680170025018603088010f661fcc150879a80c720543f18061102e018c03480450172019a034c3b100cf132c400406380c620041bd8b950f65018e27d80450872)) (q (ReplayFast.packedGroup 3 0xe04007401180160014000802d001a13ec29680f30ba6003e5728043004a0064698814108ad002e007800b0f61003e007800b000e0b4414e877a801f202c005c003000e003c00580770029003e0078006801b001c008800d0ffa1fb440584ed07ee120c3ee400d802200340018001007200b2008c0030002008c00680770056005c0138013002200fc04e805a8023000c00b800d00ee000401680090022009c0158a9314a20714545801312e226c41a18141114e010404789bc8023000c0148000801b005c001801b009601140068011000e00743e88abf0f9d00762688007003a1fc4398804701cd007655f8b0708de) (q (ReplayFast.packedGroup 2 0x1402280070a9a1a341e88b27018a04bc39682b717361dda005c009000a001c405867f0c56002c3c18b9b025e01ba005c0070f4a002440586670fd90026001801b0069001600b800b000a0004016800d001e004400488b08023003c000802d00120042007c00b000200b400684fb0a460a2c012806d076a) (ReplayFast.packedGroup 1 0x18001005a001400480550096000c0038009000200b402a875300160014022873108de1dec02384d305aa1e62004c00b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17782 : (runProg 6 (evenMask 217) (s17782,get4 s17782 0) p17782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h91 h96 h102 h110 h112 h119
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u102 (R u78 Z2383 78) 102) 110)
  have u106 := (R u110 (R u102 (R u78 Z2392 78) 102) 110)
  have u126 := (R u110 (R u102 (R u78 Z2394 78) 102) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u119 (R u117 Z2737 117) 119)
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u125 := (R u119 (R u117 Z2743 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17782 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1137,Z7469,Z1137,Z1137⟩,(R u57 (R u53 Z2525 53) 57),Z3684⟩,⟨⟨(R u1 Z180 1),(R Z6730 u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1398,(R Z7762 u64 64),Z1398,Z1398⟩,(R u119 (R u117 Z2847 117) 119),Z3876⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z7000 u64 64),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,Z1782,(R u121 Z3039 121),Z4604⟩,⟨⟨(R u65 Z840 65),Z7259,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2125 121),Z3372,(R (R Z5348 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5641 u32 32) u96 96) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1207 u32 32),(R Z7521 u64 64),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u119 Z2645 119),Z3732⟩,⟨⟨Z330,(R Z6838 u64 64),Z330,Z330⟩,⟨Z1473,(R Z7824 u47 47),Z1473,Z1473⟩,(R u57 Z2914 57),Z4212⟩,⟨⟨(R u68 Z581 68),(R Z7050 u47 47),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u4 Z1837 4),Z3096,(R Z4732 u126 126)⟩,⟨⟨Z935,Z7295,Z935,Z935⟩,Z2220,Z3467,(R (R (R Z5439 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5830 u109 109) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1271 121),(R Z7615 u47 47),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2692,Z3786⟩,⟨⟨(R u68 Z366 68),Z6908,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u78 Z1543 78),(R u121 Z2944 121),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z7173,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,(R u110 (R u102 Z1965 102) 110),(R (R Z3182 u46 46) u64 64),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R u4 Z986 4),(R Z7369 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2245,Z3543,(R Z5547 u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6493,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1330,(R Z7696 u64 64),Z1330,Z1330⟩,(R u53 Z2732 53),Z3830⟩,⟨⟨(R u65 Z427 65),Z6938,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2999,(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨(R u15 Z708 15),(R Z7201 u64 64),(R u15 Z708 15),(R u15 Z708 15)⟩,(R u119 Z2022 119),Z3295,(R Z5266 u126 126)⟩,⟨⟨(R u53 Z1038 53),Z7425,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2319 u46 46) u47 47),Z3595,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1155 u55 55),(R Z7476 u47 47),(R Z1155 u55 55),(R Z1155 u55 55)⟩,Z2582,Z3692⟩,⟨⟨(R u65 Z202 65),Z6758,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1420 u32 32),(R Z7781 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2878,Z3880⟩,⟨⟨(R u4 Z551 4),(R Z7013 u47 47),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1813,(R Z3074 u64 64),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨Z882,(R Z7269 u47 47),Z882,Z882⟩,Z2145,Z3380,(R Z5376 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5646 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1224,(R Z7577 u64 64),Z1224,Z1224⟩,(R Z2663 u113 113),Z3738⟩,⟨⟨(R u4 Z335 4),(R Z6855 u64 64),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1497 u85 85) u125 125),(R Z7832 u64 64),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,(R u57 Z2920 57),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u68 Z589 68),Z7087,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u68 Z1853 68),Z3100,(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R Z964 u91 91),(R Z7304 u47 47),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2225,Z3491,(R (R Z5490 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5871 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1291,(R (R Z7631 u47 47) u64 64),Z1291,Z1291⟩,Z2704,Z3792⟩,⟨⟨(R u68 Z377 68),(R Z6914 u47 47),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u15 Z1565 15),(R u57 Z2948 57),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z7182,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,Z1984,(R (R Z3233 u55 55) u64 64),(R (R (R Z5209 u32 32) u91 91) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z7387 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2266,Z3550,(R Z5582 u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6541,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1338,(R Z7717 u64 64),Z1338,Z1338⟩,(R u53 Z2755 53),Z3837⟩,⟨⟨Z440,(R Z6945 u64 64),Z440,Z440⟩,(R u1 Z1663 1),(R u57 Z3003 57),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨(R u15 Z716 15),Z7221,(R u15 Z716 15),(R u15 Z716 15)⟩,Z2038,Z3317,(R Z5301 u126 126)⟩,⟨⟨Z1090,Z7435,Z1090,Z1090⟩,(R (R (R Z2449 u79 79) u109 109) u112 112),Z3620,(R (R (R Z5613 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1163,(R Z7486 u47 47),Z1163,Z1163⟩,(R (R Z2607 u113 113) u118 118),Z3719⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z6781,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z7790 u64 64),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u119 Z2891 119),Z3884⟩,⟨⟨(R u4 Z560 4),(R Z7026 u64 64),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u4 Z1822 4),Z3086,(R Z4656 u112 112)⟩,⟨⟨Z897,(R Z7277 u64 64),Z897,Z897⟩,(R Z2162 u46 46),Z3417,(R (R (R Z5418 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5650 u32 32) u96 96) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1233 u96 96),Z7586,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2670,Z3758⟩,⟨⟨(R u4 Z345 4),(R (R Z6882 u47 47) u64 64),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1505,(R Z7842 u64 64),Z1505,Z1505⟩,(R u57 Z2927 57),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R u15 Z615 15),(R Z7117 u64 64),(R u15 Z615 15),(R u15 Z615 15)⟩,(R u68 Z1860 68),Z3104,(R (R (R Z5119 u32 32) u96 96) u109 109)⟩,⟨⟨(R Z969 u91 91),Z7334,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2236,Z3500,(R (R (R Z5513 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z6193,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1305,(R Z7657 u47 47),Z1305,Z1305⟩,Z2715,Z3799⟩,⟨⟨Z387,Z6923,Z387,Z387⟩,(R u15 Z1569 15),(R u57 Z2952 57),(R (R (R Z4440 u32 32) u96 96) u109 109)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z7189,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,(R (R Z2003 u47 47) u55 55),Z3243,(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7396 u47 47) u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z2289 u106 106) u112 112),Z3582,(R (R (R Z5600 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6561,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1346,(R (R Z7731 u47 47) u64 64),Z1346,Z1346⟩,(R u119 (R u117 Z2833 117) 119),Z3859⟩,⟨⟨(R Z466 u14 14),(R Z6970 u64 64),(R Z466 u14 14),(R Z466 u14 14)⟩,Z1712,(R u57 Z3013 57),(R (R Z4560 u106 106) u109 109)⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z7235 u47 47),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,(R u102 Z2060 102),Z3339,(R Z5322 u91 91)⟩,⟨⟨(R (R Z1124 u85 85) u118 118),(R Z7452 u64 64),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,(R (R Z2453 u79 79) u109 109),Z3637,(R (R (R Z5617 u32 32) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u119 Z1174 119),Z7492,(R u119 Z1174 119),(R u119 Z1174 119)⟩,Z2613,Z3726⟩,⟨⟨(R u15 Z301 15),(R Z6803 u47 47),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1447,(R Z7802 u64 64),Z1447,Z1447⟩,(R u119 Z2895 119),(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u4 Z566 4),(R (R Z7035 u47 47) u64 64),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u4 Z1831 4),Z3092,Z4696⟩,⟨⟨Z911,(R Z7286 u64 64),Z911,Z911⟩,(R Z2212 u47 47),Z3427,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5748 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u57 Z1248 57),Z7597,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2680,Z3776⟩,⟨⟨(R u4 Z352 4),Z6902,(R u4 Z352 4),(R u4 Z352 4)⟩,(R (R Z1521 u14 14) u32 32),(R u121 Z2933 121),(R (R Z4340 u91 91) u109 109)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z7155 u47 47),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R u53 Z1885 53),(R u57 (R u53 Z3123 53) 57),(R (R Z5123 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),(R Z7361 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2240,Z3538,(R (R Z5517 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6409,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1316,(R Z7677 u64 64),Z1316,Z1316⟩,(R u53 Z2722 53),Z3823⟩,⟨⟨(R u65 Z415 65),(R Z6931 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u15 Z1573 15),(R u57 Z2956 57),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z7194,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,(R u119 Z2011 119),Z3247,(R (R Z5243 u32 32) u96 96)⟩,⟨⟨(R u68 Z1015 68),Z7412,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2293 u112 112),Z3589,(R (R Z5604 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6716,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1363,(R Z7747 u64 64),Z1363,Z1363⟩,(R u119 (R u117 Z2843 117) 119),Z3868⟩,⟨⟨Z517,Z6983,Z517,Z517⟩,Z1736,(R u121 Z3027 121),(R Z4580 u106 106)⟩,⟨⟨(R u15 Z767 15),(R Z7245 u47 47),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u57 Z2086 57),Z3353,(R (R Z5343 u32 32) u96 96)⟩,⟨⟨Z1129,(R Z7460 u64 64),Z1129,Z1129⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3644,(R (R Z5621 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1146,(R Z7471 u47 47),Z1146,Z1146⟩,Z2560,Z3686⟩,⟨⟨(R u1 Z181 1),Z6733,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1404,(R (R Z7767 u47 47) u64 64),Z1404,Z1404⟩,(R u119 (R u117 Z2848 117) 119),Z3877⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z7003,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,Z1787,Z3052,Z4608⟩,⟨⟨(R u65 Z845 65),(R Z7262 u47 47),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2131 u106 106) u109 109),Z3373,(R (R (R Z5350 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5642 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1208 u32 32),(R Z7528 u47 47),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u119 Z2646 119),Z3733⟩,⟨⟨(R Z332 u79 79),(R Z6845 u47 47),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1485,(R Z7826 u64 64),Z1485,Z1485⟩,(R u57 Z2916 57),(R Z4228 u112 112)⟩,⟨⟨(R u68 Z583 68),Z7071,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u4 Z1838 4),Z3097,(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z938,Z7298,Z938,Z938⟩,Z2221,Z3470,(R (R (R Z5440 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5833 u109 109) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1279 121),(R Z7620 u47 47),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2693,Z3787⟩,⟨⟨(R u68 Z367 68),Z6909,(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R Z1548 u96 96) u126 126),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u78 Z683 78),Z7176,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u110 (R u102 Z1968 102) 110),(R Z3183 u46 46),Z5197⟩,⟨⟨(R u4 Z987 4),(R Z7376 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2248,Z3546,(R Z5562 u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6501,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1335,Z7699,Z1335,Z1335⟩,(R u53 Z2735 53),Z3832⟩,⟨⟨(R u65 Z428 65),Z6940,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1603 u79 79) u96 96),(R u57 Z3000 57),(R (R (R Z4463 u32 32) u96 96) u126 126)⟩,⟨⟨(R u15 Z710 15),(R Z7212 u47 47),(R u15 Z710 15),(R u15 Z710 15)⟩,(R u119 Z2023 119),(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R Z5290 u109 109) u126 126)⟩,⟨⟨Z1076,Z7428,Z1076,Z1076⟩,(R Z2320 u46 46),Z3596,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1160,(R Z7478 u64 64),Z1160,Z1160⟩,Z2585,Z3696⟩,⟨⟨(R u65 Z212 65),(R Z6761 u47 47),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1435,(R Z7784 u47 47),Z1435,Z1435⟩,(R (R Z2880 u55 55) u64 64),Z3881⟩,⟨⟨(R u4 Z554 4),(R Z7015 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1814,(R Z3075 u64 64),(R Z4632 u109 109)⟩,⟨⟨Z885,(R Z7271 u64 64),Z885,Z885⟩,Z2151,Z3412,(R Z5393 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5647 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1229 u96 96),Z7579,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2666,Z3739⟩,⟨⟨(R u4 Z339 4),(R Z6871 u47 47),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1498 u85 85) u125 125),(R Z7834 u47 47),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,(R u57 Z2921 57),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u68 Z590 68),(R Z7094 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u68 Z1854 68),Z3101,(R (R Z5116 u32 32) u96 96)⟩,⟨⟨Z966,Z7305,Z966,Z966⟩,Z2226,Z3493,(R Z5500 u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z5989,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1299,(R Z7642 u64 64),Z1299,Z1299⟩,Z2707,Z3793⟩,⟨⟨(R u68 Z378 68),(R Z6916 u64 64),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1566,(R u57 Z2949 57),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨(R u78 Z689 78),(R Z7185 u47 47),(R u78 Z689 78),(R u78 Z689 78)⟩,(R (R Z1998 u47 47) u55 55),(R (R Z3234 u47 47) u64 64),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),(R Z7389 u47 47),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2267,Z3566,Z5583⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6545,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1339,(R Z7720 u47 47),Z1339,Z1339⟩,(R u53 Z2758 53),Z3839⟩,⟨⟨(R Z461 u14 14),(R Z6956 u47 47),(R Z461 u14 14),(R Z461 u14 14)⟩,(R u65 Z1689 65),(R u57 Z3010 57),Z4536⟩,⟨⟨(R u15 Z717 15),(R Z7224 u47 47),(R u15 Z717 15),(R u15 Z717 15)⟩,Z2047,Z3319,(R Z5305 u126 126)⟩,⟨⟨Z1093,(R Z7441 u47 47),Z1093,Z1093⟩,(R (R (R Z2450 u79 79) u109 109) u112 112),Z3632,(R (R (R Z5614 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u119 Z1164 119),(R (R Z7487 u47 47) u64 64),(R u119 Z1164 119),(R u119 Z1164 119)⟩,(R (R Z2608 u113 113) u118 118),Z3721⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z6787,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R Z1444 u91 91),(R Z7794 u47 47),(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u119 Z2892 119),Z3885⟩,⟨⟨(R u4 Z561 4),(R Z7028 u47 47),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u4 Z1825 4),Z3087,(R Z4672 u112 112)⟩,⟨⟨Z899,(R Z7280 u47 47),Z899,Z899⟩,Z2189,Z3418,(R (R (R Z5432 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5651 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1234 u96 96),(R Z7587 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2671,Z3759⟩,⟨⟨(R u4 Z346 4),(R Z6898 u47 47),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1507,(R (R Z7847 u47 47) u64 64),Z1507,Z1507⟩,(R u57 Z2928 57),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨(R Z624 u14 14),(R Z7127 u64 64),(R Z624 u14 14),(R Z624 u14 14)⟩,(R u68 Z1862 68),(R u57 (R u53 Z3110 53) 57),(R (R (R Z5120 u32 32) u96 96) u112 112)⟩,⟨⟨Z970,(R Z7340 u47 47),Z970,Z970⟩,Z2237,Z3503,(R (R (R Z5514 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6253,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1310,(R Z7659 u64 64),Z1310,Z1310⟩,Z2716,Z3800⟩,⟨⟨(R u1 Z389 1),Z6924,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u15 Z1570 15),(R u57 Z2953 57),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z7190,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,Z2008,Z3244,(R (R (R Z5239 u32 32) u96 96) u109 109)⟩,⟨⟨(R u68 Z1010 68),(R Z7397 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R Z2290 u106 106) u112 112),Z3583,(R (R (R Z5601 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6565 u64 64),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1347,(R Z7732 u64 64),Z1347,Z1347⟩,(R u119 (R u117 Z2834 117) 119),Z3860⟩,⟨⟨(R u78 Z472 78),Z6973,(R u78 Z472 78),(R u78 Z472 78)⟩,Z1726,(R u57 Z3014 57),(R Z4566 u106 106)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z7237 u64 64),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,(R u102 Z2068 102),Z3341,(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R (R Z1125 u85 85) u118 118),Z7455,(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,Z2472,Z3639,(R (R (R Z5618 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5638 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u119 Z1175 119),(R Z7500 u64 64),(R u119 Z1175 119),(R u119 Z1175 119)⟩,Z2623,Z3727⟩,⟨⟨Z317,Z6823,Z317,Z317⟩,⟨Z1455,(R (R Z7816 u47 47) u64 64),Z1455,Z1455⟩,Z2903,(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R u68 Z574 68),(R Z7036 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u4 Z1833 4),Z3093,(R Z4703 u126 126)⟩,⟨⟨Z913,(R Z7290 u47 47),Z913,Z913⟩,(R Z2215 u47 47),Z3441,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5785 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1254 57),Z7599,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2681,Z3778⟩,⟨⟨(R u4 Z353 4),Z6904,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1531,(R u121 Z2934 121),(R Z4346 u91 91)⟩,⟨⟨(R u78 Z679 78),(R Z7160 u47 47),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u53 Z1888 53),(R (R Z3179 u46 46) u64 64),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨(R u4 Z980 4),Z7364,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2241,Z3539,(R (R (R Z5519 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6453,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1317,(R Z7681 u64 64),Z1317,Z1317⟩,(R u53 Z2724 53),Z3826⟩,⟨⟨(R u65 Z421 65),Z6934,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1594,(R u121 Z2974 121),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R u78 Z699 78),Z7196,(R u78 Z699 78),(R u78 Z699 78)⟩,Z2012,Z3256,(R (R Z5244 u32 32) u96 96)⟩,⟨⟨(R u68 Z1016 68),Z7414,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R Z2294 u106 106) u112 112),Z3591,(R (R Z5605 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6719,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1364,(R Z7753 u64 64),Z1364,Z1364⟩,(R u119 (R u117 Z2844 117) 119),Z3873⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z6989 u47 47),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u102 Z1744 102),(R u121 Z3028 121),(R (R Z4584 u106 106) u126 126)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z7247 u64 64),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R u57 Z2089 57),Z3355,(R (R (R Z5344 u32 32) u96 96) u109 109)⟩,⟨⟨Z1132,(R Z7465 u47 47),Z1132,Z1132⟩,(R u57 (R u53 Z2512 53) 57),Z3649,(R (R Z5622 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1153 u55 55),(R Z7473 u64 64),(R Z1153 u55 55),(R Z1153 u55 55)⟩,Z2576,Z3690⟩,⟨⟨(R u1 Z182 1),Z6734,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1415 u32 32),(R Z7768 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2859,Z3878⟩,⟨⟨Z546,(R Z7006 u47 47),Z546,Z546⟩,Z1789,Z3072,Z4612⟩,⟨⟨(R (R Z859 u85 85) u113 113),Z7263,(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,Z2138,Z3375,(R (R Z5351 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5643 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1212,(R Z7530 u64 64),Z1212,Z1212⟩,Z2649,Z3735⟩,⟨⟨(R Z333 u79 79),(R Z6847 u64 64),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R Z1495 u85 85) u125 125),(R Z7830 u47 47),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,(R u57 Z2917 57),Z4240⟩,⟨⟨(R u68 Z586 68),(R Z7079 u47 47),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u68 Z1848 68),Z3098,(R (R Z5075 u32 32) u96 96)⟩,⟨⟨Z940,Z7299,Z940,Z940⟩,Z2222,Z3471,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5839 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1280 121),(R Z7624 u47 47),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2697,Z3789⟩,⟨⟨(R u68 Z371 68),Z6910,(R u68 Z371 68),(R u68 Z371 68)⟩,Z1553,Z2946,Z4398⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z7179,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,(R (R u102 (R Z1973 u101 101) 102) u118 118),Z3211,(R Z5200 u109 109)⟩,⟨⟨(R u4 Z989 4),(R Z7382 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2254,Z3547,(R Z5568 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6533,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1336,(R Z7702 u47 47),Z1336,Z1336⟩,(R (R u53 Z2736 53) u55 55),Z3833⟩,⟨⟨(R u65 Z430 65),(R Z6943 u47 47),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1604 u79 79) u91 91) u96 96),(R u57 Z3001 57),(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨(R u15 Z711 15),Z7216,(R u15 Z711 15),(R u15 Z711 15)⟩,(R Z2025 u101 101),(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z5294 u112 112)⟩,⟨⟨Z1087,(R Z7431 u47 47),Z1087,Z1087⟩,Z2444,Z3601,(R (R (R Z5611 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1161,(R Z7480 u47 47),Z1161,Z1161⟩,Z2601,Z3710⟩,⟨⟨Z228,Z6762,Z228,Z228⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7786 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R (R Z2881 u55 55) u64 64),Z3882⟩,⟨⟨(R u4 Z555 4),(R Z7021 u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1815,(R Z3078 u64 64),(R (R Z4644 u109 109) u126 126)⟩,⟨⟨Z888,Z7272,Z888,Z888⟩,(R Z2157 u46 46),Z3413,Z5404⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5648 u32 32) u96 96) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1230 u96 96),Z7580,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2667,Z3741⟩,⟨⟨(R u4 Z340 4),(R Z6873 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z7840 u47 47),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,(R u57 Z2922 57),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u68 Z592 68),Z7096,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u68 Z1857 68),Z3102,(R (R (R Z5117 u32 32) u96 96) u106 106)⟩,⟨⟨(R Z967 u91 91),(R Z7306 u64 64),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2233,Z3495,(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z6061,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1300,(R Z7649 u47 47),Z1300,Z1300⟩,Z2709,Z3794⟩,⟨⟨(R u68 Z379 68),Z6917,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u15 Z1567 15),(R u57 Z2950 57),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z7186,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,(R (R Z2001 u47 47) u55 55),(R (R (R Z3235 u47 47) u55 55) u64 64),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),(R Z7391 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2268,Z3574,(R (R (R Z5598 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6549,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1340,(R Z7722 u64 64),Z1340,Z1340⟩,(R u53 Z2760 53),Z3854⟩,⟨⟨(R Z462 u14 14),(R Z6958 u64 64),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u65 Z1694 65),(R u57 Z3011 57),(R Z4547 u126 126)⟩,⟨⟨(R u15 Z719 15),(R Z7226 u64 64),(R u15 Z719 15),(R u15 Z719 15)⟩,(R Z2052 u38 38),Z3331,(R Z5308 u126 126)⟩,⟨⟨Z1098,(R Z7443 u64 64),Z1098,Z1098⟩,(R (R (R Z2451 u79 79) u109 109) u112 112),Z3633,(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u119 Z1165 119),(R Z7488 u64 64),(R u119 Z1165 119),(R u119 Z1165 119)⟩,(R (R Z2609 u113 113) u118 118),Z3722⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z6790 u47 47),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z7795 u47 47) u64 64),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u119 Z2893 119),(R (R Z4137 u32 32) u96 96)⟩,⟨⟨(R u4 Z563 4),(R Z7030 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u4 Z1827 4),Z3090,Z4680⟩,⟨⟨Z903,(R Z7282 u64 64),Z903,Z903⟩,Z2198,Z3420,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1239 57),Z7595,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2675,Z3762⟩,⟨⟨(R u4 Z347 4),(R Z6900 u64 64),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1509,(R Z7848 u64 64),Z1509,Z1509⟩,(R u57 Z2929 57),(R Z4328 u91 91)⟩,⟨⟨(R u78 Z631 78),(R Z7136 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u68 Z1863 68),(R u57 (R u53 Z3116 53) 57),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R u4 Z973 4),(R Z7342 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2238,Z3505,(R (R Z5515 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z6309,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1311,(R Z7666 u64 64),Z1311,Z1311⟩,Z2717,Z3801⟩,⟨⟨(R u1 Z392 1),Z6925,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1571,(R u57 Z2954 57),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z7191,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,(R u119 Z2009 119),(R u119 Z3245 119),(R (R (R Z5240 u32 32) u96 96) u112 112)⟩,⟨⟨(R u68 Z1012 68),(R Z7408 u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z2291 u106 106) u112 112),Z3585,(R (R Z5602 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z6567 u64 64),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1349,(R Z7738 u47 47),Z1349,Z1349⟩,(R u119 (R u117 Z2835 117) 119),Z3861⟩,⟨⟨(R Z490 u106 106),(R Z6979 u47 47),(R Z490 u106 106),(R Z490 u106 106)⟩,(R Z1734 u38 38),(R u57 Z3015 57),(R Z4572 u106 106)⟩,⟨⟨Z758,Z7239,Z758,Z758⟩,(R Z2081 u112 112),Z3351,(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R (R Z1126 u85 85) u118 118),(R Z7458 u47 47),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3641,(R (R Z5619 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5639 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,(R Z7509 u47 47),Z1182,Z1182⟩,(R Z2635 u55 55),Z3729⟩,⟨⟨(R Z328 u79 79),(R Z6826 u47 47),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1469,(R Z7820 u47 47),Z1469,Z1469⟩,Z2904,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u68 Z577 68),Z7038,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u4 Z1834 4),Z3094,(R Z4716 u126 126)⟩,⟨⟨Z914,(R (R Z7291 u47 47) u64 64),Z914,Z914⟩,Z2216,Z3462,(R (R (R Z5437 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5789 u109 109) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1268 121),(R Z7602 u47 47),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2689,Z3780⟩,⟨⟨(R u68 Z361 68),Z6905,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u78 Z1532 78),(R u121 Z2937 121),(R Z4352 u91 91)⟩,⟨⟨(R u78 Z680 78),(R Z7164 u47 47),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u110 (R u102 Z1961 102) 110),(R Z3180 u64 64),(R (R (R Z5125 u32 32) u96 96) u126 126)⟩,⟨⟨(R u4 Z982 4),(R Z7367 u47 47),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2242,Z3540,(R (R Z5520 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z6489 u64 64),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1328,(R (R Z7686 u47 47) u64 64),Z1328,Z1328⟩,(R u53 Z2725 53),Z3827⟩,⟨⟨(R u65 Z422 65),Z6935,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u121 Z2976 121),(R (R Z4456 u32 32) u96 96)⟩,⟨⟨(R u15 Z706 15),(R Z7199 u47 47),(R u15 Z706 15),(R u15 Z706 15)⟩,(R u119 Z2013 119),(R u119 Z3257 119),(R (R (R Z5245 u32 32) u96 96) u126 126)⟩,⟨⟨(R u53 Z1027 53),Z7416,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R Z2316 u46 46) u47 47),Z3593,(R (R (R Z5606 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨Z175,Z6725,Z175,Z175⟩,⟨Z1367,(R Z7758 u64 64),Z1367,Z1367⟩,(R u119 (R u117 Z2845 117) 119),Z3874⟩,⟨⟨(R Z541 u79 79),(R Z6991 u64 64),(R Z541 u79 79),(R Z541 u79 79)⟩,(R u102 Z1750 102),(R u121 Z3036 121),(R Z4588 u106 106)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z7254 u47 47),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,(R u57 Z2095 57),Z3357,(R (R (R Z5345 u32 32) u96 96) u112 112)⟩,⟨⟨Z1134,(R Z7467 u64 64),Z1134,Z1134⟩,(R u57 (R u53 Z2518 53) 57),Z3651,(R (R (R Z5623 u32 32) u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1154 u55 55),Z7474,(R Z1154 u55 55),(R Z1154 u55 55)⟩,Z2581,Z3691⟩,⟨⟨(R u1 Z186 1),Z6740,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1419 u32 32),(R Z7775 u64 64),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2871,Z3879⟩,⟨⟨(R u4 Z548 4),(R Z7008 u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1791,(R Z3073 u64 64),Z4620⟩,⟨⟨Z864,(R Z7264 u64 64),Z864,Z864⟩,Z2140,Z3376,Z5369⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5645 u32 32) u96 96) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1221,(R Z7575 u47 47),Z1221,Z1221⟩,(R u119 Z2658 119),Z3737⟩,⟨⟨Z334,(R Z6853 u47 47),Z334,Z334⟩,⟨(R Z1496 u125 125),(R (R Z7831 u47 47) u64 64),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u57 Z2918 57),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u68 Z587 68),(R Z7081 u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1851 68),Z3099,(R (R (R Z5089 u32 32) u91 91) u96 96)⟩,⟨⟨Z941,Z7301,Z941,Z941⟩,Z2224,Z3489,(R (R (R Z5442 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5855 u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1288,(R Z7626 u64 64),Z1288,Z1288⟩,Z2703,Z3791⟩,⟨⟨(R u68 Z372 68),Z6911,(R u68 Z372 68),(R u68 Z372 68)⟩,Z1564,(R u57 Z2947 57),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z7180,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,Z1977,(R (R (R Z3232 u47 47) u55 55) u64 64),Z5204⟩,⟨⟨(R u4 Z990 4),(R Z7385 u47 47),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2264,Z3548,Z5573⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6537,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1337,(R Z7715 u47 47),Z1337,Z1337⟩,(R u53 Z2754 53),Z3835⟩,⟨⟨(R u65 Z431 65),Z6944,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1605 u79 79) u91 91),(R u57 Z3002 57),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u15 Z713 15),Z7220,(R u15 Z713 15),(R u15 Z713 15)⟩,Z2030,(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R Z5296 u112 112) u126 126)⟩,⟨⟨Z1088,(R Z7433 u64 64),Z1088,Z1088⟩,(R (R Z2448 u109 109) u112 112),Z3613,(R (R (R Z5612 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u119 Z1162 119),(R Z7482 u64 64),(R u119 Z1162 119),(R u119 Z1162 119)⟩,Z2602,Z3718⟩,⟨⟨(R Z249 u14 14),(R Z6763 u64 64),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z7788 u47 47),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R (R Z2883 u55 55) u64 64),Z3883⟩,⟨⟨(R u4 Z557 4),(R Z7024 u47 47),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1818,Z3084,(R Z4648 u109 109)⟩,⟨⟨Z895,(R Z7275 u47 47),Z895,Z895⟩,(R Z2159 u46 46),Z3415,Z5414⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5649 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1232 u96 96),Z7582,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2668,Z3756⟩,⟨⟨(R u4 Z341 4),(R Z6877 u64 64),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1500,(R (R Z7841 u47 47) u64 64),Z1500,Z1500⟩,(R u57 Z2926 57),Z4290⟩,⟨⟨Z599,Z7098,Z599,Z599⟩,(R u68 Z1859 68),Z3103,(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R Z968 u91 91),(R Z7331 u64 64),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2234,Z3498,(R (R (R Z5511 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z6129,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1302,(R Z7651 u64 64),Z1302,Z1302⟩,Z2710,Z3797⟩,⟨⟨Z384,Z6920,Z384,Z384⟩,Z1568,(R u57 Z2951 57),(R (R (R Z4438 u32 32) u96 96) u109 109)⟩,⟨⟨(R u78 Z692 78),(R Z7187 u64 64),(R u78 Z692 78),(R u78 Z692 78)⟩,(R (R Z2002 u47 47) u55 55),(R (R Z3237 u47 47) u55 55),(R (R (R Z5237 u32 32) u96 96) u106 106)⟩,⟨⟨(R u68 Z1006 68),(R Z7395 u47 47),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2278,Z3577,(R (R Z5599 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6557 u47 47),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1343,(R Z7726 u64 64),Z1343,Z1343⟩,(R u53 Z2762 53),Z3858⟩,⟨⟨Z464,(R Z6968 u47 47),Z464,Z464⟩,(R u65 Z1700 65),(R u57 Z3012 57),(R Z4556 u106 106)⟩,⟨⟨(R u15 Z722 15),Z7229,(R u15 Z722 15),(R u15 Z722 15)⟩,(R Z2053 u38 38),Z3337,(R (R (R Z5314 u32 32) u91 91) u96 96)⟩,⟨⟨Z1114,(R Z7450 u47 47),Z1114,Z1114⟩,(R (R Z2452 u79 79) u112 112),Z3635,(R (R (R Z5616 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1172,Z7490,Z1172,Z1172⟩,(R (R Z2611 u113 113) u118 118),Z3725⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R Z6792 u64 64),(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R Z1446 u96 96),Z7801,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u119 Z2894 119),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u4 Z564 4),(R Z7034 u47 47),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u4 Z1828 4),Z3091,Z4692⟩,⟨⟨Z908,(R Z7284 u47 47),Z908,Z908⟩,(R Z2210 u47 47),Z3422,(R (R (R Z5434 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5734 u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1242 57),(R Z7596 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2677,Z3763⟩,⟨⟨(R u4 Z351 4),Z6901,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1518,(R (R Z7852 u47 47) u64 64),Z1518,Z1518⟩,(R u121 Z2930 121),(R (R Z4338 u91 91) u109 109)⟩,⟨⟨(R u78 Z633 78),(R Z7144 u64 64),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u68 Z1864 68),(R u57 (R u53 Z3122 53) 57),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨(R u4 Z976 4),(R Z7352 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2239,Z3534,(R (R Z5516 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z6361,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1313,(R Z7672 u64 64),Z1313,Z1313⟩,Z2718,Z3806⟩,⟨⟨(R u1 Z398 1),(R Z6929 u47 47),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u15 Z1572 15),(R u57 Z2955 57),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z7193,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,Z2010,(R u119 Z3246 119),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R u68 Z1013 68),(R Z7410 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2292 u106 106),Z3586,(R (R Z5603 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6715,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1358,(R Z7740 u64 64),Z1358,Z1358⟩,(R u119 (R u117 Z2836 117) 119),Z3866⟩,⟨⟨(R u15 Z512 15),(R Z6981 u64 64),(R u15 Z512 15),(R u15 Z512 15)⟩,(R Z1735 u38 38),(R u121 Z3026 121),(R Z4576 u106 106)⟩,⟨⟨(R u15 Z765 15),Z7242,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2083,Z3352,(R (R (R Z5342 u32 32) u96 96) u106 106)⟩,⟨⟨(R (R Z1127 u85 85) u118 118),Z7459,(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3642,(R (R Z5620 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5640 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1186,(R Z7511 u64 64),Z1186,Z1186⟩,(R Z2639 u55 55),Z3730⟩,⟨⟨(R Z329 u79 79),(R Z6828 u64 64),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1472,(R Z7822 u64 64),Z1472,Z1472⟩,(R Z2911 u118 118),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u68 Z580 68),Z7042,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u4 Z1836 4),Z3095,Z4720⟩,⟨⟨Z916,(R Z7292 u64 64),Z916,Z916⟩,Z2219,Z3465,(R (R (R Z5438 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5819 u109 109) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1270 121),(R Z7604 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2690,Z3784⟩,⟨⟨(R u68 Z365 68),Z6906,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u78 Z1534 78),(R u121 Z2938 121),(R (R Z4364 u91 91) u126 126)⟩,⟨⟨(R u78 Z681 78),(R (R Z7171 u47 47) u64 64),(R u78 Z681 78),(R u78 Z681 78)⟩,(R u102 Z1963 102),(R (R Z3181 u46 46) u64 64),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R u4 Z984 4),Z7368,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2243,Z3542,Z5538⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6491 u64 64),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1329,(R Z7687 u64 64),Z1329,Z1329⟩,(R u53 Z2731 53),Z3829⟩,⟨⟨(R u65 Z424 65),Z6937,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1601 u91 91) u96 96),(R u121 Z2981 121),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R u15 Z707 15),Z7200,(R u15 Z707 15),(R u15 Z707 15)⟩,Z2021,(R Z3260 u125 125),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),(R Z7422 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R Z2318 u46 46) u47 47),Z3594,(R (R Z5607 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6728 u47 47),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1394,(R Z7760 u47 47),Z1394,Z1394⟩,(R u119 (R u117 Z2846 117) 119),Z3875⟩,⟨⟨(R Z543 u91 91),(R Z6998 u47 47),(R Z543 u91 91),(R Z543 u91 91)⟩,(R Z1762 u106 106),(R u121 Z3037 121),(R Z4592 u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z7256 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2123 121),Z3359,(R (R Z5347 u32 32) u96 96)⟩,⟨⟨Z1135,Z7468,Z1135,Z1135⟩,(R u57 (R u53 Z2524 53) 57),Z3682,(R (R Z5624 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17782 ok17782)
