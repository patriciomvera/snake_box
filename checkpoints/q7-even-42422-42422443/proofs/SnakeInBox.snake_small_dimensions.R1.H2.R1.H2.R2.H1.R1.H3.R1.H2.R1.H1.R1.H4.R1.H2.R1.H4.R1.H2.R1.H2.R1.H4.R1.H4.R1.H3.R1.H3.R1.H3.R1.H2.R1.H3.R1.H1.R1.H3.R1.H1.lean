import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s30278 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 3825541157) (lf 819750793317302302) (lf 3825541157) (lf 3825541157)) (node (lf 516129) (lf 1135024762163740756) (lf 516129) (lf 516129)) (node (lf 15101288655) (lf 7969849200743446724620) (lf 15101288655) (lf 15101288655))) (node (node (lf 11476770955) (lf 3391803) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 1144039658134208542) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012103) (lf 9372081021903331885156) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288199) (lf 6789122476433113088020) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 139649654702126) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405666967695) (lf 1022435872735952918) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 8117423158830949711894) (lf 16980484301) (lf 16980484301))) (node (node (lf 4093812749) (lf 12214902838) (lf 4093812749) (lf 4093812749)) (node (lf 1126004372998078634) (lf 8043744288718243676218) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 119311441748119) (lf 1022435875822960708) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564565) (lf 8117423167627042734118) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1597579) (lf 3162391) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 837769590141796382) (lf 3154485291) (lf 3154485291)) (node (lf 13624713411) (lf 1144046255204073556) (lf 13624713411) (lf 13624713411)) (node (lf 6510321753) (lf 8117234003248553295886) (lf 6510321753) (lf 6510321753))) (node (node (lf 1171471) (lf 3293511) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 9371756731943835041836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 1022420478901846028) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 6936768486617095995412) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 819738705199775878) (lf 3449251) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1499191) (lf 8043744285419708792884) (lf 1499191) (lf 1499191)) (node (lf 101553901283135817486237712) (lf 1130524463487221792) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718439) (lf 7010555469509138186272) (lf 17114718439) (lf 17114718439))) (node (node (lf 6509830175) (lf 117656804573268) (lf 6509830175) (lf 6509830175)) (node (lf 8389107765) (lf 9372080998813587701818) (lf 8389107765) (lf 8389107765)) (node (lf 12691760790363645214744) (lf 7010402336126691033100) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783927) (lf 8117450194722365145136) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 581639) (lf 3195173) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 981896874993221662) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412634141899923931268) (lf 138552827412566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 7305631307199385174030) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 123156845821996) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100344827939109294114897932) (lf 1022418280012775438) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133264657432618) (lf 8117423157731438084116) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10268893333) (lf 100064618266654) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841239) (lf 9297996782744185028662) (lf 105015642841239) (lf 105015642841239)) (node (lf 132506252353681) (lf 1022425978204897318) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856689) (lf 8117414157129253093408) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 55528894308389) (lf 14630821978) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228309039) (lf 119860458373196) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 8559955859918876213260) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 7969876248729490063420) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1646727) (lf 3440943) (lf 1646727) (lf 1646727)) (node (lf 130303739076749) (lf 1035945568885194782) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466157489772093574) (lf 139652607492186) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307766132933) (lf 7231979438893234110478) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11879456909) (lf 3359067) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 981880382318870574) (lf 12550856883) (lf 12550856883)) (node (lf 8117504253868195217548) (lf 1022425976996937748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 7674566193072293806102) (lf 1941613) (lf 1941613))) (node (node (lf 270357) (lf 11543814188) (lf 270357) (lf 270357)) (node (lf 101717107974297) (lf 9371927874227233570870) (lf 101717107974297) (lf 101717107974297)) (node (lf 981902380672499858) (lf 1022438074040942648) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007267) (lf 8560280130087163756576) (lf 2007267) (lf 2007267))) (node (node (lf 88858040197222780681601030) (lf 16912523388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551833775) (lf 1080977167783460942) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389402717) (lf 7969741114352389636108) (lf 8389402717) (lf 8389402717)) (lf 1040509)))) (node (node (node (node (lf 286739) (lf 3260681) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 981880382318559262) (lf 7046897705) (lf 7046897705)) (node (lf 4094042145) (lf 1080983764853276756) (lf 4094042145) (lf 4094042145)) (node (lf 17114603727) (lf 7969930265536739541004) (lf 17114603727) (lf 17114603727))) (node (node (lf 909820592747806859) (lf 3350935) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318524510351) (lf 16107044894) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564335817) (lf 138554572243056) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 7674566191972782178324) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 99516071190675) (lf 3391851) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 8043600170231632674868) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040714439) (lf 1022408385615937568) (lf 16040714439) (lf 16040714439)) (node (lf 7584211047) (lf 8117504223624242528278) (lf 7584211047) (lf 7584211047))) (node (node (lf 10478164998020239884300) (lf 981886982408585274) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 499771) (lf 8265123232001670463546) (lf 499771) (lf 499771)) (node (lf 135804250415303) (lf 1022435875957178438) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 8117396151526836600880) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 7158066364012550996100) (lf 3293463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 1026920777309929502) (lf 11611234467) (lf 11611234467)) (node (lf 14161633475) (lf 8855419057754612645974) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 6936651389728249266190) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 43433863667727) (lf 3440973) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 102266124582956) (lf 1450033) (lf 1450033)) (node (lf 14698504387) (lf 1022425976460066828) (lf 14698504387) (lf 14698504387)) (node (lf 1049465172316979368) (lf 8560081965106489327636) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 963870385950048390) (lf 3391869) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638307581975) (lf 9371927873127721943092) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085573325) (lf 1022418281489170468) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718383) (lf 8560081971703559094304) (lf 17114718383) (lf 17114718383))) (node (node (lf 794657) (lf 1089620) (lf 794657) (lf 794657)) (node (lf 139100906021037) (lf 981896874993287244) (lf 139100906021037) (lf 139100906021037)) (node (lf 123159866687688) (lf 5903624713299868942348) (lf 123159866687688) (lf 123159866687688)) (node (lf 1024123) (lf 7010609525898806263864) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1630343) (lf 3211559) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 1144026463994478622) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1630279) (lf 123159932829786) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 8560009904213916385294) (lf 843875) (lf 843875))) (node (node (lf 5435957263) (lf 3490133) (lf 5435957263) (lf 5435957263)) (node (lf 1080961229026295952) (lf 138550008840236) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 112713566560397) (lf 1022431474152505358) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941707) (lf 7969930269934786052116) (lf 1941707) (lf 1941707))) (node (node (lf 10805780629) (lf 119855827861534) (lf 10805780629) (lf 10805780629)) (node (lf 135801968320663) (lf 112162400469046) (lf 135801968320663) (lf 135801968320663)) (node (lf 8855446076609906966672) (lf 1022418282294476848) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919587504) (lf 7969849211738563002400) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88255274414894044227608580) (lf 1144037459580928096) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341871) (lf 123158993305676) (lf 8523341871) (lf 8523341871)) (node (lf 6510321755) (lf 6493974566855176880140) (lf 6510321755) (lf 6510321755)) (node (lf 1139548161054703804) (lf 7969930291925018607676) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1646725) (lf 3309873) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 1008926169741606942) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416071) (lf 126458870415456) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 7969876223440722624526) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14027202705) (lf 3490139) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 117659421818926) (lf 12550824083) (lf 12550824083)) (node (lf 8707854109071898083468) (lf 1130524462681915412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 8117315072439892623382) (lf 7315693645) (lf 7315693645))) (node (node (lf 172045) (lf 95666437783598) (lf 172045) (lf 172045)) (node (lf 833265998702641304) (lf 126456051843126) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133264076821) (lf 1022431477239513148) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023635) (lf 8117360116132747804708) (lf 2023635) (lf 2023635))) (node (node (lf 127005875364007) (lf 17046741118) (lf 127005875364007) (lf 127005875364007)) (node (lf 139650796044462) (lf 119860592590926) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389369933) (lf 7231916387398939181068) (lf 8389369933) (lf 8389369933)) (lf 8389533793)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 1144009971319816222) (lf 15637749927) (lf 15637749927)) (node (lf 466993) (lf 1080987063388209236) (lf 466993) (lf 466993)) (node (lf 17114521807) (lf 8560280119092047478796) (lf 17114521807) (lf 17114521807))) (node (node (lf 5167751181) (lf 3178821) (lf 5167751181) (lf 5167751181)) (node (lf 131404458762415) (lf 17046683678) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302231115) (lf 1022395190134030348) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 6493992585651732906004) (lf 1908841) (lf 1908841))) (node (node (lf 98966248267908) (lf 3285391) (lf 98966248267908) (lf 98966248267908)) (node (lf 134702859460773) (lf 9297996781644673400884) (lf 134702859460773) (lf 134702859460773)) (node (lf 8781587041621250719886) (lf 1130506871300915232) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 8117306070738196004896) (lf 7449927727) (lf 7449927727))) (node (node (lf 18144022421519) (lf 13691297868) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107771) (lf 123157785346106) (lf 8389107771) (lf 8389107771)) (node (lf 14430134423) (lf 1022438075651555408) (lf 14430134423) (lf 14430134423)) (node (lf 8523800679) (lf 7305757426680649449520) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 565253) (lf 3473693) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 102260219002910) (lf 12550791339) (lf 12550791339)) (node (lf 46734412161093) (lf 8855446079352376918102) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305049) (lf 7674521152677973508110) (lf 15101305049) (lf 15101305049))) (node (node (lf 81605370723245044590043142) (lf 3440975) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583703087) (lf 11543412780) (lf 7583703087) (lf 7583703087)) (node (lf 51132727140421) (lf 1130524462145044492) (lf 51132727140421) (lf 51132727140421)) (node (lf 893027) (lf 7969822183543728963604) (lf 893027) (lf 893027))) (node (node (lf 3825410071) (lf 3506557) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091763) (lf 126455917625396) (lf 105015777091763) (lf 105015777091763)) (node (lf 132506252353743) (lf 1022431475628900388) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584161841) (lf 7674674284960909033504) (lf 7584161841) (lf 7584161841))) (node (node (lf 15033704592) (lf 981902375571374166) (lf 15033704592) (lf 15033704592)) (node (lf 138551150198964) (lf 1135019264605585484) (lf 138551150198964) (lf 138551150198964)) (node (lf 1008925627905540248) (lf 6789068428839538032652) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 7969849224932702535736) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598033) (lf 3375405) (lf 598033) (lf 598033)) (node (lf 95119232770189) (lf 117653516222494) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217785703672605851654) (lf 9298185953719744233562) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 7969786151448175050766) (lf 1859747) (lf 1859747))) (node (node (lf 3288604689) (lf 3473751) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 98967723868206) (lf 3959873587) (lf 3959873587)) (node (lf 130306960662733) (lf 1022405086275698708) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958091) (lf 8560280123490093989908) (lf 1958091) (lf 1958091))) (node (node (lf 14563942553) (lf 1089566) (lf 14563942553) (lf 14563942553)) (node (lf 9076626847213796245654) (lf 1026920777310175286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839167571) (lf 1022431476434206768) (lf 5839167571) (lf 5839167571)) (node (lf 1085497268139327664) (lf 8117450185926272122912) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6641602578041397330052) (lf 1144039658604183652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638576082975) (lf 126457528238156) (lf 34638576082975) (lf 34638576082975)) (node (lf 68725718605901) (lf 7231844329804901122060) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089087) (lf 7969930293024530235454) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384601) (lf 3359031) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 1135026961187029022) (lf 1433647) (lf 1433647)) (node (lf 5973286981) (lf 138553498501216) (lf 5973286981) (lf 5973286981)) (node (lf 9003056068993060733092) (lf 5903633724897170210836) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 188435) (lf 3514795) (lf 188435) (lf 188435)) (node (lf 33538930286629) (lf 8855446057362144362542) (lf 33538930286629) (lf 33538930286629)) (node (lf 12322920481182758551566) (lf 1022408384944848918) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315497005) (lf 6936804516513626652694) (lf 7315497005) (lf 7315497005))) (node (node (lf 761869) (lf 1144009971924451374) (lf 761869) (lf 761869)) (node (lf 4228358203) (lf 8855355991966666555450) (lf 4228358203) (lf 4228358203)) (node (lf 102762974726248130400632852) (lf 1044959920737026108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 8117450188125295378468) (lf 1859795) (lf 1859795))) (node (node (lf 8486322024707362447494) (lf 810742494416699422) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4228358193) (lf 125358150811726) (lf 4228358193) (lf 4228358193)) (node (lf 139103322218701) (lf 8560081960708442816524) (lf 139103322218701) (lf 139103322218701)) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 1026919677798285342) (lf 12416589993) (lf 12416589993)) (node (lf 4765294659) (lf 15435874388) (lf 4765294659) (lf 4765294659)) (node (lf 139653010866382) (lf 6789068429939049660430) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 918813498284261508) (lf 3162439) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105904783) (lf 6862999537914772619308) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107521091) (lf 1022407284762116108) (lf 6107521091) (lf 6107521091)) (node (lf 132506789404901) (lf 8117306064141126238228) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 84023517438318590189256710) (lf 3391859) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 113261777895476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192783) (lf 1022425977802244128) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 7969741125347505913888) (lf 16175194343) (lf 16175194343))) (node (node (lf 34636696838159) (lf 1080977169327194190) (lf 34636696838159) (lf 34636696838159)) (node (lf 499757) (lf 131953878499386) (lf 499757) (lf 499757)) (node (lf 9076770979996205891734) (lf 1044959922884509788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 8560136023695180660784) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1613957) (lf 3473695) (lf 1613957) (lf 1613957)) (node (lf 6862972516324592599178) (lf 12482723870) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 97926681079912863791333380) (lf 126458199326806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272225) (lf 6789122473134578204686) (lf 15101272225) (lf 15101272225))) (node (node (lf 927820697673220230) (lf 3178833) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030849705) (lf 8855419034664868462636) (lf 132503030849705) (lf 132503030849705)) (node (lf 100344827939109294114947140) (lf 1022405085873045518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909355) (lf 7674692292762348781588) (lf 909355) (lf 909355))) (node (node (lf 5972893717) (lf 3408255) (lf 5972893717) (lf 5972893717)) (node (lf 135802505339063) (lf 139650057355316) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353741) (lf 1022418281623388198) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 7010609512704666730528) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11208532131) (lf 14362386518) (lf 11208532131) (lf 11208532131)) (node (lf 4228341815) (lf 9298122895628379537484) (lf 4228341815) (lf 4228341815)) (node (lf 14832853203) (lf 7305577262904345001996) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 8117450199120411656248) (lf 2072701) (lf 2072701)))) (node (node (node (lf 79791760605869320014184452) (lf 3506477) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511117) (lf 688158) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023044291) (lf 131956025983066) (lf 127008023044291) (lf 127008023044291)) (node (lf 64328208785445) (lf 7010609502809062080526) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10805715087) (lf 3211609) (lf 10805715087) (lf 10805715087)) (node (lf 12282405043) (lf 7600896323561772761134) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 1022420479438716948) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 6936696430122569564182) (lf 2056395) (lf 2056395))) (node (node (lf 483339) (lf 837764097616855084) (lf 483339) (lf 483339)) (node (lf 3825655861) (lf 8043744286519220420662) (lf 3825655861) (lf 3825655861)) (node (lf 14430134467) (lf 1022424879901212728) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 8117504229121800667168) (lf 679987) (lf 679987))) (node (node (lf 8412526040113757855876) (lf 15436128358) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216607263) (lf 138552156323916) (lf 69823216607263) (lf 69823216607263)) (node (lf 68725987057749) (lf 8560009903114404757516) (lf 68725987057749) (lf 68725987057749)) (lf 17114718399))) (node (node (node (lf 1006739467) (lf 3506487) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 1035953265466703902) (lf 34637770711055) (lf 34637770711055)) (node (lf 7047159881) (lf 131956697071716) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 7231799298206673846292) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14161191059) (lf 3506533) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 131953073193006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858300559) (lf 1022421579084578838) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177901) (lf 7010609507207108591638) (lf 16175177901) (lf 16175177901))) (node (node (lf 6241394709) (lf 12080685108) (lf 6241394709) (lf 6241394709)) (node (lf 9224227824150620029098) (lf 9298086856935755857978) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12618104419557713788998) (lf 990896378270679102) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007157) (lf 8117396146029278461990) (lf 2007157) (lf 2007157))) (node (node (lf 3288670247) (lf 981879282806915102) (lf 3288670247) (lf 3288670247)) (node (lf 4228325409) (lf 138552290541646) (lf 4228325409) (lf 4228325409)) (node (lf 1135030266232520908) (lf 8117396131735627300876) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 837765192095219742) (lf 7046766629) (lf 7046766629)) (node (lf 4094107697) (lf 1144031961552699476) (lf 4094107697) (lf 4094107697)) (node (lf 17114603739) (lf 8117423153333391573004) (lf 17114603739) (lf 17114603739))) (node (node (lf 13624254603) (lf 3440955) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1080990361923141662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027399365) (lf 9298240003512342544486) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288167) (lf 6936696429023057936404) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5704458261) (lf 3539303) (lf 5704458261) (lf 5704458261)) (node (lf 103915996995733) (lf 9372080992216517935150) (lf 103915996995733) (lf 103915996995733)) (node (lf 13893198023) (lf 1022438071759241238) (lf 13893198023) (lf 13893198023)) (node (lf 16980484269) (lf 7969876227838769135638) (lf 16980484269) (lf 16980484269))) (node (node (lf 6241296397) (lf 1144014369970962486) (lf 6241296397) (lf 6241296397)) (node (lf 1548349) (lf 8855401027962940342330) (lf 1548349) (lf 1548349)) (node (lf 14564384967) (lf 1022438074846249028) (lf 14564384967) (lf 14564384967)) (node (lf 7852564533) (lf 6936804530807277813808) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335443) (lf 3211543) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 927841584031383582) (lf 3959791659) (lf 3959791659)) (node (lf 14161584323) (lf 16912449620) (lf 14161584323) (lf 14161584323)) (node (lf 6510321745) (lf 5903633721598635327502) (lf 6510321745) (lf 6510321745))) (node (node (lf 25840603766799) (lf 3342663) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715651726) (lf 8043600165833586163756) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893198019) (lf 1130506869958737932) (lf 13893198019) (lf 13893198019)) (node (lf 1080992019110461640) (lf 7674638249566820237332) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 963853893275631750) (lf 3187075) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930791) (lf 117659824472116) (lf 34638441930791) (lf 34638441930791)) (node (lf 101553901350691461298487312) (lf 1044959918857977888) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040911055) (lf 7674638256163890004000) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214846481) (lf 119855827861588) (lf 2214846481) (lf 2214846481)) (node (lf 8389107757) (lf 8855365009061525962828) (lf 8389107757) (lf 8389107757)) (node (lf 12691792317210438467608) (lf 7969633027961332547596) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781975) (lf 8117504237917893689392) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1171591) (lf 3260709) (lf 1171591) (lf 1171591)) (node (lf 90671650296583557193433100) (lf 1080976068271767582) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1026930679425286276) (lf 139652339056726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709622460577) (lf 7674566188674247294990) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1140973581) (lf 3391829) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026328744) (lf 125355869110316) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 121510062301387) (lf 1022421578547707918) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958125) (lf 8117450179329202356244) (lf 1958125) (lf 1958125))) (node (node (lf 10805780631) (lf 102263641554974) (lf 10805780631) (lf 10805780631)) (node (lf 105015642742935) (lf 9371783759039157452854) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855446076609906966728) (lf 1022431475763118118) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057660081) (lf 8560136014899087638560) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309023) (lf 9298140910026889052236) (lf 4228309023) (lf 4228309023)) (node (lf 53332555817045) (lf 5903633720499123699724) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 8117450201319434911804) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1187973) (lf 3457327) (lf 1187973) (lf 1187973)) (node (lf 130304812884109) (lf 1080981565829988382) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486466157489704943750) (lf 8855464099248444571744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132901) (lf 7305766415188206534670) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14026940557) (lf 3391835) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 1080959575597416494) (lf 12282388643) (lf 12282388643)) (node (lf 8707800064226900869260) (lf 1022431474555158548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 7969714098252183502870) (lf 7584194661) (lf 7584194661))) (node (node (lf 270349) (lf 1135001673023848492) (lf 270349) (lf 270349)) (node (lf 833265998702641304) (lf 123157516910646) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133264076883) (lf 1044959920468590648) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007251) (lf 6789149506826970382372) (lf 2007251) (lf 2007251))) (node (node (lf 88859811084653856798556166) (lf 16912449543) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015844192430) (lf 1135020364117213262) (lf 105015844192430) (lf 105015844192430)) (node (lf 68725718556749) (lf 8117315066942334484492) (lf 68725718556749) (lf 68725718556749)) (lf 8523751521)))) (node (node (node (node (lf 548899) (lf 3293449) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 1026916379263352862) (lf 11342766245) (lf 11342766245)) (node (lf 499761) (lf 14630469716) (lf 499761) (lf 499761)) (node (lf 14698602703) (lf 8117504218126684389388) (lf 14698602703) (lf 14698602703))) (node (node (lf 1155085) (lf 3440961) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 1135039055815114782) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638077641) (lf 139654083887216) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 7969714097152671875092) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83572884127876) (lf 3441003) (lf 83572884127876) (lf 83572884127876)) (node (lf 134702591025317) (lf 100067638165556) (lf 134702591025317) (lf 134702591025317)) (node (lf 13893165199) (lf 1022413883174158368) (lf 13893165199) (lf 13893165199)) (node (lf 7584210991) (lf 8117540252421261557782) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214846487) (lf 1008908580038639674) (lf 2214846487) (lf 2214846487)) (node (lf 8389107771) (lf 8855419042361449857082) (lf 8389107771) (lf 8389107771)) (node (lf 119311441649815) (lf 1022438074980466758) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 8560118009296671146032) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 106501) (lf 3326231) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 12214255646) (lf 12550774955) (lf 12550774955)) (node (lf 8338874188302428700867) (lf 119861129461846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288929) (lf 7010438366023221690382) (lf 6510288929) (lf 6510288929))) (node (node (lf 81604190059559036492267526) (lf 3457357) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288719405) (lf 9297996777246626889772) (lf 3288719405) (lf 3288719405)) (node (lf 14698504331) (lf 1022431474018287628) (lf 14698504331) (lf 14698504331)) (node (lf 1080992019110232232) (lf 6936804515414115024916) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 8855446060660679245876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178595533) (lf 1022420480512458788) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040714415) (lf 6936804522011184791584) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805772432) (lf 138547525812308) (lf 10805772432) (lf 10805772432)) (node (lf 139100905971885) (lf 1008918473160163404) (lf 139100905971885) (lf 139100905971885)) (node (lf 1008925627905540248) (lf 6051198665889813790732) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 7231970454783723536440) (lf 1040507) (lf 1040507)))) (node (node (node (lf 139271) (lf 3227943) (lf 139271) (lf 139271)) (node (lf 90673421238059478307602444) (lf 963883575726948382) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 56630687899719) (lf 9298167939321234718810) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 7010510423617259749390) (lf 1876195) (lf 1876195))) (node (node (lf 2214731789) (lf 3539285) (lf 2214731789) (lf 2214731789)) (node (lf 1080961228892078224) (lf 139649520484396) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 121509793849485) (lf 1022438071222370318) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941675) (lf 8117504222524730900500) (lf 1941675) (lf 1941675))) (node (node (lf 12416393365) (lf 123154228576286) (lf 12416393365) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 8043708257722201391158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609906933904) (lf 1022420481317765168) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8892402629997261095088) (lf 8117423164328507850784) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 99517413499043) (lf 1144037459715145824) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341855) (lf 9298167931624653324364) (lf 8523341855) (lf 8523341855)) (node (lf 51133398294605) (lf 6789122472035066576908) (lf 51133398294605) (lf 51133398294605)) (node (lf 1139548161054572732) (lf 8560226102284798001212) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1253521) (lf 3375413) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 1026940568519524382) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973286983) (lf 9371981940512506298464) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229124) (lf 8117450176030667472910) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1204243) (lf 3539291) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 8855419035764380090414) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1695823) (lf 1044959918052671508) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 6936768487716607623190) (lf 7315693613) (lf 7315693613))) (node (node (lf 499733) (lf 963865986829303854) (lf 499733) (lf 499733)) (node (lf 101717040758936) (lf 131953610063926) (lf 101717040758936) (lf 101717040758936)) (node (lf 48933972254741) (lf 1022435875286089788) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 6936804524210208047140) (lf 2023603) (lf 2023603))) (node (node (lf 6715398561535624495238) (lf 17046683655) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139650796011694) (lf 9298140911126400680014) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709890977997) (lf 7674638245168773726220) (lf 123709890977997) (lf 123709890977997)) (lf 1024113)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 819754091852234782) (lf 11879653541) (lf 11879653541)) (node (lf 466977) (lf 15033172052) (lf 466977) (lf 466977)) (node (lf 123159933796558) (lf 5534689832924518449166) (lf 123159933796558) (lf 123159933796558))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 1144052852273938462) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167996995) (lf 1022398488668962828) (lf 5167996995) (lf 5167996995)) (node (lf 62129454243941) (lf 6789140490831622602772) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 8043699249423435006004) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 1022421579755667488) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 6494001599448057430048) (lf 8523735119) (lf 8523735119))) (node (node (lf 2080563215) (lf 1144026464598868044) (lf 2080563215) (lf 2080563215)) (node (lf 4094074925) (lf 8855464078357723643962) (lf 4094074925) (lf 4094074925)) (node (lf 16577650887) (lf 1044959922079203408) (lf 16577650887) (lf 16577650887)) (node (lf 8523800663) (lf 7674692308155511570480) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1155205) (lf 3522845) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 1008908577555300382) (lf 11745452171) (lf 11745452171)) (node (lf 55531042054213) (lf 123159664394326) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305041) (lf 8117243010447808053262) (lf 15101305041) (lf 15101305041))) (node (node (lf 113811198713999) (lf 3457359) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703085) (lf 8043744281021662281772) (lf 7583703085) (lf 7583703085)) (node (lf 44535388872717) (lf 1044959917515800588) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007725) (lf 8117396136133673811988) (lf 1007725) (lf 1007725))) (node (node (lf 5972893719) (lf 3539325) (lf 5972893719) (lf 5972893719)) (node (lf 101717107957911) (lf 131953475846196) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085573265) (lf 1022435873675477028) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129454063665) (lf 7969822190140798730272) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 123156108083344) (lf 1035945571099918422) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198956) (lf 8043744298613848326220) (lf 138551150198956) (lf 138551150198956)) (node (lf 123159866572952) (lf 6936642381429482881036) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089211) (lf 8117423177522647384120) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335897) (lf 3391789) (lf 335897) (lf 335897)) (node (lf 103915460059277) (lf 119852807913502) (lf 103915460059277) (lf 103915460059277)) (node (lf 98531217821732469624815622) (lf 8855473103149164445786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 8117360104038119899150) (lf 1876069) (lf 1876069))) (node (node (lf 5436088337) (lf 3490135) (lf 5436088337) (lf 5436088337)) (node (lf 3691405347) (lf 6863008546213539004462) (lf 3691405347) (lf 3691405347)) (node (lf 121510062301325) (lf 1022407285298987028) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958059) (lf 6125039690877872898070) (lf 1958059) (lf 1958059))) (node (node (lf 14564139161) (lf 1105950) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651826838) (lf 1035927976699134006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107603027) (lf 1044959919931719728) (lf 6107603027) (lf 6107603027)) (node (lf 958563) (lf 8560172043696106668064) (lf 958563) (lf 958563))) (node (node (lf 8412490009117514285188) (lf 1144039658738401380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705583) (lf 131955086458956) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241869901) (lf 7674566187574735667212) (lf 6241869901) (lf 6241869901)) (node (lf 14093884496544902529086) (lf 8117459212916736180292) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1646745) (lf 3408183) (lf 1646745) (lf 1646745)) (node (lf 34637904994343) (lf 1080987063388209182) (lf 34637904994343) (lf 34637904994343)) (node (lf 7047028805) (lf 139653010145376) (lf 7047028805) (lf 7047028805)) (node (lf 9003074083391570215076) (lf 6124994653782087483412) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 417811) (lf 3375461) (lf 417811) (lf 417811)) (node (lf 33538930286613) (lf 123156980039726) (lf 33538930286613) (lf 33538930286613)) (node (lf 12322920481182758518798) (lf 1022418280549646358) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175177957) (lf 7010591492808599076886) (lf 16175177957) (lf 16175177957))) (node (node (lf 761917) (lf 98964972666932) (lf 761917) (lf 761917)) (node (lf 94905178124558541550665770) (lf 112162668904506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 102762974726246480931749908) (lf 1022424880303865918) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 6936768496512700645414) (lf 1859763) (lf 1859763))) (node (node (lf 8486322024707295297670) (lf 819749693805658142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228358177) (lf 131955220676686) (lf 4228358177) (lf 4228358177)) (node (lf 1135030266232520908) (lf 6936804511016068513804) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 1080962874132037662) (lf 15637815465) (lf 15637815465)) (node (lf 5033746499) (lf 1144040757645852756) (lf 5033746499) (lf 5033746499)) (node (lf 139652608213198) (lf 7010429358823966933006) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 7527046280383705464964) (lf 3211591) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 8043591158634331406380) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893214411) (lf 1022408384273760268) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 6789149498030877360148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 84023517546404981246148614) (lf 3424627) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 981883680853753908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192781) (lf 1022431475360464928) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 8117315077937450762272) (lf 17114734831) (lf 17114734831))) (node (node (lf 10551816850933027094542) (lf 13825515598) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 8389107757) (lf 9298239979323086733370) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 5460875833932270125068) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 7969849220534656024624) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 122887) (lf 3490079) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 1135009369000722462) (lf 1417261) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 131955757547606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101206689) (lf 6936696425724523053070) (lf 15101206689) (lf 15101206689))) (node (node (lf 7600842263877932630150) (lf 3211601) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849681) (lf 119858310889516) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344827885064449117683724) (lf 1022407284896333838) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811083) (lf 7969840197942238478356) (lf 811083) (lf 811083))) (node (node (lf 3825475609) (lf 3441023) (lf 3825475609) (lf 3825475609)) (node (lf 101717107859607) (lf 9372080995515052818484) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556881) (lf 1022420480646676518) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 7305757417884556427296) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11476967587) (lf 14362402902) (lf 11476967587) (lf 11476967587)) (node (lf 4228341807) (lf 8265123241897275113548) (lf 4228341807) (lf 4228341807)) (node (lf 14832853195) (lf 7674512144379207122956) (lf 14832853195) (lf 14832853195)) (node (lf 8389566557) (lf 7969930289725995352120) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1187975) (lf 3522861) (lf 1187975) (lf 1187975)) (node (lf 130304812916909) (lf 138546787287070) (lf 130304812916909) (lf 130304812916909)) (node (lf 7896134315035445444742) (lf 9298239996915272777818) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 7674692289463813898254) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11879456911) (lf 3277145) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 102266258800686) (lf 12550840499) (lf 12550840499)) (node (lf 130305886822541) (lf 855765299705135124) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056363) (lf 7010483406417541988374) (lf 2056363) (lf 2056363))) (node (node (lf 745531) (lf 94566926155820) (lf 745531) (lf 745531)) (node (lf 31339772813353) (lf 117659958689846) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134419) (lf 1022425979412856888) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 8560226086891635212320) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (node (lf 105015911309487) (lf 139651667968076) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321749) (lf 7231862344203410636812) (lf 6510321749) (lf 6510321749)) (lf 1148555360443678910))) (node (node (node (lf 106507) (lf 3522871) (lf 106507) (lf 106507)) (node (lf 91276186993368266130636814) (lf 1080989262411497502) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13490512069) (lf 9372026978707803340900) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 8117243013746342936596) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013723795) (lf 3408231) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 9298239972726016966702) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448519) (lf 1022424877619511318) (lf 14027448519) (lf 14027448519)) (node (lf 16980484325) (lf 7674692293861860409366) (lf 16980484325) (lf 16980484325))) (node (node (lf 4093911053) (lf 12080701492) (lf 4093911053) (lf 4093911053)) (node (lf 1126004373065261234) (lf 1080966172667183162) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12618104419557713788950) (lf 1044959920871243838) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566565) (lf 8560118003799113007142) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825541159) (lf 1080958476085461022) (lf 3825541159) (lf 3825541159)) (node (lf 516153) (lf 139651802185806) (lf 516153) (lf 516153)) (node (lf 138553297944780) (lf 7969840193544191967244) (lf 138553297944780) (lf 138553297944780)) (lf 3482023))))) (node (node (node (node (node (lf 155659) (lf 3211529) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 95663149137950) (lf 3825606697) (lf 3825606697)) (node (lf 4094107681) (lf 1008926169741606996) (lf 4094107681) (lf 4094107681)) (node (lf 15101255887) (lf 8117450174931155845132) (lf 15101255887) (lf 15101255887))) (node (node (lf 11476787339) (lf 3473723) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 15435874334) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564270277) (lf 138553901154406) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 7010483405318030360596) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5704687637) (lf 3309929) (lf 5704687637) (lf 5704687637)) (node (lf 103916265447589) (lf 6863008549512073887796) (lf 103916265447589) (lf 103916265447589)) (node (lf 113813078204559) (lf 1044959918186889238) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906480301) (lf 8117450180428713984022) (lf 15906480301) (lf 15906480301))) (node (node (lf 6241624085) (lf 927843786880041018) (lf 6241624085) (lf 6241624085)) (node (lf 4094124085) (lf 117660227125306) (lf 4094124085) (lf 4094124085)) (node (lf 16577667287) (lf 1044959921273897028) (lf 16577667287) (lf 16577667287)) (node (lf 7852433461) (lf 7010591507102250238000) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597587) (lf 3227927) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 963870381587218462) (lf 3959808043) (lf 3959808043)) (node (lf 13624729795) (lf 17046683732) (lf 13624729795) (lf 13624729795)) (node (lf 6510321697) (lf 6493929531958414721038) (lf 6510321697) (lf 6510321697))) (node (node (lf 43432789811215) (lf 3375437) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715618958) (lf 100067101294636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698537163) (lf 1022421578413490188) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 7969786154746709934100) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930775) (lf 8486484157588052852788) (lf 34638441930775) (lf 34638441930775)) (node (lf 101553901350691461298454544) (lf 1022408385884373028) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911023) (lf 7969786161343779700768) (lf 16040911023) (lf 16040911023))) (node (node (lf 6509830175) (lf 125353251864660) (lf 6509830175) (lf 6509830175)) (node (lf 103916399665325) (lf 113263388508236) (lf 103916399665325) (lf 103916399665325)) (node (lf 12691792317210304249880) (lf 8117206980551277395980) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577781943) (lf 8117540266714912718896) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1237127) (lf 3309861) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 13690830878) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026932878448541828) (lf 9372081014206750490710) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013430876934635680) (lf 7969714093854136991758) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 2214731791) (lf 3424597) (lf 2214731791) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 131952938975276) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912724082829) (lf 1022424877082640398) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 8560172037099036901396) (lf 1941731) (lf 1941731))) (node (node (lf 12416393367) (lf 113258757996574) (lf 12416393367) (lf 12416393367)) (node (lf 135802505322663) (lf 8043699250522946633782) (lf 135802505322663) (lf 135802505322663)) (node (lf 8265082710607389065360) (lf 1022435873809694758) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132506789224625) (lf 7231979448788838760480) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88253503491431971867082756) (lf 1135026961925505114) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341879) (lf 9371927886321861476428) (lf 8523341879) (lf 8523341879)) (node (lf 53332555817037) (lf 7969669056758351577100) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104127525053) (lf 8117459208518689669180) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1253509) (lf 3506479) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 14362001438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 125359358771296) (lf 1646665) (lf 1646665)) (node (lf 134705812644037) (lf 7674701296663068655630) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11879587985) (lf 3440987) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 11677630510) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 1022435872601735188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 8117288050842128351254) (lf 7584194605) (lf 7584194605))) (node (node (lf 499745) (lf 1144008872412823596) (lf 499745) (lf 499745)) (node (lf 101717040857256) (lf 8486529194683838267446) (lf 101717040857256) (lf 101717040857256)) (node (lf 51133264076869) (lf 1022424880169648188) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007219) (lf 6789194542823244169252) (lf 2007219) (lf 2007219))) (node (node (lf 88859811120682653817520134) (lf 16912539772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019321196298414) (lf 117661569302606) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6241820749) (lf 6789194529629104635916) (lf 6241820749) (lf 6241820749)) (lf 1040497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1080959575597105182) (lf 11879653543) (lf 11879653543)) (node (lf 499745) (lf 1135026961187029076) (lf 499745) (lf 499745)) (node (lf 17114554583) (lf 8560226075896518934540) (lf 17114554583) (lf 17114554583))) (node (node (lf 3020038157) (lf 3522881) (lf 3020038157) (lf 3020038157)) (node (lf 97318524477583) (lf 1144046255204073502) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638143177) (lf 9372081028500401651824) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 8117288049742616723476) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 810731505810817156) (lf 3457387) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 8855274923874838855732) (lf 134702591025301) (lf 134702591025301)) (node (lf 131405532684431) (lf 1022418281220735008) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735143) (lf 6789140497428692369440) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214846479) (lf 12483338298) (lf 2214846479) (lf 2214846479)) (node (lf 4094124085) (lf 119859250413626) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415255) (lf 1044959921408114758) (lf 135804250415255) (lf 135804250415255)) (node (lf 138554908639412) (lf 7010609521500759752752) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 172037) (lf 3375389) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 1144014369366392862) (lf 11611234443) (lf 11611234443)) (node (lf 1613893) (lf 9298140915524447191126) (lf 1613893) (lf 1613893)) (node (lf 6510223393) (lf 7231799294908138962958) (lf 6510223393) (lf 6510223393))) (node (node (lf 81605370651179753903570950) (lf 3490125) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695688749) (lf 9371783753541599313964) (lf 62125695688749) (lf 62125695688749)) (node (lf 8043708269824413548682) (lf 1022435872064864268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080992018976014504) (lf 7010591491709087449108) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1677910037) (lf 3441021) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 123157382692916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858316945) (lf 1022424878559035428) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 7010591498306157215776) (lf 1974385) (lf 1974385))) (node (node (lf 123156108083344) (lf 139647037456468) (lf 123156108083344) (lf 123156108083344)) (node (lf 103916332548268) (lf 1080976068271833164) (lf 103916332548268) (lf 103916332548268)) (node (lf 123159866687640) (lf 6124985642184786214924) (lf 123159866687640) (lf 123159866687640)) (node (lf 1007707) (lf 7969840217733447778360) (lf 1007707) (lf 1007707)))) (node (node (node (lf 204817) (lf 3260711) (lf 204817) (lf 204817)) (node (lf 103915728511147) (lf 1080977167783411742) (lf 103915728511147) (lf 103915728511147)) (node (lf 56630687948871) (lf 8486529214475047567450) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 8117315068041846112270) (lf 1892579) (lf 1892579))) (node (node (lf 3288473613) (lf 3408215) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 9372080991117006307372) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 1044959917650018318) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958115) (lf 8560226080294565445652) (lf 1958115) (lf 1958115))) (node (node (lf 14563877013) (lf 126452897726494) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651925158) (lf 113261912113206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609772716176) (lf 1130506872374657072) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919390896) (lf 8560145022098342395936) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 99517413531813) (lf 1035953267547095140) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148527) (lf 125358016593996) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725718605909) (lf 6936696424625011425292) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548160517701820) (lf 8117540273311982485564) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1384593) (lf 3424565) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 1080983764853276702) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028807) (lf 131956428636256) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229092) (lf 8117540248023215046670) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 119858445107246) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 1022405086409916438) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 7010555464011580047382) (lf 8389501005) (lf 8389501005))) (node (node (lf 761877) (lf 1080959577006932014) (lf 761877) (lf 761877)) (node (lf 101716906541208) (lf 138550679928886) (lf 101716906541208) (lf 101716906541208)) (node (lf 51132995510293) (lf 1022438074309378108) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056419) (lf 7231952429390097743908) (lf 2056419) (lf 2056419))) (node (node (lf 8486285992611741450374) (lf 17046757502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1144019321196298414) (lf 8855446074954330406990) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 139103322218715) (lf 7969786150348663422988) (lf 139103322218715) (lf 139103322218715)) (lf 1024097)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 98961684070430) (lf 12416524453) (lf 12416524453)) (node (lf 401441) (lf 1135030259721961556) (lf 401441) (lf 401441)) (node (lf 139653010899158) (lf 5903624714399380570126) (lf 139653010899158) (lf 139653010899158))) (node (node (lf 112711552835723) (lf 3260741) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904807) (lf 8043564137036567134252) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107537483) (lf 1022399588180606988) (lf 6107537483) (lf 6107537483)) (node (lf 13282160193960348811304) (lf 6936714443421567451156) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 112162266251316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412365) (lf 1130507970812559392) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 6789149504627947126816) (lf 8523735087) (lf 8523735087))) (node (node (lf 4228112407) (lf 113258758045774) (lf 4228112407) (lf 4228112407)) (node (lf 499765) (lf 125356808634426) (lf 499765) (lf 499765)) (node (lf 14430036119) (lf 1022438076188426328) (lf 14430036119) (lf 14430036119)) (node (lf 8523800631) (lf 7969840213335401267248) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1220741) (lf 3408159) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 1026922976333217822) (lf 12550758563) (lf 12550758563)) (node (lf 55531042086981) (lf 8486529212276024311894) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304993) (lf 6125039686479826386958) (lf 15101304993) (lf 15101304993))) (node (node (lf 113811198697611) (lf 3490127) (lf 113811198697611) (lf 113811198697611)) (node (lf 91882494582086001678942224) (lf 117659287601196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51132727140365) (lf 666610816820346894) (lf 51132727140365) (lf 51132727140365)) (node (lf 893003) (lf 7010609506107596963860) (lf 893003) (lf 893003))) (node (node (lf 2214797333) (lf 3359103) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091751) (lf 9372026952319524274228) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595473) (lf 1022438072698765348) (lf 132505178595473) (lf 132505178595473)) (node (lf 7583965233) (lf 8117396142730743578656) (lf 7583965233) (lf 7583965233))) (node (node (lf 123156108083344) (lf 1080981567373705302) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 8486466156383682871372) (lf 138551150149804) (lf 138551150149804)) (node (lf 1794139) (lf 7010429357724455305228) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 8560145035292481929272) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598041) (lf 3440941) (lf 598041) (lf 598041)) (node (lf 103915728511141) (lf 125351037141022) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768226848774) (lf 126458467762266) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 6936804512115580141582) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436219409) (lf 3539287) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 8043600166933097791534) (lf 3959840803) (lf 3959840803)) (node (lf 130306155323533) (lf 1022413882368851988) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859787) (lf 6493974572352735019030) (lf 1859787) (lf 1859787))) (node (node (lf 483359) (lf 138547525812254) (lf 483359) (lf 483359)) (node (lf 9076653868811560468630) (lf 12214501430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107619411) (lf 1022420481854636088) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 8117459193125526880288) (lf 974899) (lf 974899))) (node (node (lf 8412526037914533249156) (lf 1080990363466727526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638307647519) (lf 9298239989218691383372) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389369947) (lf 7969714092754625363980) (lf 8389369947) (lf 8389369947)) (node (lf 17114783983) (lf 8117540284307098763344) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1646761) (lf 3424567) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 15033171998) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973352521) (lf 9372081019704308629600) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 6789077440436839301140) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 125356003328046) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920480632667160590) (lf 1022420479572934678) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980517101) (lf 7969822184643240591382) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214764557) (lf 1008905281503756340) (lf 2214764557) (lf 2214764557)) (node (lf 105016045559979) (lf 8855364999165921312826) (lf 105016045559979) (lf 105016045559979)) (node (lf 1761367) (lf 1022431477373730878) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 8117360117232259432486) (lf 1728691) (lf 1728691))) (node (node (lf 1384489) (lf 918828887084204062) (lf 1384489) (lf 1384489)) (node (lf 516157) (lf 9298239990318203011150) (lf 516157) (lf 516157)) (node (lf 123160135155916) (lf 7231952416195958210572) (lf 123160135155916) (lf 123160135155916)) (lf 3326211)))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 12080021534) (lf 15637881001) (lf 15637881001)) (node (lf 5570617411) (lf 16107044948) (lf 5570617411) (lf 5570617411)) (node (lf 1843297) (lf 7231790287708884205582) (lf 1843297) (lf 1843297))) (node (node (lf 918828891447050372) (lf 3227975) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 98967589650476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980291) (lf 1022413881831981068) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404841) (lf 7010510426915794632724) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 84023517546408279848181766) (lf 3473779) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 1026919677798547508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 101553901350691461298487368) (lf 1022435873407041568) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175194319) (lf 6789194540624220913696) (lf 16175194319) (lf 16175194319))) (node (node (lf 1318945) (lf 13825531982) (lf 1318945) (lf 1318945)) (node (lf 1024061) (lf 138550948364346) (lf 1024061) (lf 1024061)) (node (lf 53332287348821) (lf 5903597691702104670220) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 8117423173124600873008) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 188423) (lf 3522847) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1144016568389681182) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943860034904068) (lf 9298239994716249522262) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890961617) (lf 7010483402019495477262) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 927837190414786694) (lf 3244369) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030833321) (lf 9371927868729675431980) (lf 132503030833321) (lf 132503030833321)) (node (lf 100344827939109294114947084) (lf 1022408384407977998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811051) (lf 8117414150532183326740) (lf 811051) (lf 811051))) (node (node (lf 5972959257) (lf 3473791) (lf 5972959257) (lf 5972959257)) (node (lf 135802102669479) (lf 7527109351664846848054) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579089) (lf 1022421580158320678) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 7674692299359418548256) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476983971) (lf 1035947770123173978) (lf 11476983971) (lf 11476983971)) (node (lf 4228341791) (lf 8412697194487219961932) (lf 4228341791) (lf 4228341791)) (node (lf 14698569931) (lf 7969660049559096819724) (lf 14698569931) (lf 14698569931)) (node (lf 8389501021) (lf 8117540271112959230008) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1253511) (lf 3359023) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 139646433132574) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486430125394151096454) (lf 9372026973210245202010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 8117414147233648443406) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14026940559) (lf 3293529) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 9371783754641110941742) (lf 12148170915) (lf 12148170915)) (node (lf 130306960629901) (lf 1022421578950361108) (lf 130306960629901) (lf 130306960629901)) (node (lf 1663147) (lf 7231844335302459260950) (lf 1663147) (lf 1663147))) (node (node (lf 6107160587) (lf 1026915281966759980) (lf 6107160587) (lf 6107160587)) (node (lf 11511025036863824265240) (lf 8486484158687564480566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14698569923) (lf 1022431476971077688) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 8117540257918819696672) (lf 2023669) (lf 2023669))) (node (node (lf 56628540153895) (lf 1144040758250029158) (lf 56628540153895) (lf 56628540153895)) (node (lf 140200551866551) (lf 9372081008709192351820) (lf 140200551866551) (lf 140200551866551)) (node (lf 68725987057741) (lf 8117306059743079727116) (lf 68725987057741) (lf 68725987057741)) (lf 8523849841))) (node (node (node (lf 122891) (lf 3277113) (lf 122891) (lf 122891)) (node (lf 91277957943850287122169894) (lf 15301640222) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399367) (lf 138553766936676) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 6051252713483388846100) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14161207443) (lf 3424615) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 9372026949020989390894) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858267791) (lf 1022425977131155478) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676941) (lf 7674701301061115166742) (lf 15906676941) (lf 15906676941))) (node (node (lf 6241394701) (lf 1135006071204577332) (lf 6241394701) (lf 6241394701)) (node (lf 1126004373065261226) (lf 12482936890) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 12618104419007622332438) (lf 1022425980218163268) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566549) (lf 8117414160427787976742) (lf 8389566549) (lf 8389566549))) (node (node (lf 7046766631) (lf 11543085086) (lf 7046766631) (lf 7046766631)) (node (lf 4228259873) (lf 981902372551442516) (lf 4228259873) (lf 4228259873)) (node (lf 138553499295948) (lf 8117414146134136815628) (lf 138553499295948) (lf 138553499295948)) (lf 3514795))))) (node (node (node (node (node (lf 286731) (lf 3227913) (lf 286731) (lf 286731)) (node (lf 7046832169) (lf 963865983540641822) (lf 7046832169) (lf 7046832169)) (node (lf 499769) (lf 1026940568519524436) (lf 499769) (lf 499769)) (node (lf 17114603735) (lf 8117459182130410602508) (lf 17114603735) (lf 17114603735))) (node (node (lf 13624270987) (lf 3522875) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155307) (lf 1144040757645852702) (lf 105015240155307) (lf 105015240155307)) (node (lf 15638012101) (lf 139653412798566) (lf 15638012101) (lf 15638012101)) (node (lf 135805189808295) (lf 7305631310497920057364) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 83418980840614172431630340) (lf 3359083) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 819754093865517108) (lf 103916265447573) (lf 103916265447573)) (node (lf 13893197967) (lf 1022407286104293408) (lf 13893197967) (lf 13893197967)) (node (lf 1957999) (lf 8117459187627968741398) (lf 1957999) (lf 1957999))) (node (node (lf 6241624077) (lf 102263641767994) (lf 6241624077) (lf 6241624077)) (node (lf 4094124077) (lf 9298122885732774887482) (lf 4094124077) (lf 4094124077)) (node (lf 14564384919) (lf 1022431477910601798) (lf 14564384919) (lf 14564384919)) (node (lf 16980549861) (lf 7969822198936891752496) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597603) (lf 3277079) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 981884780365135902) (lf 11745468587) (lf 11745468587)) (node (lf 14161600707) (lf 1144052852273938516) (lf 14161600707) (lf 14161600707)) (node (lf 6510288977) (lf 6789077437138304417806) (lf 6510288977) (lf 6510288977))) (node (node (lf 43433863553039) (lf 3391821) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959233624260750) (lf 8855274919476792344620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893197963) (lf 1022424876948422668) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 8117360107336654782484) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 963870386017198214) (lf 3375485) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 31339772698647) (lf 119858847760436) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901350691461164236816) (lf 1022413883442593828) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718415) (lf 8117360113933724549152) (lf 17114718415) (lf 17114718415))) (node (node (lf 270353) (lf 126452897726548) (lf 270353) (lf 270353)) (node (lf 139100906021045) (lf 963882476215369804) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709622509721) (lf 5534689831825006821388) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577650871) (lf 8560280138883256778800) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1368199) (lf 3162407) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 1135019264605519902) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1026932878649892996) (lf 8855446081551400173658) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 8117288046444081840142) (lf 827491) (lf 827491))) (node (node (lf 3288473615) (lf 3473749) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026328720) (lf 9372026947921477763116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121509793849541) (lf 1022425976594284558) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056429) (lf 8117459186528457113620) (lf 2056429) (lf 2056429))) (node (node (lf 14563877015) (lf 117656804573214) (lf 14563877015) (lf 14563877015)) (node (lf 135802505322647) (lf 8412634131997808754742) (lf 135802505322647) (lf 135802505322647)) (node (lf 8855378520966094717072) (lf 1044959919260631078) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919587536) (lf 7674701306558673305632) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 8855446073854818779212) (lf 4228243487) (lf 4228243487)) (node (lf 68725987057755) (lf 8117243009348296425484) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054703836) (lf 8560181066288524214332) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1384581) (lf 3522863) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 1144031961552699422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899528773) (lf 9298185957018279116896) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644005) (lf 8117423154432903200782) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14027071633) (lf 3473755) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 1144009971320127534) (lf 12550824099) (lf 12550824099)) (node (lf 8707854107422429315212) (lf 1022438071625023508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 7010510428015306260502) (lf 8389501029) (lf 8389501029))) (node (node (lf 761889) (lf 837765197128482862) (lf 761889) (lf 761889)) (node (lf 101717040857240) (lf 125356540198966) (lf 101717040857240) (lf 101717040857240)) (node (lf 64327672078421) (lf 1022425979681292348) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023651) (lf 6936768495413189017636) (lf 2023651) (lf 2023651))) (node (node (lf 88859811120685952419553286) (lf 17046683653) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 139650796044470) (lf 8855419053356566134862) (lf 139650796044470) (lf 139650796044470)) (node (lf 8389369941) (lf 6936768482219049484300) (lf 8389369941) (lf 8389369941)) (lf 1040481)))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 11677319198) (lf 12416524455) (lf 12416524455)) (node (lf 3825606689) (lf 1144034160575987796) (lf 3825606689) (lf 3825606689)) (node (lf 17114554575) (lf 8117540246923703418892) (lf 17114554575) (lf 17114554575))) (node (node (lf 5167521805) (lf 3547567) (lf 5167521805) (lf 5167521805)) (node (lf 105015240155279) (lf 16912449566) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663051) (lf 139654889193596) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 8560009907512451268628) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 98966046916740) (lf 3539307) (lf 98966046916740) (lf 98966046916740)) (node (lf 103915996881045) (lf 102266661453876) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040714383) (lf 1022420480244023328) (lf 16040714383) (lf 16040714383)) (node (lf 7449927759) (lf 7010501426313609642016) (lf 7449927759) (lf 7449927759))) (node (node (lf 4228128799) (lf 1135009369739460666) (lf 4228128799) (lf 4228128799)) (node (lf 68723570860085) (lf 9298140900131284402234) (lf 68723570860085) (lf 68723570860085)) (node (lf 14430134471) (lf 1022435876628267088) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 7231970450385677025328) (lf 2023543) (lf 2023543)))) (node (node (node (lf 303109) (lf 3440925) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 927843783054671902) (lf 11745452195) (lf 11745452195)) (node (lf 55530505150531) (lf 9371927891819419615318) (lf 55530505150531) (lf 55530505150531)) (node (lf 12986944727638820388896) (lf 7305586271203111387150) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 81605370723237347941498886) (lf 3408207) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288719377) (lf 981879282807242796) (lf 3288719377) (lf 3288719377)) (node (lf 1679437) (lf 1022438071088152588) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 7231952420594004721684) (lf 909421) (lf 909421))) (node (node (lf 2214797335) (lf 3473789) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 125356405981236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 132505178595529) (lf 1022425978070679588) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584161873) (lf 7231952427191074488352) (lf 7584161873) (lf 7584161873))) (node (node (lf 15033704600) (lf 981902372551442437) (lf 15033704600) (lf 15033704600)) (node (lf 1135011022429913260) (lf 13690896460) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 119311374549144) (lf 6493920523659648335884) (lf 119311374549144) (lf 119311374549144)) (node (lf 1007675) (lf 8117414170323392626744) (lf 1007675) (lf 1007675)))) (node (node (node (lf 335889) (lf 3309863) (lf 335889) (lf 335889)) (node (lf 97318390292621) (lf 13825064990) (lf 97318390292621) (lf 97318390292621)) (node (lf 98530627489893313900199942) (lf 125358956118106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 6936768483318561112078) (lf 1859779) (lf 1859779))) (node (node (lf 5435957261) (lf 3424599) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 8043591159733843034158) (lf 3959857203) (lf 3959857203)) (node (lf 114912724033677) (lf 1022399588717477908) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056431) (lf 8117540251321749930004) (lf 2056431) (lf 2056431))) (node (node (lf 12416458905) (lf 131950321729566) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 981884780365381686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728595) (lf 1022424879364341808) (lf 1728595) (lf 1728595)) (node (lf 1085498367650955440) (lf 7674728328156437577760) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 125906229502117) (lf 15301910628) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576148511) (lf 8855473095452583051340) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241869909) (lf 7010483400919983849484) (lf 6241869909) (lf 6241869909)) (node (lf 9335178535360133824700) (lf 8560280145480326545468) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1646737) (lf 3473717) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 14630469662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416069) (lf 9372026976508780085344) (lf 5436416069) (lf 5436416069)) (node (lf 8707908163813707907236) (lf 8560280120191559106574) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 172051) (lf 3440993) (lf 172051) (lf 172051)) (node (lf 31339638579237) (lf 9371927869829187059758) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920481182758551622) (lf 1022407285433204758) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389500973) (lf 8117360108436166410262) (lf 8389500973) (lf 8389500973))) (node (node (lf 499725) (lf 11678031918) (lf 499725) (lf 499725)) (node (lf 1531963) (lf 139650191573046) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632900) (lf 1130524465366270012) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056403) (lf 8117396144929766834212) (lf 2056403) (lf 2056403))) (node (node (lf 8486322021408760414342) (lf 1144052852877934716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228358201) (lf 123159127523406) (lf 4228358201) (lf 4228358201)) (node (lf 139103053766861) (lf 8117360102938608271372) (lf 139103053766861) (lf 139103053766861)) (lf 925793)))) (node (node (node (node (lf 1138823) (lf 3260687) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 981883680853491742) (lf 15637749925) (lf 15637749925)) (node (lf 11806195463340117327904) (lf 15301640276) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 139653010899150) (lf 6124985643284297842702) (lf 139653010899150) (lf 139653010899150))) (node (node (lf 774698310208405636) (lf 3342661) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96218744414351) (lf 9371729710346070769708) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107553867) (lf 1022405085738827788) (lf 6107553867) (lf 6107553867)) (node (lf 13282160193960214593576) (lf 7010501419716539875348) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 84022336846697872777953286) (lf 3359091) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 8855364995867386429492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843434573) (lf 1022424878290599968) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 7010510433512864399392) (lf 7449731119) (lf 7449731119))) (node (node (lf 4228112399) (lf 981897977524863054) (lf 4228112399) (lf 4228112399)) (node (lf 8389107765) (lf 126456320278586) (lf 8389107765) (lf 8389107765)) (node (lf 16577650839) (lf 1044959922616074328) (lf 16577650839) (lf 16577650839)) (node (lf 7986798679) (lf 8117414165925346115632) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1351813) (lf 3440927) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 1080966172666970142) (lf 12550758539) (lf 12550758539)) (node (lf 97926090784102505085681668) (lf 125358687682646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272273) (lf 6493974567954688507918) (lf 15101272273) (lf 15101272273))) (node (node (lf 783705509597364358) (lf 3539279) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 132503030849709) (lf 8486484153190006341676) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132458639373) (lf 1022399588314824718) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 7231970434992514236436) (lf 892971) (lf 892971))) (node (node (lf 3825410069) (lf 3383707) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091735) (lf 138550545711156) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579145) (lf 1044959919126413348) (lf 132505178579145) (lf 132505178579145)) (node (lf 111225344864161882050265136) (lf 8560118000500578123808) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2617548835) (lf 14362001413) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 12765696388745191374922) (lf 7231790286609372577804) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2056379) (lf 7969876246530466807864) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598057) (lf 3457325) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 131948912214046) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 9371981937213971415130) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930162274341) (lf 8117396132835138928654) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 9731956877) (lf 3178841) (lf 9731956877) (lf 9731956877)) (node (lf 3959840787) (lf 100067235512366) (lf 3959840787) (lf 3959840787)) (node (lf 130306960629957) (lf 1022418280415428628) (lf 130306960629957) (lf 130306960629957)) (node (lf 1859755) (lf 6789122477532624715798) (lf 1859755) (lf 1859755))) (node (node (lf 745503) (lf 783720902088310828) (lf 745503) (lf 745503)) (node (lf 1515577) (lf 1144014369366638646) (lf 1515577) (lf 1515577)) (node (lf 14698602707) (lf 1022421581366280248) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 7969930276531855818784) (lf 811059) (lf 811059))) (node (node (lf 8412526040113556504708) (lf 15435874309) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216672799) (lf 9372026965513663807564) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332555767885) (lf 8117288045344570212364) (lf 53332555767885) (lf 53332555767885)) (node (lf 17114783935) (lf 8560280156475442823248) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 7379454317793767374980) (lf 3473719) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 1144037459110920222) (lf 34637904994319) (lf 34637904994319)) (node (lf 7047094345) (lf 126459138850916) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 7010438369321756573716) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 9371972905825460846638) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448523) (lf 855766399216762902) (lf 14027448523) (lf 14027448523)) (node (lf 16175177933) (lf 8117396137233185439766) (lf 16175177933) (lf 16175177933))) (node (node (lf 4093911061) (lf 1080962875541815348) (lf 4093911061) (lf 4093911061)) (node (lf 103916399648939) (lf 113262180548666) (lf 103916399648939) (lf 103916399648939)) (node (lf 48934106488855) (lf 1022435875420307518) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 7231952430489609371686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2751782949) (lf 94563637493790) (lf 2751782949) (lf 2751782949)) (node (lf 4228325425) (lf 9372026966613175435342) (lf 4228325425) (lf 4228325425)) (node (lf 138553499295962) (lf 7969822179145682452492) (lf 138553499295962) (lf 138553499295962)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 3326229) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1144013269854748702) (lf 1400875) (lf 1400875)) (node (lf 13356277955) (lf 1135039055815114836) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800657) (lf 7969660050658608447502) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 918828891648401540) (lf 3260743) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651750) (lf 9297969755648862617644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698520779) (lf 1022418279878557708) (lf 14698520779) (lf 14698520779)) (node (lf 132506789388489) (lf 6789194534027151147028) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 100615582834835) (lf 3252619) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424645268) (lf 12080283700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 101553310987325458780586000) (lf 1022438072430329888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194287) (lf 6936768493214165762080) (lf 16175194287) (lf 16175194287))) (node (node (lf 270367) (lf 1135020364855738446) (lf 270367) (lf 270367)) (node (lf 4094074925) (lf 139650460008506) (lf 4094074925) (lf 4094074925)) (node (lf 103971162662587912732344344) (lf 6124958620587021942796) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 7674728336952530599984) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 319495) (lf 3178789) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 112155823800350) (lf 33538393350157) (lf 33538393350157)) (node (lf 918844288368394372) (lf 9372026971011221946454) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961569) (lf 7231844330904412749838) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 927837190347636870) (lf 3293521) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030833297) (lf 8855446056262632734764) (lf 132503030833297) (lf 132503030833297)) (node (lf 100344827939107644646129676) (lf 1022413881966198798) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 614443) (lf 8560136008302017871892) (lf 614443) (lf 614443))) (node (node (lf 5973155865) (lf 95666571690014) (lf 5973155865) (lf 5973155865)) (node (lf 135802102669463) (lf 102266795671606) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353737) (lf 1022424878693253158) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 7969840204539308245024) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1351717) (lf 1080983766396960858) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 8855419052257054507084) (lf 8523341883) (lf 8523341883)) (node (lf 1126020867820241098) (lf 8117234002149041668108) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8389369917) (lf 8117423179721670639676) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1384583) (lf 3408175) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 981902372551442462) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466154191170060422) (lf 138553095848026) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 8560136005003482988558) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10805715085) (lf 3342681) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 8855355985369596788782) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 1022424877485293588) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023323630321834) (lf 7305631311597431685142) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 6107389983) (lf 1080958477495304236) (lf 6107389983) (lf 6107389983)) (node (lf 101717107974313) (lf 119858981978166) (lf 101717107974313) (lf 101717107974313)) (node (lf 14698569875) (lf 1022435875017654328) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 8560262115688654241824) (lf 2056437) (lf 2056437))) (node (node (lf 56628540203047) (lf 16912449541) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866543) (lf 981897974504915022) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321741) (lf 7010510422517748121612) (lf 6510321741) (lf 6510321741)) (lf 8523849825))) (node (node (node (lf 9597722763) (lf 3359035) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 1135032458745249822) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564270279) (lf 139653278580836) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 6493974571253223391252) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 945853788350218387) (lf 3457383) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 103916265447603) (lf 138550143057966) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027448463) (lf 1022431474689376278) (lf 14027448463) (lf 14027448463)) (node (lf 15906676909) (lf 7969849206241004863510) (lf 15906676909) (lf 15906676909))) (node (node (lf 6241624097) (lf 963870384875814966) (lf 6241624097) (lf 6241624097)) (node (lf 1126003273486450858) (lf 1135009369000935482) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14564384979) (lf 1022431477776384068) (lf 14564384979) (lf 14564384979)) (node (lf 8389566517) (lf 7969849215037097885734) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288670245) (lf 810743593928343582) (lf 3288670245) (lf 3288670245)) (node (lf 516145) (lf 14362001492) (lf 516145) (lf 516145)) (node (lf 15101288663) (lf 7231979437793722482700) (lf 15101288663) (lf 15101288663)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p30278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4326144828f0701431e38e85310e8d431638f823107b60a9a7bdc06300ce0b027bbc71b0fb53d8e01b80391ec63dec32a8f76a1871c6434550c185c20d3247bc91511ed42fe3d987b7051e0fa2403c91f100e016284dc5252136016284fc059213e071285ec8f5124224b285dc28b03d942e646b88219246208285bc8ff11cd42960a790a4923324ac48c875a9037249440d49cb8fc21fb44e550b588e216922e3c5c721692eee60285e3177542d62e885cd175542ce0768118a16342c48598bcb0b963052859c5c30b8a2ec2858cc4b1786175c60650af828e0482856c54100ed21d64908874953f0e541cc8a9ea1571edc1d950a98f06246e490891b0eb5204e4918812a14f0f9c14f480f9176249440750a581ca01da851c0e700ed42862a0874ca13f2104402509d8b4a202602c880911b5426e403891f1179274e15f807693a327444e98076a133054c03b509784b20eca84ac2b721271c7c151509195a216fc36f855f0aba08b41148028a0c30ba41739060a0d31ecc3949068a11f1ecc3ce87210fb50cbe3cd832ea10342043ed48cf9242233a45ac8f11169221e4478886a0af21dc47fc91511fd413e155827ea097152449350498f5e0ee482549358f6e24d2821c64920ad3fc606d80b895a31b543b885be865f04541974a9d889a19e249ac3790eca1f22431c6f50f91123e50e90430dea123c3db87e70f9a2cb42f687dc9003177c37880911fe116b610c836c891f28742d68ad10fca2ccc38f86f50fce2cb41d48a9d04621eac3db83cb02ae2c9c30085ff0bda2c6459187c70e261e4c3b087870fa61b7c58f8b2f126a123c24f86eb10022c5445285e50ff7024421a84be8b5b28742d687dd82ae2c9a2d6c5ad0fba413c1da45ad8b5a24f43fd88630fba28741e4871507522a74155822104fe02a43f39049163116b61e487150f561f4c3c98b230bfe16b2831c52b0a2125ee24d84de8fbb1f74593815714391f764bd89791fb6418c59b85bb0b8228741e487150f561edc3ef87dd165a2ccc30085ff0bd62c645918b1f162a02a424887930efa1bb43e98935127a20043fd892711661f0427a83a3089a2a74598822b0df2193438c86dea0c725e44bd8fdb0bda16b27edc7b703620dfc7ed82e705d2418a846c5550b6d422e404805883631edc36e8235046e06c2484c909125622ba844c5550af5421e34286a8a10b200442850838dee1d1a840c76b06f1243648686c0a0ff1be4836c4a520d924a60cf81150152066a3fbc7f7125141f611886de894f129c46748e1926e238283dc7b7046e0dfa83cc06f00e606b283bc7ed165941d638e9014a0e716742bd45ad8fce2cb22d4c5a900e616b281fd03f10b90b1e10d82c085870b1c03682c29dcf04541ea81df1dcd41c60cf8edaa0df1be41da506d8e3a1b7a253c9211275128e25384a3005119f6324867ca0d7126c82f506987be1f6a833c3e10fb54196326865103d9241e40089070d81216645688f110b123a637c901b04ce0adc0f647fd8ffa23a2471c92b11c5418e25584a900514186250849d00513f963278651005122ae48a88aa8dcb17c47f245178dca145c24880910979417e3829014a0bb154c2e585b690cf192c3c386fb0cd91ffe3ff8866a0b7100c19548fd924223f282cc22504f90d9e1b386c0a0af113433e505591fe2454468505381c20b22828c6c111ce2454486504f875241363f08b36a0970b441b950498c022cb2823c8e1126e2292822c15306d9410e3f28b32a083238481fc937124d40f648a8862a077218c48a893ca07307ac39281ee90132444404503785ca1ddc07e834e863f00dc10581b903a90c5618a8765063d40d607281b4812f00cc12c8096a06703e407b8776a0630b6c1bc502f8e3e027c04b86f7010608cc36f502d8c761d32815c57f0b0a1dda814c035029601da2c9c6850902164a813c1b903a60744812c78b0631408e0dc81d2a0430c6418a878b042e1aa280fc049084a126c22d501d808e089c11481eca03708341058266a0331bf437b86a6a02f140c212845a9fb33f6480b846108be13ec20f84dea02f11ec23e84de9fb3140c7ec50158f6e08ac36f501182a61234808501389361b7a2c9c0470b254046023820f00ed403e1138705201b127c36f459383de009c22f458f8b26163c3bb500b829e06aa804c049090201da7adc7310e6a3d6a803c2590595401612f8ffea0073ffc04c870504cd400606f81aa9fff00cc04b4841924a21027fdc20b1ff53ff60a781b29ff7011c0dc81ee9ff3011c10681f09133248c44c424983860e7c1244ff78f621bec3c387c887af1eac3ca83d70fa53fd62458076922f22a43e08927100221fc48b83730d7a1d6a454c6b10d6e1d6c1b9891b1242220a3fcc0f5021d09262f284350f020244323865f11ea1fe442a88a904923fce35f84be8a9324dc43f45438a8601bc2a44ff18a2a124425e42498de209227f7c2db063919ae325866a9fdb209448f88149fd71e9c3bb4fe98f6a127c2df4fe78f621c0424f87cf0ec616fa7f2c7010f993a560828e94911b1ffc4464fe3927222064958880849302441244fe1859e0dca1b3c92b12110d961b3807106c93f7e3d685530b9a16da7eec93712693f6e2df877506fd06c62df855d0abe00a20d7c1af00d606c27ecc42508c51a96035807105951a8e35180750d49) (ReplayFast.packedGroup 6 0x99a8a5c423087d129e253857aa293107c22d51478be2447a8a2c7210f3a11fc2468688a28711240898598a28308440f5513f91c616da89ec4371112016289dc6fb0f0e1f1a846c435211944e6012845ca26f054c2d95135843a1a9a899c21d0d5544c610c8362a25f125c2aa8901116a234c27a81930af944b615182a5045e07ba895c579119e2392894c23106f1449e819810ca1031ba4840508d8b9642344785041a0821f02892c6ef0f81448e08d912190421fd288fc7010f8d446e03f80b8a233173c85245c58b8a1254482510b8e0217bc3e3510381ba02f286ec8b311cd43262aa85d1092a16da85dc21303b142ce10d86a6a14b154c848c4970b6d42362b7889711c9420621a865aa0cf1b9c3e0505d84361aaa827c0db017940be11088eca04f107c22f50078142413a478c49511e1400e020911a9fc31ed48484929878624a248bc7a9122d3f66021911891d3011c4744a9d806640ba49bc037204d22a601990028d671acc454492b8f2e2a72492c7b32101248e0248fd89243130c885491f8f56440a48ec7b321b924563d9906692271edc86449118f5e3f82487c03d2165243602390ba9217086485249058f5a4232478c7ad20b9230e07090068cb7191c32d46798c9219e20e3c02f038d071601781c4887300c421c4437806210da21dc0310875024e0158092823700f408d4119807a046208ec03d0239045e01e8116820f00b408340ab807602aa057c03b015d02b601d80ac816300ec05841e3807e078a0f2c03f03c9078601f81e0887b00c421e41c9805e07220f3c03f03cd1146020845088a70104229444f8082113a22ac04108a9214e4958852914f24ac453489f9256230a438c93710e122564888894909b244442648439222210a40bc911102d2276488889e9097247c4254825923e2092447c91f113921ee447887a90b7223c42d483d911e20f2419c88f1065234e47888d2919323c446448ad91e222b241dc8f1107523b648a890c918b2454489486d924221b244bc92111892226444889691bf222446f48c191122302451c8891145224e476890490d323b4434484f91da213a422c8ed10891fce49287f2908f249444947f192461fc2406c923108d1d6e48e875a8d83243c360480b92161b0202cc80d00b1201640580589007201402c47f590060162006c7f500191fce3f9800c86e71ebc1b947c18f521f023e9c7ab0fa516de3d685b68cbb191c32e465f8c8e197a124c6f10491441e0219106a1fb1be487e50af808a42ba7bbc7b31eed3fc60218ff0a187193486150ef8dee43ba875c6f721d54256113909490c71ec44315039808e40e204bc0e1012d1b963d886e4a0631edc81850178092405a811c20b2045164e108859283d7011c0f541ed808e07b20f7c04703dd07ce02381f288bf012422f44638092118a22ec04908b9116e024845a88c3012423047db8f661f6a0f8c04703e1074e01b81d287031edc1c045bf8f6a16fa7f3c5ef1fcd1f2e3d887ca813b00cc04e409980660262215c64f0855043e01a810e821700d408540bb808602ea05fc043017d1a3e326868e8ff300d43fc4123808a048a092c045024904a60228128824f011409340bd808602f205bc043016d02e602180b8813700cc04d409f8066027a086c035021904860228120822300d4088466d8c9619b2338c64b0ce11a36326868c8d17193434546898c9a1a220e8c03703a1076601b81d883ab00dc0ea41d7806e075a220c039088110fe01c843e888b00e422244438072110a223c039088d0de63db837886f71edc1bd437d8f6e0df21bfc7b706fd19be325866e8ce7192c33947cf8f621f3a3e6c7b10f991f263d887c88f8f1ec43e351098086442247ac6f911e92b463da8ad0a0cb011c832490992121b023f8c7f10019447631c85aaa23711a484d5119816e021404386dea22f2bfc1588c88884f117c32784270eed44566e181691ce144463bb80ff2221444e36b8237046a1ddc2acc5590ab600a27e4cfc91e7a189c79f4fc98c5a18ac7e451118dae1b540448fe4a21f3dcc7c183271dd544368868f2b08223c7a886c413082a3e0a256c429095a00742b0510b89ee18cc2a2510981ba13e4883c0870171441602180470541091637581c30489440e38887910fa544062098f26a1ff124428a84f0a1fb0afc84250fb882610540b18de4a1e73d4432a8f10978705440da4bb1a1e62ec42e78bc29d0f3a2470a84ed1d0d43e6022804706a93b766ce81691c2938fe71f81931db943de2f2843521e143d677281931c8d43ce2f285d3181943c676181691c0943be38e852b0e99421638e85350e9919ee32487110f32077c33d487fa10a21fa876c86f10af245442b50eb806600e429c84e89fbf125c7ef50e9833e33440b48c96a1cf18e40d94f639cfe05a46e4432b87820b341ac86470e221e640ef8f6306561a4443d867b111e240a872c22520913f861128fe09c733b5c0c98e38a1c7093436f50e18e3a14c43a650df8e321d2286ec3dd1eed22ce48a88b2a1b705840b48dcc90ab070c42a50d58c8206d282bd05721a9436611183872091435e3d5870d0fa523d60198037056e089c13448558f06191c37582ab04420e4c32e824511ea248442a50d5859a0d6419550d38da61d32868d03d1109433e1d8826c90bb24dc42e50cd8c8606d2865c1f71a8d)) (q (ReplayFast.packedGroup 6 0x484a91cc0d9035548de2b580ed020d13a627486c909c148d626e84cb0dbd48ce173823506fd48c60a4810aa45f19dc0f1522d89d647d2809c443087e1bf4809522b901a0784914c271016d489e01580cf0fe91626340858908bd1cfe36586dd09c91ce639f87390dbd07060e0843aa44b1bcc35452238c7a1d3208ec05700a613b40cc844f023a4886451882aa43f15ac20c8436963b040417a856b06362c7290ec075243701cc1b551cf80e2473a90cc1170012078290bc6c30da2139290acab10b3a2ad2909c705234148463498c38a41f11b4403520d80ea0b220f4c7a50e4a07a4345520b8d921b7413347cf8e061e243e75209898a135436f4353840200bc01e813121150d2e1a9876b0695481e10e91b0a40b04e407685770235480e27e80ba8627085c01190330626480633381d486670cfc1998776a3ff19a422151fd89f6117434c8546815f01e405751fb9e5a104479051f98b06116a8fbc665088547d603f80d7017147be3b9876706a146fe04080e30131467e10981d485f30b341ac82f8a2d303947fe502782960c1c1b64c6f80fa02b2291c1f903cd147628e80510a4530fe23a8d929863052c18e4c218c96193c271847b088530466c48d450cee365a5fbc0db051e42fc7ec4845908a201234bc8930d2d2fb619b8bc7828a0daa595c47b204d2bc60db81c495c7095c0e94abf99d60bdc69b48cb851e036c16048c987360e2c1cb8a988ae30cd41459168897b47842dd8ae30f6e170425e85ed0bde478c0d78bed0ae231bc6088bc7165630c408283950796067c3c9919f0f8a0ea45fb8abf0c9602440c4882d1fba1f4c8c9870720fa2bc22b8d1e1097a2b8c5f685c10bde478c0d288c907060ea43f38c2117ae2cd461f8ac70f0a04142ce8551012215c40c48833119523268f18ff718c61f9c4644c63845622d48df4beda3c212f42f685c115c617bc0d791e30b72182c6318c11178e2cac082819f072a467c3e183a917ee2afc325809122ca06245b5882d1fba2fb28cfd1e3165630440828ff71d062fdc087822b23d9318e2f687e718c545963db82e11fd53a1e0a68110991b08ac1be4c63a3be31ba62ec15122ca16aa5fbcc11178e2cac6318249157d23266108bd7166a31ec1248ac6916b1d941bf44bda3c22b8c0ab919f0c6218cc31a85eb0c0217fc8f785c1191a30845eb8bf7187e067c62e877d0aa21bb4248883b115a22d446488d3097a473457e83c70e2e02a40cd84f50aee39142b880bd02d2035c6ea44bd8922067c5b5879b078604548fa819b0afa12f477080a1089205a409381411d0d47d63cd83c3022a066c276857ca3e702440c451f1815236728cfd19f23df1f8464451cd85c247328f6c2e906fd467e571919ea3d7167408285510ae147a606f809ea3cf050c09351e581b202f2391c7230dbd476e438886aa3af035c04f519387b2307e38a87d295c7307c8f085ed0bde16ec307860d15c52f860c98e3c95c746dc5b583c3035e067c3db85c123c62b8c39483df0462249468987c50dbd2b8e0cf8ae3186230448eb8b2b106e0e548ed4b1790da0bea571cc3b022a1e6c5718be123262c5a8f1c789074e0b6c3e491758d960dfa571c79b022a0f0c8f18bad15c645d4494883d116d478e2ce907311aa233c41e88ef033618bc054851515bd47860ab8c58a3b721b48e1c78506b20b3408282fa983f055c60f860318b1311e1e191c2983f31b462391b716d6183430787ed17ea30f48ed81150f3620dc4679073183d464e2ce855120e61e140829192988f055c62d87ed188d2fb6637918f17d9477e3f38c8aa3bb1c4c8bdc7930fa5317649885c10fc231741ce917b0bd630845eb918d8efa46328edd1b716d624a457d91d987be08c4834876b0701475e5f6892915e10e8e1d191258efa44928eac37b06fa1dac36987daa3a70b841ee837aa3a31ba432f51cf80d60b228e6c3db239708c41c051c9892a12fa8e3c1050ae54716170837ea38704543cd91bc924b0f7c49251c18b3a30728dfc70307521f22407c80f012546de17083dd236e46e28dec359059a0cb28ddc3c7044245e28dcc7a107ba1f6a8dbc6d30701467e8cf8c8c85fb0e0c0df82fca36b1c0c3e451b380d6042a8d8c48d0d5946be8bd8c88a35b1e243e449158f421ca448a51ab85c607b28d4c6b70f81469e113826aa34b089c15151a38f161dda8d0c2270dbd197e21a865ea33f1fb463751438336450c8cec4970e2e13d28cdc7210d1d22fe054849105061b063ff86c090d321a445f5199a2260dfa8cbc7a30eed465637e878b0cd51aee35d85b6a32715c444f88cca32301fc014518f8e260f5a8c6c6ed0f81462e3769040a31304548c3c44d0af946160a08120a3070b6c1bf5181839e19b28bfc1df04f945f616d837a8fbf1f7c645517b99161f7c636502f8e2e40ba8bcc0a90e2e09fa77fc18b031e3bfa8bbc07500e216ca8bac0a90e2e43fa8b9c1150f3641ce2a89072a11304543cd859d211113c624b80a90e2e13c28b8c147024d45be06f84e2a2db1bf40e9516b8936184a8b4c20f03e1459e03680710359249639482311249459603781b2a2c7053c1b5516180d615328afc2db063145760a18120a2b7073c37f8672a2b31bf4221515784560de28aac2db0eed454e1bf915184620faa8a7c085017d40c61159030a29b02047ff41cb8396) (ReplayFast.packedGroup 6 0x468e16c91a2883f107c23d843ea6bb2454394908f24ea0a7a9adc469089d4d663d087daa6af0a6c7c65355a47e048a9a9c15306d50d061a083470eed4d466f392b31c9d4d3e23f845aa69b352c6a68191269748f4727534980fe035c04c4339899e0262198c33906621dda9a3c21720114d1610e836ca68707ec0fb8f8306123d9a907c041241d4d06008801900ed4cfe007801700ed4cf6819810a86030c2c1808776a67701ac03785b2a673246447d867ca3f3122427d91f8a27b010420c913ca66f087435453358102020c36f51ff890e47fa939c20b24e502b627680aca563064c63750b1883219dc228409380f212cc0494bbb8df24ac25d8c0d71ffd203e01980df00ed1f3e23780c9096601e4407852089f313e428086de8bbb0e141dd89108bb30eac3e745c788461112286c50d21622eec2ec85dd175114362e390b08a0b2ec42f385d50bd22ea2149c5050a1a1b7a144c28905261b7a125c5770231090e12186b704954cce31a81aca663199c18f532f828e161c091532d909e0792995c59101fa048a994c507220d4c9e285845a9feb03a47fa5325806211c484553238906133421f532180fa02aa98fc30d253d4c760b081651b654c6e3c4878703a94a0e381876125061f22983c165260d4c662bb8d04a037406c486834f03dd2afe55f8d70a62b10d46c24cd78dae4c5217bc045008e47ba179c2f31a52355417b8cd6a62f0314664531584da467c135531399a204e468e52f7825a03b408b4bd18c9a4b5c21a8bd30d262f42597c64b165d4bce9798d8508de364a865d2f7219634da988c2f715e14c3e09e813519c94c3619d81eea617035c984c07f016d4c1e0b18ca0a60b00dc019826ca33f192c328919ea60705342d952118c96193461d9211186d4c060a080f502154b360a481b496634b3459852ff864e2c1a179c2f319b20bc466942f385e60bd469552fd80e2073408852fb9ad218a46b552f989a60262618c36518620daa97bc20303fa3492422c84503914bd6018802f1a594bce23b84731afd427e0db909ea5e305940b08cd8a5df032c0698caaa5db136422252eb805a00c466f52e981b60a3c16452b5a56a32840ba8cd8a56b05dc95a52e7802e016c04c52e586124a4205dc07f01754ad60bd8c92a55711fc9555283a56a4a0c3b087030c621f1a970c1611a2d4b4e3a2913499c333842bb8ccea56b0eac95a9283253e192c3278761228e11149699291258e4b846838d1d1a46345c66886550ad6305a970c3ab256a4b1c941929f0ec2451c948816125c14b8e036806b06d94b86325864f088a33ac6698cdf0caa067c53e52df80e601d41b652dd8c821f1a96dc1430355337666e856b1ae54b660a48110a5af192c3268c1d25ab305c3498c18a56b4ad4969d2830ec21c0c968c6350f8d4ad695a8d0d25160964967c163193d4b363498b32a56b4ad494183a90756192c328864f0ec21c0c3e391470bda1114966811100e20754209864b1a0e345c32a8b9502b6313a966c64b0c9e1114946841304aa341c68b928f0caa2cba95ad2b50826348a95ad2b50c961934354821b25194ad6243848d00e60eac95b81110826334494792b5163d4b2e2348802a593120c95652c78c96193410e86a900e60db2948c64b0ca24a42435c54910d54b1600e8098a587195468b52c1825e046295fc895104d33f6020803d19f94af604c92bb803a043295cc7670ee219343278599254b13ec22e4893a54a224a95bc64b0ca2085c0ea52b59a2e15ac68e52b389fe47d2958c2bf0e994abe3168d7ea55b192c32784429127346c3138d1c900b224c40252ab8c9a193c2c1845ea553038c3a652a58c5618b46c750578f320f0433d81df20ad4a2626684830881477e3f791dea5074a9494183a903524a22953c21d0e914a26953864b172a193c0d78a3902ae2e342f78b7316fa111494452a78c96193c0d7815502b629f453785ef148a11149448a58a54b1d8438187c6a5470c9c67652a19a6e33ac17a8d62a53f052c088529da53632bc0ba8ce6a53705e40be8c92a533358c2078d52a52f34a432a8d58a52b364c39a8d52a527038c2a25291842a0752947cd0d1a0e0bd4668528da51634342088d0aa517104c20a8d4889270adc3a4442f8dd210bc24984bea51310d468b5287886a11346be52858ec21f1a941c3a925032e4493fc15514e949f63f28c72a3031e2c8c050878902421a404c8090b3d0a8e36186cb054549ee23584190ad6114c2d0889d11b5421e1089086a4f3107c2215277912a236a343c68703dd49d610781eea4e706e40e8527181c23ffa937c2e10f4a0d3a8a0c68f22821a22936c673042e19aa935c0e101d2138a8b7c0e722dd49a637b853d01be1392933c7430e7a1b7a932c0e5178546b610a81d8a31703a43a350c98dea0e9c8d64751a19217448c5474f8ea21b0c3a752638dee14e43a3492b8c9224aa930c1430245497e3ba85b903620e0292ec72f09dd496e0a28126a4b307b41a6525784260b0292ac2df20660c721bcc2e106f1494e25c85130e8d494634c87190e8d1d6e476875aa49f23dc473524d915a23e2925c7b30f42492616c8776a48f1e943bb5245837207aa921c52912f5490607381b2a3031bfc8c0501f84f20782391c45f08b6407c391523f81fa03ec3bb523d80fe035c7ff809923ea02dc91dc49b0e56))) (q (q (ReplayFast.packedGroup 6 0x3dcc08f8eeb00a619d43428f91202249ec7ca5011804a07047c182011ece08247cc91ff1f1e07ec7b986851f22106492386751d4240442d7815126cd40460e08f8304123e641008f67004607d40ea8663240207440fd8f73023e3bac02b805301d6007400c80111a9635342ba855908a64044451826b105604640c58f1f24ab054440752478382047c16f922386321d8c07f52078b5e16a40a892231e3e05e47cb50a1804607ac0f682e5248d4046011901d044e1a0c0f582e50eed19fe33f81ed0e3e1aaa19fc06b01310cf633486a88383070408f8eeb03ea009419f8f9126f60bb416f833d24aa3a84808831d23fe3e3c9a9881f8832015c029881f246e15ac329881d112a10ea808d34324aa3a8419e937b05da0cfc7c881c1023e3bac0fa801100460094185878b1ece4df40fb8f8f1ee6207c81c8f9502a640442469207214216ca9a1d255067a4dec16f833f1f22070408f8eeb004a4d0c18e875d0ec64d329a1d2551d420cf49bd82ed067e3e4408f8eeb03ea008c01286632686074a9a6cea105da07d46a58d4d0eee1e2c9be8f8f103e4d4a9a1c6f90e0a481c2228f95103e3e3a92ac33d26f60b7c0e081f50046352c6a680f9061a4d0c3bb8f730d0607ba40fc57700ae014c91b856b1032207440f8899112a237c92a859e867b4dec19f8f910382047c77581f5004600947cc820303fa3d9c7b9830903de3a8433a938503a60cf47ca934d0e0a4e1c9c4534d823e3bac0e0833f1f224dec17680231f32080c7b381f503fa3dcc0f5903906123a849c281d3067a3e54113826b22c63c7c9a6811f1dd6014c07580251a963534125817910463e5c40d9235246e4e262228f8ea6a74d4c7ca538780a649ee2bb927aa70b07040fa8f9904063d9c9bd81cf06d63e649bd82031ece0c24750806b029e3c7c9c181751bcd4e0e00e8ffea4ef49dc2cf537b83820d929bbc1ab1e3d1a1e34281ee867f07040fa833f0d0e3a848b19366a6e31cbc5444687838207d40118d4b1a9a052c819836926861a1c7b9433f83820cfc1b251a383d63dca19fc7630eba352c6a683010f163d9c0fb82031ee6421c7cc433d83ea4d4a0e0cd4d1a960cfc7b381f71ee60cf4172801d0046004400c802504063e640e0868526de15649bb41c19f220cfc7b381f71ee60cf41018f9905ca0c8408f8eeb00ae014c0fa80eb003a00640088023004a352c6a681c102a612345e385750ab2046c3bb882723ee22747c7841908a619d435491a3268907067c881c11f29495602b81f50832113c22984370cea1454354848b1f250706075811f1dd60c8402985770236208c423881b067e3d9c0fb8f73067a080c7cc925526e23e3c20c937b00ae014c91b856b03814dc60128d4b1a9a121c221866520664dc4750538182d2379a92ac33f1ece07dc7b9833d04063e6408f8eeb00a600946a58d4d05da49543c5830d1d4248dc7c7937d890e110a19fc321023e3bac02980eb004a0cfc3d2833d0f4e3dcc0fe8f99178e3e549b78f910aee046c411881b108e4df417683091d4248dc9bfd1ff1f1d4df602b81f50046075432986691f1e106421d856b26f74a7c750536f8902117a19fcd4d1a960b9419f936f26ef4ddc3bb53798a1602e29bbc11f263e03fa9b7cf9903fa3dcc19a8f8d0642047c775876301f2156c750819526de3e542d4816102da3c7c31f8f96a6e71cbc293536f80a6047c77580eb022e208c40d801d26e60bb491b936f1f1d4dd690f8f96a6e707d401181d103aa1bfc9b8866aa43f05a490f8de6a6e300749b7c16102d205b478f8de71f2e487e06f834989b2026219fc349067d2f1e0a987ce8693352c6a683131d420c8401282ed06020d842ad91ff1f1e0d247ca87cf891a16ba1a4c11f1dd6014c0758025246e20644109205022e3e440c98481264e393a19fcd4b1a9a0c4c750833f029e4d9a19fc1f506d9047e0fa8d4b1a9a1f3c08f8f8306760cfc7b981fd03ee3e649b18f66823f1f3c08f8d4b1a9a07ec10082091ee63d9c7cc8349243d1f3e0fa87cf1f0605145e3536d8032004424190a2a66312bc49bc0df01311f3e07a8ea10f9e050c9b347cf84123e640fa802303f63dcc0f786851f2200941008f671a963534341923f266247fc7c7841905da19d407a8ea100ae014c07587cf1f2a15ac08388191132114c2ba81268f9f00941008f6704123e646a58d4d03ea008c0fd8f7303de1a0c91f91ff1f1e199c1ab80f501f624dc11d86851f223a8424687cf26cf058478f521fa66248fa5e3d21f06d1047e0fa80f5243e0c5401180fb06321e2c0e9823b004a2f1c7cc91ff1f1e3e0c0fd8f7305da3a8408f83431f1a4d9c1fc8f1ea6cf07ec7b990871f2207d49b387cf8032004403b86ad101e0364073872d1bce393c7c984ed0f9d487e5e38f99243e07d46a58d4d26da0cec3d28f7326c607dc7b3536d828a07d41b55357a6ae393a9b4c0df1ffd2f1e0fa81fd04123dcc7c1833b178d487e0fa8023243e3e640fe82091ee64c347c1521f85da03d4750805700a607d4075801d1a9635349b4923f0f16487c354536b8172393a9b4c0f501f607d43ae8319028a0cfc1b5536780ae014c075801d243f01bc240848b091a121c7c88f931f2a3e3c2b58107103a225490f9365895e12cc04c8de6a6c703f4011923f060248029b0c1ef1ee54d7e2b5843f1f1d) (ReplayFast.packedGroup 6 0x3a8408e83131dd6024c7b385331bce060c7cb808d268207041ad8f948383039c7c980c1025a00f4016805701d611d4845881d020e0bb417a92e31f0502367508093023a0c4c77585331bce060c7cb812d007a3d9c016805701d605440a78f951f060c5417a8107103a210c04681c503922bc400586531ee607048438f90838311ac0e0408d80ae0234048908b264a11d47c78f93099a2c52132c2650d9609ba299c12d1ece015c075801d0032008c40780df1ffe05440a788a904763e547c1822705ea041c40c881d1042210c5788f7303d640741908685240a3e42189c01902c205a478f8de70286203a08ec06f08ca1204245848d090e3e447c98f951f1e04e408e430b89d613b49b5411d805a015c00e8d4b1a9a05a46f3923d0132393c25785a681273a840168057003a00646a58d4d01263bac08e830b1e3e050c189853302d205b46f38f97101e037c91e809909a6487c2408e4f095e3e4c7c78f910b4f032489e4533828600948ff8f8f0ad615b47ca8f97091a0d6e31f85b28627352c6a68139026e3e547c193630b1a2f1a185c1611d410c069a58de6823f4de4727411d81263bac012846506163e4408f8f8f08e211bc7ca8f93028e162c9a0845b0a6616aa049c025023a3e4408f8f8f012611c42378f9523f23e4a0e7c15101ce4d02049c11d1f22047c7c784811d4204b401e802d00ae00640118025039e16242d3806b01821fd4403882110220c041ad8f1f101e039c06c8de71f26393c049823b03a2074c16f90248603007400c80110046352c6a68313178e0c842ac830106d1169e096803d005a015c008900902a23c7c2d38827034e422a2d3c1511e3e054c1adc481022603ac012858308be4c9c3428e4f221e063408b41cf823a3e4408f8f8f09023a840118f9506b6194c0e781d10b4e198c329856b090204b401e802d00ae00740128d4b1a9a199c21e884711b2200c340825101321c8c2ba85a08d03379c13580cf0186089c7c992031c9d199e240801d004a12bc04c8de7096647f47c945a78ad604b401e802d00ae0064060805911be222421e85a71e3e05d46f380e31f2618a42d245a780d6203c0738de709663e4a0e7c35b0cce194c750811d1f22047c7c7856b025a00f40168057003a004417682df039e48dc18c881d112a422c21e80c1095e402404d814f1bce032c78f435b823a3e4408f8f8f1d4204b401e8113005a015c01181d505da0b7c91b881d2116488c00880c12012008c0ea8481004a352c6a6814f1e3e1aa406980c50d023e4c727830109fa156c22d411d9d420094185811d1f2a4dfc052c577025a00f4016805701d6007401184190ad6070491b82ed03aa194c21d8891108e226441080a5100507062bb803d00ae03ac00e8819103a2264410908b014b113c12580c109d602949b5411d861604741908ea1025a00f4089802d00ae008c6a58d4d091a047c7c784190b4e1fd41ad889903aa074c16f81c1221e408481c867508a61ab42ba86f9240d169e19081130032004401180c100ee054c0a88f83221e3c7c19281eb018a4d5a1adc65308320c84096803d022600b402b80230fea016444c8889087212bc1ad85a703de1a0e1b5910e8b4f123433a84530aea16ba1adc48d0642044c03581531f06443c19281ef03d63e3433a86990536114472784eb09da151c7c9430b88ce047c7c7411d9d4204b401e802d00ae04747ca848d023e3e3c20c831306b61a0c02c88890616194c21d856d1f2e18c42d385aa8617008c18581d48d07007400c8011018201dc0a88f1f01a603147c9867f9c9e13fc05c45a782a244321adc419091a00f402b80eb003200442ba811b052e208c4138675108e2274845844f018213ac03b81510b4e3c7c35480cb01a6194c6f38f93087212bc9494313891a00f402b80eb02a64d045e380c10aea448a185c2df1d4204747ca811f1f1e1064246812d01d6008c6a58d4d03a6070481086750d5a1be438c82970aea16a431b874c852f046c910845283830b7c246801d003200440118bc706161aa42ac9196823f00948ff411d804600949bf92051046206c096927b246e194c17681d480af008c0fa8057023e3bac0e08f83040208247b38f99052e120424684871f223e547c7811d1d42207c176835b03aa194c93d411d823e3bac0e08f8304123e6414b84811f2212347ca8577090e3e3c20c848b1f2601bc1008f6703f63dcc02b805303ea03ac00e80231a963534189868303de0c841a2811b1f1a209c08e889d1c9e113c27580b8852f07047c182091f3208047b381fb1ee6047c775805700a6013c0fa80eb004600946a58d4d0cfe03e4189875d0d0642840f7827106421e9c1a286a908be3e3432986630cd23e440ca8f8f0832045c4118827108e205c21c9321095e393c14b93491bce09ac25981d11f26042406e93408cff07047c182091f3208047b381fb1ee607d401180251a96353475091ff1f1e491c0ea92010ca6198c80881ef03da0b9495f90370eee19fc35587a7240d40de138832103823e0c0fd8f73023e3bac029804f01d6352c6a68769206e0a6c727819326423fb67f68116a57f07d40e08f8303f63dcc01181ef05ca0c841048f99023e3bac02b80251a9635347ca927b1f22163c9b7527b8ad6106490292bf0875404601281c11f0608047b382091f3247fc7c78ea103f6)) (q (ReplayFast.packedGroup 6 0x3d4775812f031603ac0118e4f06023e4405684ed102a223c4128451011e045a180c0af00623e3c012847b087e02bc0188f8f00f63c7c0b18de709b2047e0b38f96815f009402a80f701f2023403d8f1f01a603d4775812f031600f402b80eb00461fd44098821022e04641908575015e3e4408f8e4f18de4c84275827108b607ac039868284df11fc03b411f81d6015c02a80f51dd601ec78f802501ee03e404681631bce035c097803d01a61fd40578f910316208408c8575003a352c6a681670a1602647ff8f9708c602ec26e822709961c9436f40af80aa03d477580eb00f63c7c097818b1042045c1908813113202947cc802501ee03e404681631bce034c00c80110046092c0578f95029a02b472780d700ee12147c78419245a1142056c07d01590296012805501ee03e4046807b1e3e034c07a8eeb025e062c01e805701d6047c3fa8821014a04647c8857504963e540a687ce823f0094018802f1f1e47fc7b340a5890203ac02a80f51dd601ec78f802502c6379c069812f0316006401188131042045c08c83210aea1a1c22d910f09d640a495880d71c9d0236232847708d23e647c88d4b1a9a11bc23a8f8f023e3e5203dc05501f203dc00c80251a9635340a4808d1f2602949a0880f1bce01ec23b846f08ea11a47cc8f8f1f2a3e4408fd1f70b121dda03dc0f51dd60364727819300f600ac060803d00ae047c7c880ad02e220547cb880702663e5431f9302823f03d47758193005600f402b80eb004a07247ca81330fea204c410810798de0464275857508b502960378055029206d405286391f290296232806f011a3e4c02a814901ea3bac01e8057003a009409980a51f2211ec7c78031020e047c2ba811d2116236c0d6861d0c6a16940e0c5651f2d047e01880f51dd604cc01e805701d6046441388192115041e0c9811e814b015407a8eeb02661194037808d1f2603ac00e80230aee07047c784871f320294001810711322084125811b03260c8472780af017213ac22a410781ea3bac0998465020d029602a808d1f2607047c784871f3203d4775857702661194037803d00ae007405288d7244e379c1a48f970c3e168a0e0c0f51dd615dc232806f003a10640e088990616113a0e0c03101ea3bac0998107807a015c40c87f4811b01540a480f51dd600f402b801900220704073936d1f2a01dc7c7813308ca122c23e80311f323e442bb8419014a22443fa808d0aca43547cb40a580aa03d477580eb0046226441084530236023e19080ae811b007421b84af0132023c6f34055803a3a8421d826f1f2a01542b58f8f0ad24dd202ac43b060202940468f9904de3e5423c80551d4200b402b80eb003a008c6a58d4d062605a40b6806f1bce3e5c49b923d069212bc7278f8f0076422c401881d108e10f4083443ba6ce3a82180c0c1014a0064008830100ee050c78f80d3018a032c9a88f928603352c6a6843b06023e4a21dc073003a10ec6f380c12566393c0628f1f099b18ec0d6443b8182030c33f433988fa13f422d411d8d0211f47c980cf0192379c727850b23e902be33a867726c10296775803d011a3e641378f9508f20154750802d00ae03ac01186671f2215dc0b08f1f014a3e3c08e80c101be0364073920f0fea379c7278f93102a226441084ed015e115408d82710cee0c848d140a584de3e542bb808d1f3211e402a8ea10ad610640528f670caa10ec42388d90b4104760468f9904de3e5423c80551d42015c00e8025023a3e4c24183391bce060c7cb8641099a4d7c2a684410b421cb4329869711b904760468f9904de3e5402a8ea1003a2044039811d1bce0d243428f96823b02347cc826f1f2a053c7c18073007a11e402a8ea1005a015c0758023004a352c6a680cf0306489c8458f971042236c08d85a106420474192935f207207ac7c684c709ae0a5436f4811807a11e40168057003a20442b48f970692379c067908b11b606b430e85a28ccf3bac00e866700de11f423d8f931f1e4d9440c826f1f2a3a842b5803d011a3e6423c8055005a015c011908b100620744239237087b10f417686530caa07547b34811807a00b4408881b1e3d20460698810903700f40168819101218740d648199a963534180c0cf01920c02333cea102c2199c78f48118c522022333c6670aea3bac34287231f2d1a1601e808d1f3209bc7ca847900aa3a84016805701d6007400c80231a9635342b481831bce48f440780df1c9e3ffc04c85a111ae236c410908b02360324190811d1f2640e40f584c52425199e775803d011a3e641378f9508f20154750802d00ae0074012845b09d6199c3428807117a13ec9938f931c9e063478f87231f2e060c30f8de72662147a391c635035d1a16012868188b613ec9938f930192393a333c02508b602347cc84fb1f261d3c9b8466381c64be22d3c4ff0a67037405c435b8cee079a137cea126ce073e31c81ae839311fc0a885832239015675080552701070624481ce80ab3a840968eeb026e3e0c09c8f95026a3c7c0268055025602347cc801d0032008c06f880f08fe12142448f911f1e3e4c18593310382226445c872f0a41070620c90b108a23dcc33a930c823b050c0a7910e812713f405c408d9d4202349b39381003a006406f809901263e542b585691f1e13647cb4093891a4952046cea126ce) (ReplayFast.packedGroup 6 0x24aa916d24d245948be2ab8776a45b172c8e442e585ca00a2913c01d0215488e03980710d5944be0708fb89f0f1c843ce868a9d631134897892a9d5f3ac47578f86a4431b2436e826c8847108c910518191ba4604910c487087d487e24d84e4a01b1bdc80652138f46430a907d2e32015481e04886f1048d480e038806b058148061e3819f1d0a05a46e751fd9d7a37f40ba8f40a3ef238c42f51cb8dd640228d3c21905813ede0c081831e813ac67c385690ada3eda757ceaf0aca3ac28d1c22b05b60e941bf5031874a40c28ccc18b1de5465e036806b06d53a9e59b835916d9136e75381691bdd132626484db0dbd456e1ef91caa2b33cd40b18df8a2ab473c84c4fada66a02627d5cfad0ad63eaa8a9cfa91f0a1024796508d872a42328a4c0e1013d44fe361913d8da2137a88ec21906d543562428442a11b04147554aa187320e545505039a1aa42321adc3db06b5074681c81d1087d1086210843ea227454c1bd451f80b2230428f510f80de01cc0d550d582da059c73f508d9e4e05847534afd95fa423456350b19d6605a46fc50ad96720d645b744598092116401441078726041a851c14702454286352909981ca06aa7dcc21b05952bf615982ab15f915862b083f707f23c927c3cfbd1d6615ac7dc45619f0e0ff4799442988521582846c2b1152d421e3ba85bea0eb0a7c7f882a6a0bf008405c466d85ce0e020e8d03900ea121c0e8866c8cfb1c3c226912f0cf941761b5831aa07319cc93681d0a06f23fc33e4fa59f4a3a9c2b58fa0a04b44fc49c50238df21d32810d03d10ed072e11481caa03b1f84612501181ea048a804c717055608843604ff585521d3a7f6c49f20bd3e6601b8067006a01941b583148d83125c3609178848b0e4c155822104890de611583789f2b089c37c86de88b7120422d4f938df2129483a49358e0608ac49a4f918a7e42b245fc717117d3e3e32493389f1b1edc8cc443788e210da7b9c7b72225109e02484268feb11e43fa42a583260a92056c1fd01593d9e83290a09a9b16e47ed4c218e0230826a5c7812119207e099881e8c7f011431f445189a6114266bc4732161092e099824a861712a41854c6f83ee4c423f4c1fd245d1f7e3f487de98c712142d7433d842e0cf2625c4ff22051a1e245868695e307dc5784c058d8a335a495c70f12552ec6379925097570ea463143a38bce0e8a571c21315c5243e096890e921b083448648c38432230a48ec7a1123911ee03f8bb08417082c92240d788f649e205dc0d7017524de24292ac91bb1e2c8ad48d988f6452244ac03720451a161ee837885bf0b7c3424891856e469a447c19f1e55222624685b290d7086484c461f89161d1410d86ac861b052c088830d2679169630f85a49087038c04f42fb870a0bea19ec4870679207e2bb80f10235207601e8133100d206e03a806f05821c7c16541c783fa19540db81c690331c7416448118e5614423fac209027e201a382c6f90e951bf60c693208d2f086c7fa46878e8a4172342c2dd0051009e01381d28d0713fc06e85448d031c7424d867f8dee1b7a17dc2cf0bba21ac17d46678dda12542e884b88c7f050c85145a588de15942588437a4ee10da2d0c79f1eed16263db915489df1afc35c88b311fe13bc39786788a9b0a24270c0db1fb1137624884b889af11f422e44d5829206aa152d2b101e23fb214ec2a50da60a7213fc70b04fd11463da84d515a24cd208ec11d09bd113e8ac84e4887b138427286fd24f10d6e17091288627052408580f90b7d0c2e2ae85be81ef172407b4301980a179c62541c1845a022208fc5e90bce2eaa08ec7051ffe13a2083c1c31ecd03de2ea85cf182903ae0a283370241015684588db0b45000e02a8eeb01ea3a84001807100da05849bb40af85ea2c8a02bc0b9024e18140d94055800601c403a80550aea015c09980ae80af01542ba800300ea01c402b80af8b5e3e5202bc0550aee3e44012800300ea15d422d84fb1f2611d49938e4f09d6047401e811300ae03ac0c98c6f102a20944038117005e3d9c10a820b221d02b613c835a814b094436f408f8016071a02ac0551e3e000c046c07100da06aa03dd2090131015601e812f01d6062c9608827000601b402b801d004a05840b181671d42379c7cb80f701f2023c04c8f8f09a600c47c980d3011a422a001c05500f63c7c0018f93014a3e5405680e302c6379a052c11f00f63c7c0578e4f018a000c7c9805501ea3bac097818b007a015c0758025014a3e440b38f9726463e3c0188471264a1fd44138813020d029603d8f1f015e393c062805501ea3bac097818b007a015c075824b104e4c940528f8e823f01ec78f80af1c9e03140018f9300aa03d4775812f031600f402b80eb08fa12242418f911f2a3e3c1259325104d02be0018f9300aa352c6a680dd014a3e3c0568f95015e379c08f8823108e0c047c88419269211c425784d3038210da180c0dd003a009423e84fd2692117405d84c50e4a484c7ff411f80aa000c7c980dd015a3e5407a8eeb00f63c7c097818b01d6009408c824b0aea0ce47c840af80f6058c78f40ad803200440a6848900ed02960018f9300f63c7c0129323023d000e03d8f1f003a058c6f380af00623e3c00180d7011f059c1a48f96800702bc00180a51f32009402a80f701f2023403d8f1f01a6)))) (q (q (q (ReplayFast.packedGroup 6 0x12fc4528fdd0fa512ee3c48311173a087c45a43118d7e1adc10f878918461b0457a87610ebe08941118aff15921c7c37c900f1f2a0adc5ec84ab086a0c44905826b037e022c32f88f9115a4eac25d43118f12089457f86c104462b2415b86f90e3e087c18882692552026281bd0370af948de3498a84a05f167462046c18d821f8436087890fca3222360c6c1205e4fbc360923727f61fac63653fb8c124fea91bc7ed0d8140be8179401151140be57a86c10dce1ea49fd86470eba0554a008c1d173248dc62c8fdf092e239c8348af9205e468c5625237a8021b049fd8603246d50063f586c0a353183c5fc4eb18f2e3ac2360c78923521b0462f51a98f1232249fd860323511b063c48af519121b8c54793fb0c8e1eb4a008aff222e1c2c1e3940317f240243608ac9280f0894a02d1a31739500e30491a8a8031e243ae906927ff057c5ce53fd873a1f0285ec5e3210242f43e053fb8f124fe664593f78fd6323a9f7c7eb17e548de3f68c6ca3531fbc6384c17a46e239a57ac78b27de2bd462787e10fda31fc3018c6495eb1e2c9f78af50fc231fa57ad3ef0f162bd45f886090fda319257ad3ef0f16305c2e6875d092e1fac63c871b1eee0edc7ef88e70ffa40f445989310fda31943038c3714fa46a457a906902be2e528d4d3ef0f161de43ae8717015213d4224844d18ee1a3c0ed82810506102c8d447418e821b7a8fbd1f71fbd4fd637b907ca7e717ac7f453f18b0e16a29f7c78b0f1231f29f6c69318f92016938874c8d2b201434a53eb91e2493c8e853e98c0a40429f3c5d527a14f96154874ca7c70b343c28918a7c308340de828503d5486649e909f916613d2425c1f7213d2096412884b243101e603c80aaa4e70954939481981b6138440c80bca7bf31c43f08c72a7bb027404f914923d20074035810d20714f6e6e581831d014f661e18f2ca7af451c24f92bea7ab0e9c9cb507ba0f602729e9c01d00d604329e8c555212147262e991c8a7871bdc9e146679156199a83ec7b720f9197e3c0865ea6470e64991443988e610e27dbc1751f6d19b611a866ca01b1ed48064c218daa30828e8c78123a14d9e37b9366a3431ec48d050818f02420249ac3a9126944ce2469132963b0d5c58e53cf80da1ab226ec6e909b94f362e685e3177d4f2e2448544a7932204872535f8f3a4d7a9e3c53909ca13a490b849d26fa498a9e2c53924c61d3c38f9202a78714e43a64bb98bce17945dc511f8f12447a882c07322094b7e3c491468df71bec96f44dd886a13729e0c0a91ccd4efe34c866e8a2b01ac2a244dd8a2a1372882c06b0a8d242624889088d371be47ca822711ea0adc88287490e9a1a6c9054373844a0dca9dec2b70e094eee012810aa77308a40f544938df21c7c24953b78e3e1d229dac71d0a2149e63769278a7671e2443153b182aa29b2395c7b10e5544f637b8539091a121489e9262a75f1c7c15053ad8dea43829d5c5130e994ea61b783aca73b1c749ce53a781aa200a9d2cdf302c63caa9d1c22705410da6036806b06d11a6e10b8f9088af1a6c3d1871908ae1a22092c14102494e861cf8221055a481a9cfc22b05813fd624d8ff48e571cac8d0504b86e6412c3e053918e324e4258bc0390066139a470cb1712591aee49689271236238435d539d8a56420a9cdd23f025140de81b88d0a25b179c48bc391122d0a7614e821122594e463799390a64b122c2a241f1842207c27fac71d0a564c9406b84de8983024421a86eb11ee22ac42b90810982481c34885131fe94e662ab9164a72f1e243e553958dea1f329c9c0a1054d40ee8bc903b23254e4634c8748920f1c5c2488906a71f1be4134538d81b202e2172c2e305c929de0cf8a76a7171e2438183ab0f914e2621a8f50a70f027404185bea70b210c8a4874ca7031e7c3bb537f8dea1f1a7d8c5611f614dee01c80351d5d45fe11082ab22fd494681e9250a6f33f744285377806e00d418e5011828240428ddc5f50f990b5e47288f085ab0aac8dd41c585ae0b543f8883f0389494e3748435092a1c6c37a88f111ce23dc45590810d22494a9bac21922c515763d788810ab908be568822f0b7d4c962959325243d403e3da871f201d41f638f907c9f2b1c7c7ca53718f661ca483e520d80de48329b6c78922154dae1db8f7694d3056c53452f9817a01ac08846bda5f20e022aec6bd123108be2ae855f045e1b7a90fc6f70a56487a8fbd1f722f14d9e295849b09c54d96241844686f30ea41bc5363a32e3ff242dc85b11d544a61ef9128a6c3170c852535f8e421a228d0c703250646829abc485088d4d4e3c386fb0ce54d4681585a8a5bf00e401b86729a97154c6a55137a5be44da9a6c4ab013928461dd8a10a69706e413453438a721bdc2f5849f09c94ce645584b883d31a640f453318e3e0faa7b9c7a71ee54c9623d8510a64708841559206a6234cd404e491785a21df448b530d88f2015297cc22b07694b0616f87768d7b1af43ab8372922f154448b50878226076c1aa507587020df416d83b48873195421c42e784620e0417382e9210e1b4425584a920ea011c01452bf8ec616fa93dc1691bad49e624888ec922f1e6c48b5277808e0124347526d8dba09a292ac1e1109b21344135251878e45e2926c1551521491e03592c4a48b40cc087422f846608bc014523791fe) (ReplayFast.packedGroup 6 0xc6a41ac0f300ce00dc01a806520b91fc60798317061a0c723e8cebb0ada3f023c5c03f10951e261e390088ebf1c6c84147058c8e1ba448490fe8d834074613465f8902117232ec6f9112118be37b85390b87127c2f584de8ae7093c938456f9c8e18e473645218e261c5456c44bf81c20b1a079c56f01e512e638f82b7278510be7cb8e5d04ea3df20aec6350b7d05662f385e9175d03ce07987e102b20574079876318e62e7c2178c61073a12e49f98bda89732bd407986e702ba30942f387790f8224bc45586c1086a468c56584c101223fca217c15d038b055c548415982ba05640e2828598c2057c54841c58fc203ca0acc15d0f1212fc9ef80f30fc21b0438f815d0f161d843ae815917b61bdc29c849f0bd6498c9e1900d09be086c14280d7090e1a3c354415982ba3094360871f01e60e2c57a86e70ef2178c21a90bd0f821a4449788ab02b21afc11184b91596144c9de41598ef22bd40ae8c2501e61b9c1c590bd0bc61f0449788f723a2080c4968897086a14844f589e70d820bb482587590ae623dc8e888ab098205640b4842f038914860ae83bd152112fe0ae878927be03cc1c5815d0fc24074580822502ba2bd407986e70f52191c3bc876327e62f6c2f187c1124e241c3008bfa82bb057425f856f24fd13c6843857c897f03cc25f87ed0a420574624860f17dd12fe290815d15ea03cc37386c10ef213c42b78c491722170c5e485e3086a12441ce87c1125e22ac25f91a301222b022e1c71b14ea1de43b086f7093e40347f6907d073a179c10f8ac115e61f041559251125d15be3f680f28a43055c079815d0fda29d2278c15d01e61fb460941a5a406049a0aec77915ea03cc3018609034a067c0ae44bb9fbe173482041a58dce29645278a6f1fbe17343fe893127f90576360875d1eee0edc301860701e60574834891502ae30ac6058b8d225a2d7a0aec6090c0605740d2849982ae2bb20d2c603034a10ce0ab831182aa2e320d2c0a90d821d747bb83b70c06181c57a80f30dce1de448e81a505a7055c61541a585a620d447181a527ce302a169c19b022a099e0ab8b5e834b1fdc2f393fc82bb055c5f440f38f12099c64780f30c061e2425d8b9d01e6197c32e8aff0622099c6478c230d821d7463881a502ba31047bb83dd16da1e6c08a907311aa20f40cd80a9235105763c480f304ce183464740f38f12317c32f93ff0f12317c32f865d15fe0c443608267191e1c6c6118af501e6181c63882d31a962f6437b815d0c222fe20aec1a526c2239c45984f10a2605743a687472346480c44442d38cbe1e2462f8267191e181c638865d15fe0c44611859b0c222fe49b0815d11ce18a445984f082bb1d8c3ae80a926c2239c47588b3107a450a079c65f0f12197457f83110d82099c6478c2313c6277c3968af50ef21d746208f7707ba2db408a80f318e218245fc80a9033e066c41a88e3223103ce08a879b0aa61eb432385c30b3a06948448d4b119a235446788e3113e246441e88ef214a24142b780f305a6066c317815d093210cc3f880a31172148232fc789151d19763c48a8f0f121a543c48267191e1d7483443118d821e241338c8f0eba4daa133c78906222bfc1e487890cba099c564465d8f1212eca0242678f12099c5fc8a8f0cba317c1888aff0f562bd432391ca84cf1b043c4877915ea1cb44ef89e31846099c32e8c5f0cbe2f6425d8b9d06221d843af871d0d0241ac11b870526ce49c487747058a56126c38e86f70f161d843af80d70a221384877465d95ea1e24382831104ce1b0432e8c4117b21ba457f87ab0c8e1f4447989070c162fe23e8ca8f17b21ba457f87150f56308c32390810d22182c5fc8491117e23b40ed893d2426247c642465d8f122a3c57a870517b21ba4611843506222bfc38a82670f56191c3bc8793232624f449d88ed112e12445fc865d0bae15ba382c78909762e741888aff18461b043c587790ec21d7c37b87051f261a047fa82370c02182c2e08c71151e31043c99193127643bc44b92710ade10b49b347058f121d8c382849f0fa215d42df85eb0c3112ee3c484ba914b1aa43a7456f8aa215ba386c553086a172c2b94705988217fc38243118f122a3c188869582aa2e722b7c59d0add19763008c7086231e24188878904ce1eac3608af50c8e1de432e8bd90dd21a5462f8a8f0e0a18045fc8713092223b449e918f239a2db2382c7e718e11a566118bd913c6277c396865f892a172c2a986e9086a1eac32393eb11e2352c47388e511ee22ac4768897210212fc25c870d0ae6080c23b80cf02721a5232ec2310d821c7c13387ab0f12308c57a86470ec21d7c340900d17f2317c38984970aa6173c32e90a52062239c56486eb11d9099e3c4826706230f2c54742678f12099c564822115fe088c5ce821f0d721afc1888c5f1846154c2e78765070219761ed8b6d0f2a40943e942678f12099c1d28b9d0977055454742678d821e2425d8aff056e1d7c3b08f950e3e1be4611831118be154c35f86b7043e2bd43bc826704d606fc045865f17b2131438285cf0d2216dc927865c8cbf10d491691d089771e24a0343118f120c445ce84bb0cbe468c564465f8442473457f44bb8f120c445ce86bf0d721adc10f8c230d822bd43b08b6d0f2a12ec1d28ac904420f1457f871f201a2f6421a85e50122)) (q (ReplayFast.packedGroup 6 0x84483246a78c961934037806d0d4d197e326864f0cbd1a4e3268692983b4a646914693981a1a4c6434c0d8c9631fa5f9c7670ee60a3c146834c97df192c328825517a7084c0e94ac783862b1a5e4cd350caa360a5ccc4e508892e4627580bc96c71d34599c48b111d2cb659c810518492be657c862d0c563f5258bc7ef05f12be67ae86271eb12bd615d93b695e71b2c369874895b3323c3f582808fbf000c3ef8c8e958b4f7c3f387ed191d2b0607291a68bc3178407b85db1819214e429885e8d7b1af41bd4a898fc227824b6c2ab056625b2470c8e10f8129d6183836285cb0b947f549858e3a0124021849b20c515be2b7805d00c216ca2b7c56f151226222b7c56f0b9e261a480c7210f3a49da2b7c05d00c215bc4c286050b5d15be4a186370c62240431c80490086166c53a818b0add2a262ff88fa94eb06447aa84ed1eb124060248043008a3c1c78484ed1c6523ee02e80610b5d234e38e86c909ee1d1a2bcc55511f6240447188d327a218842bc49eb806e4d1a171c7a705c61dda481c099013e1be499a487b81ea4612137c04904dd0b4638b82d107721e6c0ef88ed11f6240c44087ff10f6439482d905893bf1b743658b1685f30a048ef82f918b2277c140861d035e06a43068c3b13d616a48e08f5c93d70a042ed8c1c93bf0a0417c8c590bae27ac5e945d786f212bc53a8b9905f2316414085df0352175c8f4847b013a027c255806b151212f435cd0f5265616fa2ebc28106f22b1404885df050206a453a8b990c3a2a240d784bd1bad0de653a8b990bae40c41bc86b891f33efc70181811d811ae65b58b3306ca0d6414081a90c3a2a240d793d886f3175c53a8b9905020de435c45d794ea2e6414085d707ba477a2ebca75173223e44ef44dd8bae1372141c32f20420a0a53ac155151127ae2f786b893cf076c9c94905892e241485b88ec93c73f0c75e856b1f9921fe2ee887f0489277e14086b98fda322217cc15715110a06544800305f2478213dc2810d7209ea13ec71104f923e660e8b6b27160ea41158b3306ca1a141ac908c85f30be42f688f919110be63018c8b15120f2c47c8c89151205545cc82f9125b1c0c1d487cc923f0e5474142f98c06322c2ff8c3b0c022fcc8ee893d158a2a2447c8c8902aa2e649ea8b33227631e43c181c3073e24ec4368857048a0be457c91cd16d524260828ec291f3180c47c4907892e4f4486e84f491f31f8464548f388fa117a477c691125523b63cb88f291ab03cc3da86d509564b023c8c79121ad22fe0b08eb8911f193432586a88dd31ba43bd85d10f81000e0019280884b039c7fe43cd8d1e1a2c212845a84fb0f3487281df21a209f242ec21703a51c5699a8096865b480c08840038e2a2d8c0018359117e2cb2001c8d511da0dfc11b86d70da61b2c1bd832d158221744928af3055606bc38a8a750f6e23bc596888f232e469c05b8907000623e478f4907865a241c560488f8f6e0cb45608a750e2a06bc46a885d124a2bcc15588ed06fe1b2c36986d711de2cb444789078736478c638488f91aa223a477c2ed07260d947c18f2b09c2063472a48ed865a2b0442e88d5124a2bcc15581af0e2a2d8c53a82e905b62cb41b2839306b23e0c79592030316048477848d58e2a2d8c45f8b2d06b20d9442e81af14ea23b41968ac10f6e0ed40cf8d0d1e5a0f7c1ba815715e631241558f1d05861c6c37a84e1125922fe42e871516c629d416d915b15e60cb456082ab044223b40ab8c490c1e2fbc8bc860d10ca2354619485d90ba22fc4778b2c917f4f7c639832d15821c545b187e518da0bb41b2835910ba06bc53a88ed0dea067c7968d0d02ae0fac1ba8c490e3e41f480684ab179202740488dca90bb31cc38a87e518da444c9ef876510c51c561968ac1239a2bcc1558a7511da06bc0cf871518da0b0c79083dd24f91c5653a871502ae312238aca75033e0cb456081af239a2bcc47687150c9a2b446898c6907ba31cc48f893d10ae4f7c99189068e2b22fc53a819f065a2b041cc81af239a2bcc155822105c223b4484838107ba31cc38a89df201a2f24903885113c62174803892c93c71bd49ef492da01a0cb43db86df269a24b24efc7190e3a31a45f78791207524b61968ac10f6e1b7c80684a517922fbc04891f0921329d40cf81af065a2b0457982ab11da1edc36586d3046e0dd4790927109c2480471e93010326242245fca75033e0cb45608399035e473457982ab05c21edc1bf8d0f1e3e1b2c369823724e2138486d8e3b117e064c9808ed8921329d40d79070920f17bc5e448f991f203ac0909203221923e620988f9232e469c77581911c9d23e672a81911de123b64768c73079629d2477c3a727bd23b64768af3122a23ba479c70f208523be5b183c314e923b61e38a74915b02440e18ddc90f308441a54685a3da043a196c32d1892055c53a432d8d0a0ea48d18a7518e22cb40cf81af27be183c5f788ad0fd631b448e860d16c60d9461982cd06b23cb43cd811507be0cb4579887911ab20ec49448ad878e0f0c45646858d0a2eac9ef468584561a145b191a3165a0d941ac8395111f29d40d7888e917f067c0d78e8291731c541e487d2916b1ed491743678e1e1134324880b06ce23f4457925d125522b6579891516c52246639859d1885212e1c4839d174120f60798037006a) (ReplayFast.packedGroup 6 0x2a4c0308069159a23dc8138b03a602322a47bc16311ed2b363b387710ee61db43b08c970826100464f8ca5204e232c19b9110958305041c386c50ec24b4255fc6cd0d8a1d8455692dd0e990e1e61d81af070e2ab636686c50e921d3453bd28d109708745994387835e0e1c61d884b0e8a348c0d48a76909730ec36686c510961d1c549c21b111d212e0d78c3b0d9a1b143a3848d101b224c001438782824a0c75d8241070e303440681af18e606a49648c78901b05049418acb0c96193c3b09147184a45242228bdb086a0244653438798761a4436286cd0e8d0906325865117a508fe037864d0c9601b43548c3b0d9a1b148c5806f0c9a192c03686a91d71073636686c515821d1a0a0c80d048227bc11f81cd028230ec366864b0d8a19443a4874704322b8c560836102962cec1c38abe901b090411f81cd18761dcc325864d0ca21d8410e92c70d5201bc240848d15262b8c425880d0639212e36b8773204e0dfc3b387712602212c67a85991ad6359c2bb8c4495270874784430980de14dc04c4241839a30ec0a082410dae1dcc184821d204e0dfc464d24d173d0c2636686c506120fd610c87488613409c18443af8dae1dcc1bf884a870f038412c8387075d090612083f5047e073461d8e5d01c2203612c86c1a34e47341d943f582820c261ce8d70848308fc0e68c3b061209021c3d1cd234d0c2618481cd043a30ec366864b0d8a193496386a916660e9403791cd234e1d32184c1cd043a08fc61d86cd0d8a0c2459990970e990c260e6823f1876090610e86cd0ee6192c36286510ec24b1c599831d15c61d3211fc1cd0282193411f88c906be09041848387067a1b021c3c6510c96073411f88c906be09040e98c3b060a19740a08d7107ea0e1a360c6d50c961b1459984e3173e40741c58a928613194432581cd047e23241af824103a60c1461d865d028219345d08b0307760e1c19e8308870f0fa46bd4309847e2e84328864b039a23241af824103a630ec182865d16060eec36286d704d60d844f789d3061212343604241839a08fc464835f02821b5432586c50c9a2034624902704821aa4599848709c62ab45668ba117ba0e1c6508d65096635a2556c6d50d8a138c5568ca11aca35a42598bda955b0e2c1cd8aac848332cc69b8d7104822b341c58aac9893203411f88c90ee61d8418e823f07652b064f48f91158920360e6823f11920d7c61d86d70c961b14326826d04d20c1c15b880d0d52121c2468b9f16020eec360c3e90d812a4e3be8c7f17b61b9c85e46c19aee3374360480d98761b5c3628269056e08fc46481cd18da08ec1768141064234dc6a390cb15e206dc41f880d03c22a4c19b8d7b078e0eec51e4a938ece1dcc1f48354919307340a086d70d8a4a4496390cf075e31244648d70847f08fc179c19f152108fe8e681cd028230ec325864d05e608ec11f806f266e1b343628d231582039c3a5423f8476469c11f83b5060a402c52ecc971a1608f4683423fa016325c687823f1a150bce0e686d70d8a0bcc1c1839d072a2b3459d826d04d60c2450f8cd10302325a179c1cd05e6287c32d4a4983a60c141354a1f829e426232dcc3b0d9a1b1481681ae85e707340a08d231a1e2b2c1d292c6839b3e0c9468f83039a322c32d82f285e3341c68682f11a1d0bce3b08773062e1fe41798f7d1675196e6458f83039a050461d83831e0e096463883a50ff2196c8748a1e91ef05a4668465ba51e4a843a286d50c961b1494d819f15262a043bf86e70f8224bc47b865b085a138c52490bd14b931c661d8f07039a31c27f5c20d20c93c1e64581cd0ee61d8478383b49893192c5668b3b17420e1c6248d2a9f073e0c6458fd5828642627e0c2a107d13e0e61d87670d9a1dcc362874d01ce3e0c96d83509f071b3432586c50c9a1d343a4848b04221aa26a5cd491a5208f464f4b638d9a1b143a642f789161d220e6cc3b0d9a1b140e6919f256e1d220e6c03705ee30ec3b387730c9619443b081cd16c6084c0e982b720ca0d346a58f8d07d13df67be839d1a1d3df61ce84131aa92d8e61d86cd0d8a397410b8b62839b30ec366864b0d8a19445f781cd10ba1d220e6cbef18761b343628749039a2fbc784c6cd0d8a2d8a635c1a918d51106267844093a7192c32880370426274c0e9458b8c9a193c2c5845e9a97322c3b98761233e2fbc80883189a4b349432a8d3e8283192c63f8d4b1d76322c4f482f70d2230ec36687730d8a1d845628f09233e2fbc109831902823e443a34f099f06323c6a587730ec23c2418b8d2b072e2ce2784cd4b1d76322c61d8a911e122ce47be83b49f07352c75d8c8b187606fc7848a91037e2ce40e18acb1efb0afc3fc819f25b64a3a784cc8b0ee61d84783d301063531c63b38773056e0af412c906518e20d3275dc6911d7330ec72ec6cd0d8a1d226a5c69118761b3436287490432323c3488c3b0ece1b343b8864b0d8a19343278747181a27b456289e9190e14c47c8853f24c611745fd8153028a11045ed8599203a4a1c6214c8b8ece1dcc3268651069e24348f74c79a586341a63ad2fb1a1d31c636b86c504d20adc1f44c6d8dae1b1413482b7057a4192634ca93034231d2624cc8103862b3261dc64d0c961a8c56ccc3305f21a4c30e864b0c9e1d8456c8c7f228e3094222931517b530ce58b8002984f))) (q (q (ReplayFast.packedGroup 6 0x119454992f28e6f4b6c67d470997de101c6b2469380fe49c233cc07f012d196e0fd832703c119662078d1688f303140688cbe875f1f9c63242f38fc231f2123c2111665069e23c818b031a32da0a0c1a7076e1b5c0a08773070207320eec043008e0a9a0e6c3c3077228f20a0c14116dd069e0a08b6f048e2b1412381dd27f2050428e83af17de19640d386cd0ee6192c362864d0c9e1d8432d8747218e14fc22e8c7f160227b464382b705722b2c0e689c916720bcc18d81490c79196e32c8b0103ba2a4c03981410a3a0ebc5f781a70ee61d8432d90ad08260c6c84c887b1325196e0ee8a930902091c9fc8745034e1b546ab8d5d1ab60a3c660881109da2fea28ec64d0ca208340f742b5932634320eec1410cf20ad434983e7075e050433c82b50ee6069c0ee864b0ca21d8459c83a50cb6307442e831b15222b2c0cf851c8dd72a440ab8c60856b091c34882b48a3b0c3c43d851d08f6297426ac0d909a9147636686d70c9a194415081ef00da01c40d5847999da064c65c42b58d9a1b143a493f883bb19340a086510dae1b3433c81dd054207bc038806d03560d640d3928b1a19077615a8ebb03b90ad60d386d50ee21934543835902ae067c62b8d0d02ba06ba0eec2ed048e0ebc32c86790dd60ed414d81a70c960ad46408a8106b2067c3f581dd035e343215ac2ed048e0ebc32c86790dd60ed414d82cd0706069c3c18709056a06bc1ac8d0d18d21b9c23c42b585da069c1ac81dd8c3a08ec36b86c51a92358c69c92b703ba09a49a491f5095e14a42758d5d01aa147443482b48e13091c9fb46eb85da091c1d786d70ee60e041d846938d9a1b5c14f89651af519e632c8b0088f3059c0b088e0848f091c1d78693074e4a0c32c86cd0daa192c32686a308f235ec5808c7f173e2b2c64382f90dd643643cc8709056622146a988ff118a0a3c33c8737199a112427685130a222fea123c9cb075e1a4c32c83a725060e0c0d38b01173e2b2c11190d9110a215c41e89ef0c9631fc37586d50d8a0aa43a28a93048e481c243808b09c62f6a41ed28315960e9c5cf822313da192c63f81a70ee620f41c186cd0d8a1d843a4874715ea0aa45f782b92592481c18d8bdb082614dc60d814900ed272e1d78693034e355c1d389ca8d271a4c4ee49ef8d9a1b143b0928d0e9a4b740d749dda5062b2a349c64b2506069c32881d713ba34a432c8b3914ea355c4e48693152e27bc72e4a978c96194494181d7034e050436686d712ca2a5c6a5847b05412a5e0d389ef851e33040d3864b1502067c0c98d0d1faa33ca349c64b2506069c32881d71a522b1c1598d4913de069c3498d6294eb2bdc0e18a9693df1a9c7dc49dd86b22ce24e8c175193125963268651042207ba1d7c3af034e35541ac8141034e2ce43b98d550c9a1d8418b83191ff625924e5c14107cd0ebe1d789cb25062a824e5c39d072a2cea1d7c9cb0f720eba4e5c7730dae19641bf81410c9a1d840d383171ff61b341c48add17424a0c12090a693274a8c684496590f6259232cc64d0282194413881f313260f9432c8d3c93930d640e18d289327050413886d70ee60fac1c0496599ea0c9c69d4659990e2dbc0ef8b00834f069c9568141243918f631e8d1888f31a4c17c44778cb211e423b8d8e8cb330fc6cb46578c96193c944463d9a1219dc69143f588e611e46c041a792ca05041fa81a7029629d21facad915821b3436283f488bf1934328927484df1934327845f0c1611720d3c9650cae2b6456081410d9a192c362864d0ca21d843a38749243a08640748bef03de19643e39163034e054c31e89d11a4a31e46358677135a09bc0d489c8834f05045608ad90d8a1b343a387490432458c4b28bef0c9a19440f790cb0ece487432b87730eda192c3b08c25223a04ac0a292b9084e31fc67e92eb132631e46c08d7d19f618ac0d384790aee015232cc64d0282194456086c515b21b343a4821903de25945f7921d0cae192c3278c250cb22b1463f8c87218e264c692867708ba35f24d6cd7d0caa34ba4b2c6c50ec225943e48ac4932719544c1cd330ad6334a4b8cca7195a15ac64949658cb22b6456081410d9a192c362874924c608645ed911d22c6052c6128c7f086a345c2068b348cb3054c56c8ac102821b34362911d0e91195e5608d8515b2050436686c50ec21d2490e821906ca195c94187c9060e458c6758d230cb2365c2b58c248cb308645608153157e05d4659465795821b1456c86cd0e9208640a08747243a03a46c2864b0ca225c424981d31a6e27740a9898313a227bc4b286590cae272c1cd9263132642f44d649dd95821b1456c86cd0e9208640a08747243a3614326864f1b2e2b141b590c70296051422e8ceb1a0a4ae46c6856b0aee300a4b8cac10c9a050432886c515b21b343a4821903de351c3a3921d01d236144b8902919d6260c6cb856b16ae2b9a4c1cac10d8a1b343a4821902a607324b8c98313ba077c4b84c45860e4a7a61dc56b19d52b665608ad8983731e46914b359ad635942b58cd8958f31ec5638b3496af306c0ef8b56981b105468b4bdd8c96193424592d2959b05149a080ea95831934325821d0282486c3544abf81c20e1e99f8ffe847f1234549414182821b143b083870f8e18cc5608c3b02820e1c55f86c50ec2451c11f9283013e1f2436687470436) (ReplayFast.packedGroup 6 0x337a10ac04323210796326864f0aea15dc9b78d7c826b04d468b80030016337c957862b03c906b626985fc826b002c66f81490d9a192c362864d035a41e48b380e501ce1aa46a78d7f026a3612107c627000507966c081e189124c0a0e4c0f51fc906669138ffe8323052492041378d8a1d8462287c8825b134c42141018d8a4a12058c64d0c9e23ca029c12f260233ea005c00b1ab202c46a78659035e18d402940b18162002c6ac864d0ca2038497087091a7e08340f78101191606640a184cd1afd04060c8800b1ab204044088d2d05ea072409b802d0c9a194410681ef0642322c096908b10fa0d72096c64d07ea04b46c286871afd064601f803b032107260058d59020208141008d4f102234b20ccc00b1ab2030406a80c9019e034c6a78cc5194e345c384807f1a7e0a3405b4191998a34fc0a9c20d051a419209ac74b0e660be2096c46508ea11a42c58d8081db353c2088d588167104c6ac400b801602c60b48ca68017002c97040a3807e149422f8d3e8017002c0718ffd0c82014e0b68d828017002c6a78053181901e637e8cc480a7402c06f8ca7035e060c029405781be402a005c00b0f31014e31a8d828017028c0588cc50432002c42080531a7e01e401f8057005a192c3288ae301c234b40fb80b304b20b04138807d2016345c09a818d100e205405540b382d63592058ca1f1a2e02c433c81771ac902c650f8d17014705d465340799afe192c32880d50192033c6a78cc5194e19e457186931aca34b411d8c6e80a7015c6bf820f20ca014c06a80c91a9e0a34662405788ca02ca029c05308be0cec67d812d066a35cc292802d2116209c2b881c880a7083c832827108be0cd46b9833b19f6192c3288053104e205c02b8d4f051a33140cc80790162329c27584ed15c635f4696865f0406361202bc45f066a35cc32581ff1a5a0c7c18283f11ac9002e411800b00a7117c19d8335064233ec6b9819525ed002e0168d3f007e014c02b8cfb025a09040f08803001606446bf400b801634fc02b8cfb025a0904016803f03c2200c06080ed02a609c406088231136122423e848b1b0235f46c2824b0aee19dc051845517223312005cd3f00ae33ec0968241005a00fc0f088030182014c0c8800b1afd064606a80d31a9e4dd468b400b80ae078467d8d3f1092226c0a9848908fa122c6c08d7d1b0a15dc3f486770016114a0a9cd3f00ae33ec0968241005a00fc41181e1100603b43b387730eda19343b081531b024ae42138d7d049606446a780d11175054e69f805719f604b4120802d007e208c0f0880302a607942ba86370b5507960a9890f0322353c06890cd1a2d0786326864f08ca02cc4258d8508da4a946be40b38c9619340f240ad84320a3c1b188cb23460f8a02bc057015a353a02bc14500a634fc01f802d0d9a1b5c326864f055207e410a82a102420074225805700de02cc06c80dd08ba345c6bf8d7d026a4b2a02bc053028a07846b986d70d9a0aa410a82a1024200742258d3f03f200fc01680571a2e04d4291880280af051402986d70d9a0aa410a82a10242007402b444b8182035405c84ff1afd085610a80c1019a031c4628ca6842b34fc0fc82150895148e23283f51b0a0874566444b9a7e00fc016864b0c9a112c40184650a45112e0a281350356345a10acd3f028a014c01682151b0a0fd439b81391b02161c093421580c601b403782a90d4e2d8c31f8c0c83cb4cdc97941e1815a07261ff8d4e815b08640a2836b00a734fc22583371ae60c84424864b0c9a078402981350272345c6c081c9265e35f400e80ad1b0a123499b40ad815a19dc66281e701b248a20f0c3371ae60c84424802d0c96194441e82410d2e36141fa873703c206dc6969291042a074c18290311aca079466280c7018623820f2c64d0c9e0dc45cb86771afa142c2ca846283c3407c0f281e1198a19dc13880bd0a1635f234bc83d066e35cc0a28045064200fc424821d12ca34b40db901f03c233141388273016e353c007807f267e329c23286971005259610e864b0ca200dc03b8b3308ca35fc40180cf01aa23866538ae31a9d090602781f703f207f46968d4f1b0a2fbc5ee8240907b0514022864b0c9a01bc41e81f703f207f46968d4f1b0a274c89a483d818201bc01f864b0c9a200c291c3f5266e3612225c3211a7e00fc4248823005a1d9c3b9876d0c9a1d8467d812d01da4bdc08d85750322353c0fc896511c201bc060883d084e200c6628d7d04ea112c2914965825a03b408d85750ece1dcc3b6864d0ec201cc0a984271b0248146be483d8ece1dcc3b6864d0ec201bc06080dd084e20f440148e191c2062c68b48e1836618e431d8d811afe11d49d341918322331406d818b1177402c68b419183221e6650f8d168ae30864326865103de15c4832833b051a0c846b98cfb198a066497b4737807e07f44014525807e00f469f833b19f509060808d651176103468b814f0b5a03940a78d7f0ee6192c3268761063a4cdc3518799048227ac246872d056e35f46c086270a4a13ac276904f19891c260728709064e1cda384c0e503b61c240d58d2d06ae1dcc3b081490286337c18d91ef05ea2c2a462d30919891a5e06780c31afe3314021869690d3052484c483d9afe11a46be43f588ca0fd4236858b8b1635f2408c7730ec22fbc18c919e8f33)) (q (ReplayFast.packedGroup 6 0x3ff46ae8c8b064e06cc0a48ce310220c6c2b58d3105ea2c1a0d1c207015e033c02081a31a35118e32a8b648347034c0d142078182034c5e18206834705440d14437801610b432a8d25252e0c9c6774207891202bc06680c300820304005842d0c96193465c8d0b00860d2405181531a1218f4103886b006e306c4e6420799da19346868c8b064e2da2069c0af01a618dc06780410c72346a069c0af019e0104005842d0ece1b3436a87710c961b143b080d30b32181c3028141040e197c2718d1b1b2618d43e3874708ed034e057804101a610dc23e84cd08c618ec67644cd8c76347223ec00b085a1b54362863309cd118e30e80cd0186010402680510016192c326863b1972342c68c80a302a610642bb863d08a62ed461a8899086a235c2cf443781a602bc0678041001610b436a86c509c6346c67f8d871b1e15dc31a8d8f0016364425b8565174d034e05780c3019e193432780b108c6142c66440af992a02bc65480d3086d11de5e882f281a7010464b800b085a1b5436292ab0c6a18ec65684e7195e32ac258856501a628fa22ec47d257110de0578ca90c9a193c22e80b1086e118a22ec0af19524aac0208c970c9a193c83c845d257210de2858cab01923242069c0c1032a064c6528c910692142c65580bd01aa0a3c64e40af81a6002c20c8c950082325c026842d015e324423b8cab01aa32740a98c9b09fa133430e86350c7232bc4b88cad096215dc21b44fd99263254005842d0ee61d840a781511022327c645897119320c6c17a92fe899b01040d18c9688ef010464b83f38c7606ba057c0d3192a010464b80c10192031c6558c9d0c760fcc0da8c930ee61d84039814f02a24ae44088c9f063602bc64c43f3819232ac0638c9d0082325c31d857724ca32b2069cc950082325c0698577195a18e40208c970292068e06081b281a7002c20c80d31956010464b8149009a030400581a3195e16948738cac8347052499940d38082325c0a480c10999010606980cb00820314648815319364bbc0518cb3069232a433b86d70ee619340d18ca106fe2e5c1b883f28347034c0658041018a32440a98c9b25de028c6598349195219dc005864b0c9a2fbc64c8655034629e21f9cca501db0a3c62540d38082034c06084770c7e19e403f8d6901da0fcc6ba44d980fe03b223cc04f01820ca491544778ca201043258ae3018a002c32680a32566333465d865508ee2434661818f14f911de06292b306ae331c005804101463334328864b15c632ec32a864d197a19dc63b435789f6081a1a4c4fd040d0c7e005842d135a19dc69242078c9a193c26b40ed851e02da051c48b0881016692a81168083034423c869701a64acc6a8400b801624dc005864b0c9e4df400580ed0c96193c97680a3063e016426c8203008207d41038349256a2fbc4e88cd286931b5c32586c50ca2349c5249290863f0164020800b01da028c325864f25da18a4972820302c6326202cc00b01da028c325864f00b24bb406bc1631959016600580ed0cae028c0ce88930016192c3278571001603b432b80a3069203b4005865708ee010426c831f0146035c0b18659014604f41ab870900b2230439b40d781ae002a39bc00b0cae4dcc6554709805a00bc015870919251966343833b19f90d26060863f25de01fc1a444d989b218a639b8cb289b3002c07680d78c96193c9764041801603b4325864f0e6e01049768cb28083002c07687990e6e028c32c865708ee192c327844501ae12bc26c8ca9195a32ac020862901a61fa49808c93005a1d2a3f4cca9008232b43b387710b3232542bb89b700a91e663b386d70ee6192c362864d0ca207d43cc82070412080c0fe8d491a5234e40e98bef10224c0480d479983ea19343288d63040a07ec1008d531a8e34dc0f78b0310211d2e02c88c126e50c7e18f800a8e6f058c05140ed80164b24076470999324b9464f40ed8016192c32786c501da1b545cc46fd82c2339a353c16702ca35b20f2c07f08f60adc05b41c9808a0722076c0a300160794076816708d903b6076800a8d2f03440658c9c8d2704f40978d008d0f010401f8d4087eb0fd46c54659827a04ec6af463f81a64c5a2d5c7670ee6193432881ed03de0a6c1a7458b9b2e4c646c64571895e1112292c73105f1148e10e902889071cbc94a446d8d8a1b343a38d911b321cbc17c44658c9a2cc4597445f82921332225c63b03211106325864d0e8a42ca19dc33b08bd0fd66ca85771a050d8e3df8d0e8497037c125435d8e9a1a8a18fc64b01ad02ce3b887670b32362c0598d94860b18ec920424b8c722f0a120c149200107de366864b0d8a19343518a930e990796325864f09061102051c00b2592028a09accd11a3e060c64b40a38016028c88792ac8147002c49b80a281db192c327937c8147002c95684871a46346c36686c51126028a059cd991a0615dc90840798ba2294a029c5cb0bc629c2005c0531b06002c66f8079003a05c40b98ca71aca311404b80ec80f3014c0058cdf1b0648c40b38d1680a704d402986351a2d014e02981350c6618c46bf8d8108ea034c03c8d811afe11d409a861d0016337c36686c50b464c0467d81e51b0a028e3a3872f050101e605988d71026237c0058cdf01464b9469692f500b207d40fb81ff1a7e353c832828d04e201e2029c00b00a6) (ReplayFast.packedGroup 6 0x25e408282ad132210d424a870d1d8a231c3979338855b1c0c0478063006600dc03385f113be0e4a07fc0d513d2180c4e0861d050226a42e7806700d202b4356808f00c600dc01c82c512c20ab407f89910be2114c7d086551ed103fe019803901fd118e37a871b0e91117e319874c88a700d40198df11d52060c7d344518b96494a06ac451151202b43f287e7006a00e417c8003139e0e542208991135210d42f28249020a25847618eb707520352228ca890fca1f9c17c897900061bd407990c90f8e03564c685ed01a911062f890ea887312d47cf443786ea1b7a1c9c2c904d10de6379803700724efa14bc2cd052d0dc64b180ad12b90c0637887fa81631dec3a840a78de619ba047c0a701620c044c88961063e023c20c40b181622a24053836b00ce01941b882ed06da070c01a803713520e4c1118379131a041474981e307f60f6c74b437985da08ec9d44371932225e410383a7131a035418fc701006600e418f436b815a273a18fc49f0bde139a111c9a9006a00dc74a40a7860202b44e780b1014e258447a87e506f1029e05389a9086a019c032836b016200dc01c831f0446078c4bc81c31ed9088e053898113521e0401a8037056a0c544c6838321b2088c44285e50981029e4d48371014e02b44e7897913821e0421a855311e2172c4728897238d029e05383a7083327040ad898c86e310642f28370883302c42f683918fce000a1b8c0ad006a00cc01c89cf086a3b0c7028181020a02447e18979075625821b1c43512110d2621a81c31ee10c7e3f285d686032a2405842f1807a448a15ac2db10690abe3798672852f191c85442159d1605a46ea4207814e3e620f1c97906b226020dbcbe11db5068e93d8e8c81ff10d40488de881ef43cc7b040b1816227a2060cdb302c63a0a058c0b1135203044c680d38006254430180d28183263406089b90c1a03564a880d382be2702060c9151302030486c896111ea2c5a060c59d122a26043cd85511106233c2bd811512a102c68ec89e8811f0ea404740af8f4e03cc16c88b4815b1e1c37d40a781e60b649bb408f844e1c0c982407f808e010c36e86d1054d01f632a808f087101461e583bd15b9013674380f32679012e3d887b707610036127914c801300340048041035e33b2004c041001a33b4004800b085a1b54362863b19fe032465b93490c6a137a006c00d009a18ec025404f8bc203dc180404d801a0024026800b085a1b543b886c509be47a49a492830b7e14146c880c9199501360068635009706bc006c00900821dc436b87730c961944028800d1a36032406a8cb91a1601fc0a9804d08f62b8c33c80ff04760dfc056929f1a1e322c17882b507222c12006c04101e2014400480c10ee21dcc0068019003a03fc7ff804b1a16029c03e848b0a460abc020800900a203c400687710ee603fc060801d1ffe012c68580c71972029c683801900fa02bc68481b70692346411d804f1a1a0ad432d922b109e20fc4148af1103e0bb47438d1c80fb0104005842d183601f2057c48b042240a42d540a7803a198c68f825f06c501f602080090ee21b5400e86630b7e347c32585e70baa301a025c01d0cc6347c04b8108801b0104004864b0ca2013465c80c700fa342c57180a31a0e012c1ab800c809719443258ae3001610b40518c1b009a069c01986cd0c9e011c28e8feb0052473451a839102b6343c535825908a2210a006c00b0082346420c8d230096013c0188d090c7a06dc00687f31146212466b80a703c501460048041001610b432586c50ca21d8405780b1009a32e40638d0b15c6028c60d80512506210c26987c6816302bc02080090182002c21686d50ee200747ff86632506347c2df81a3016212240698c1b088229da058c00b1a3a11742b280b1180215dc68c41a3808200743318d1f01823ffc12f810982e6343a069c64b18a2172431b8c66815f010400480c10ece1b5c3b98d1b0192035465c8d0b02a611ec33c8d092506343c1bf84d91a260d541948371168102b60208d0702a634240db804f01821dcc3b082ed062e0424578883f245611e419080ad1a2501460d3864b14fd013601986510c9e0852004c0af01a6002406680411a16030496680cd02d23352004c2070346117405880d3015e0104060800b085a192c32680a3063e0024190851d1ffa33b468e8d230c7a34642bb8c3518f24b9447b4009863e034c05780c30082030400481531ffa32e2004c31f040e028c0d1845d0162034c020804d00a2013c060800b086e3ff468e8d090c7a346420c857708a60a5c4508009265910de18f80d3008203047fe8cec863f081c05181a308ba02c406980410182322c28e843708c6322c28e80a308ba02c422f864b0c9a2d9c5b48b5b063e162a231c64d0c7a2da222fc45f102110de645851d056a10dc81a445d8ece1dc422e8598886f322c28e80a300e6052495c88110162118c23b800b0ee6192c3b08d011a0a333c6778cf3086e2c7223bc47708fa13346a383271ac513363258bff086e045452a447d8016192c4c1856b19d6338432a8c3688ef357c1938d4488c7002c325864d08fa260c23b8c1108c6365a23ec7730ec20c6c325864d16a22d4c583831f254111de005856b19c22d6a103c1a301a602bc06680c3019e0104060800b0ee61d8468d8cff199235446c781531a86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95492b41f98dea1c6c3a340ab81c6094403dd33500f5016601e881f08d64482003c1330b4642e401b400583f2209440a80ab000a001c02c46538b564fe2327c3d3183d16de24a85d30b6d18fe10983168c7b4f8c49c46298f621c6437a86de8bc3126c93580db165614422eec5dd1eaa05cc79d45dd82ce05947e2442b893a10aa2ebc09d013e00748d945cb9c0e378c33b8e108b571f9417c44a78de247220e4c115094e0f5a007c00f0391169600788d485cb003c172422f801e08ba2cfc00f1ee50b9e00782e688b3003c22c4595801e3e4216fc00f05bd1626007925e8b0f003c6a6457b801e3e322acc00f0ab115c6007890a8a97003c83041b1801e06c22a4c00f1fc115160078fda8947003c2514029801e00a203bc00f00ed10e62a284391f4612cc7d04439896e10e22a2cdef1bd612c46f444fd8e364cc226ec77b20cd13663d99380899b1dc43b4876f0ec64e6a03ec20300f913063f08c22897700bc3c544838efa12ea162c5db058911f63b7804c88f3144c24143c5878a07321e6c6d107990b8e32882e288ef1c3c758409381ba024a229c0f322bd11460798588888303cc925431781e60c5a18ec0f306390c660798318883303cc3c643978dee4f1a1bcc7ad0d750dae3d6878886a34ab4809434f8f5249e2199cbd100150cae187927286370f8439491a485f715542be919d11662342162c78523d50ad673681931e1509f60c68e3284d71d743b18598848b12cc7a841e5a73a43bc29586f709361c74327864d00164dbc216851126ce49ac0f24223856e11ea103c2891031078e9ce90ef043614ac37b871d0936487c26f80e1085a002c835907d058106ee28785070dbd06d6079831a8367161c8b8414594b2000c2ce8a64820f051499583330242049c2cb923e81ff413c28784e081ab02a438584f509e61afc39a917881a71a7486f4085a21202f405c854b0a8a021438f867e814f01bc03686aa811f0d2c8d5834e80d3294c2f38a70809b0534026406784ee09d47c040659ca639341398e6680c7031c0668da4807304cc0988fbc806f04cc08c40358e06099413581bb03a900461a7890d06a1003e00780ff0fda034c162400f931a03544f481b3001e018c03280f3006a00dc7f781ab0022023c1d28f7b0881004601c83dd001e00440798035006e3fbc1d28f77011e25b420c895e80730ad400740339c6e09e47894011801e0b6c3d08834801f004417c800f0fd62782009c6dd09c500464bc80d513d200dc01c8011014e019c032836d01fe004401989d90026023c0f6896f0e36273c195898100d226342ee827d0776089444286f90fda40f43a489c70c120aa44a89179133501a63d083dd218100ce047896f072e1dfc38d801300ce01a432683790f3a430c34489cf03d6041c497892710ae152412285dd12c2263437c901507ba0b8480b8595069d0046047806700ca0db407f896f072e1dfc3488011139e00cc08381e3124e15242ee891d13190046047896f00ca004400980370072019c37983790ce607b44ec875d0eca415c4c083510246181c056c7ed000500ce047896f072e1dfc03380690ca602b43548961020e00cc0d9c19f12a1041e37387c10fda17044e390eb0c06264437489c080671be4047896f006600dc49389330a9222342ee898d045609a41548417076e423a07fc00f13c102b6047803704760aac0e18f7b1ec9005600a86270c563a2200acec90c5a3a2a007c00f058a03fc047806500c600cc01b803900ce01a400a82c91ef61bd49d9871b250648843e4836d202a1de42d980ad12de26344d48385020e3eac17d4107801e023c0318067002a0b2437a80ad01fe3dec94182c50e3600cc01b9221202a26341c2822300ca00d420982f503663a0a056c08f00c6019c00a82c9001e4ecc4bc4015801e03fc0478037002a02b44b6836b020e081c0da43718fde000a0dac9750fde25da056c015001e03fc032806300ce4ecc1b681b30732443200ac00f006600dc1328960801f003c07f806500c600540da808f07563dec1d38967131625640d482ab0881003e1b8808f0026003c00a83a7075608e47bd80f3058a02b43d8806300ce01a444786ad0dea1c6c228937e8833023c20c4371858a005404783ab1ef6118c1b8441992da0ac44ab4393849a499a1b8c0ff02aa0e4a18fc7c70e060eb213ec9cf12f221fc4b04015858a005420c860f058a005413e860d083109f607f8015011e184c18f898d0f5e25bc11280ff015a273c001899b12a2264438b80a90e0908f6112827c802b019c032836d058a023c00980150f4246e417083dd0e42496200ac0ff00ca018c0da808f07523dec033836d015a1ee40198037007201a400a86a903c6114c23b8f1d1e1a372c797823d0caa0dc223bc06700ca0db404783a91ef6078c20a803500663a7c0ba8de488a73cdc20a8f8a802b019c047801303d60ea47bd806506da0b1405687b100c60054034864d0e421e7484791410d160dd434886ad0dea1d3436f91f91242023c0f1937b12d226944b9885512b511463a689210dbd110601a80331ec50e4e4a587ef129d0b1606a89e8855b137482393608503077c47640ff815a273c047896f01aa27a430189c101fe11044c889a90f02114207fc0d513d2180c4e0861d015a00d401c806700d20a0435686e313521e042e780ff2716) (ReplayFast.packedGroup 6 0x296a4a5d13f0fb51f5624f916a8a37252c7b1406790fa019c0b0851a8e67059c0d146bf82d205b40b58dfc8cdf0e541cc8a9884ab095410582688caf1ccc0c6818b1c6116c672781931dd5103620684071e390cfe2d486310cae16c419f87cd272e1c0c743890f013e05ea19fc5a90c6218dc30486030cae16c43d9872d0a0a1f3c9a4890b121e0cfc04c809f004200749a790a304fa1afc36186cd0e421f54026890d0f1624cc0bb82570cde22ea35fc0990106027c11687b30e5a1afc8d8896d26be097445d8d991f5925ce77d81931cb525c672981931ddd25be147904e91eb40e439a878b92e21e2a449c87d02ce25b23e7c95111ea3d02338c16502c23afa2d8c72d0b6225cc0a687cf0b52242c48785af0c06182431c8631228a123424290110e5a01e4088810b01e60c3c00e86711fe2224c13e850527160b2a449c8bb1106224c0b88f609107058c0b38e108f9f25cc0a687cf06e218c4441913b0e5a16c44b7488392e605343e7872d0b620dc4318896d0c06141241fc8830e6220fa4b9c9730c620dc24b9c72d0b6216a431c8973121601e44bb913b236211fa4bbc5a90c72180c4b980790a0a068a23fc1a312e21cbc23f49758a1a068a4b9c72d0b6216a4301863912e6242c39685b1227646c44b7c96d0e5a16c448591b10b5218e40b3887c8caf18e462e45b1891218dc32b85b090ef1fac547483d90ee1cc441e496d92de25b24b4ce3f031a062c716496792ca25a44b3497192e205b4744407984b24522029c05314b601e451f405380a6290402985cd148d25ce28289330f1525be39a896e85631ca48d0427f856209fa4b8c1670f1525be3978fa692db3e8c3988fd692d306340c587351c61259e39a873292cb25940c6818b1c49259671b81931da9258613e816d11191cce77081931c85146e43b87331079068e28d81a28f173b2c0b08f5884fb1e2c13e90f492671cd481c406790fa25840b087311d990196033806512663e7223cd29508f21cc46a84963a0ea0eca4b0cea302c23c8a200c40108263e124afcecb02d2382a43ecf5b10f925767a381951dc10016098800480271b2c009495b926e0fda227c4e9004212842274959894202224abce5f09da3f1a4a8c16502ce058c6fe494f873a0e64555494b82c2058c6d743f78d8a1b5426f431587ee3c7a16ec31905ba0c52499c2791ee9049607a8124814b0c6418a8773014900161938004924f0a2c164490b80ea242a487c06f00d616ba19fc485087e16bc010833e921b1234355890b80e216ba484d20d239e16ba3fdc25b21c5146e0b081631b7d030628d87fb018123de1c4839d1475102647b8c9702c605846494405880a103c2048eaa91eb05bc6eb426d9dca06547a541098212347a033c06700c9093e36286d704d9061e7e581731fad0616127825d0dbd047608e809882ef06140c3817702fe3b420c3cfcf02f23afa0c2cf431d1e06147b0417b82f623d44848da9030e3a320bdc90b02f605dc0bf8dbe921747f40bc817d1b6524260c28fb71bad23d66e68fb71d05231e0b08ed088ff231c74781691bb1118623f846091e705a46e948e186b22d3246ac227229d231e0b08ed102f205f46e04087810e02fa251c3c514420efc516426189461442052c26101492316364926c8a33146400148c1a7da32121fec3fd081e3ed2270c28f09c2322c1f148bba46e29f245ac32506523de2451c32506523c52450c3231da5101675084051d3d226601e88988cab1954787420d808e083403b489b807638ca44cc03b1c45225e6dd872f1b81224e6e9872f1bb12236446818d0316384a446ce7103263852441cdf10e5e37aa43fce430e5e392243ecf230e5e3ca243bcea90e5e3a8a439c213043206d2435c84f13c9215615982b11529213e3f089ec8db31b1c36c84e48817102c886484984e609dc70b483f8e6a38323efc72d0fbe000a41ec7351d9920d63d987b50c2920a636286d509c520960b78dd49047208c7c481ff1edd208e10082051ed11f8e78d81fb1e6913362c884cc8fbf18743f187de902f08340f5459f85c2167a0e4c7930391146e060817b2639146617c851b0a322e92408ce3b03263b623fdc16b02de36a2060d0db018106de0db8197031e065471141b7836e06340c58e2a800b09d4002428383be113414147f38e521f6a3f4c55522564f4237fc3a90dc91afe32586ff0dbd0cbe39291a0850702a438b832f050621dc35f909e8b4704cc2bb85a28527093412d82928f970364993850b20bd1ee602484810a4513be2a8879b23110d9e27783668f3304140e18e988f1b3d2c0b08ec085d7007c175478b8226062c87a44b79e9e12dc6e9478982b628da3c0c28514791dee315870c8e97077c482473782d2058c742470d8e1a29a4519470d82aa055c5c447098e123ccc3138f308e1318b43158fba8e0b0114023834a85d7007417546fb82ae27ea378c44d120d1ba60e18a1a83bb1b2c36181dc8d7700c4017802b1bb519567a686551e891a7634e862b0c5a3f4234ecf490c4e3d1a34bcf7f0c563c5a344c29922121b7a16ec2dd03a519fe2ab84d88af31e6c0ef844d0af223b233cc0bf017a007c03681ea8b4b12a42d2467387860b343d68555022a246443991bc8cbf02a45fd465b8f961f343b291748cb3024408285e51b7d195e039916084ab089c9dc425181ca)) (q (ReplayFast.packedGroup 6 0x29fa540ca8102ce05847594a819e6a05b4740417595023acc79a81751bf12a069ed817902fa36c253fc1711b9529a629886f50e3a4eb44f3c2c70e8d24e642a8aea920f02445e2485b8f26216a14bc79b052d23b63f58c5886cf11341b348c18fca2f521e0c3c10e2245fa459c5390dee1392387c70f09eb113445988ff09ea279c47640a18f5a1c3c050485990b216da42dc79516b5216642d9322877f2c9c1ac8b5e85fb1f9463042af8f0e3fdc17e82ae870b1e4c1df91dd070a24e228bd3a110b2145a1ddc2d9036909fe4608c88843f08941dd827e8143113432485552122241c53588e70142087c47f8a69054d09e613c919c94f31f845cf4a778fc22fea3a5c5d50e9522161a7888494eb0ee4896438d871a0f4a429c3c10e22214a278c4f111d929ae24b905127a1214e991885322fd0e162a8838494d3076c4764a038582104428d43cd879a280a52ec09f1ffe04ec91a84c90dee020c26f4a5b84624e7a452c8a50e9929260b2816b1d1d19c63388f42870b1e141c24a479eb2058c70546fd8dfa347a488d2f11a1d193e38f82b720450f4e1e9864f122110160b0840491731e4c45c9379264528d62fa81a300f223d239bc7371b9e05846da4a338a3643ec2088a039d0205a46e549ef882244023f4c44d0fd127b64f485be93d737cc0b48eaa93d31ed436486d1093e3eb24e9c7ed13a5279607989cb273520a6005842d1051278e1ac8a2a93c30f1c1de83c315a5277e11b80888b1316242df49d3a05e308a1f8c3f1176d25764e9895c93bb277473381931e0127760cb81951c651a8677f8f49032a3b8a34fc6a10d3e01da39ed1090e861cf42a649d980a2128a4ebc2d906311676287854c8ac33ec42b08f49081e3e6a19cc96d07d1024e049802106710fc62ce8bae862b0fc479c83151e55274e0c7818b1df927460c6818b1c511f463e889e2900f05c46e6411f823e2f2c2f28c148fa31f442b285691d6d04fe40a8201100d031609980c48277038c4e88842818b04fc76b4005818a3c947228f331dc6001478c412f827604bc77a49d1a29a48224e7c20d0695273603793ce939703cc92440d19bee37141938de0818b272c06880c51ca1272e79280c71c89172e01585cb13ad253e0988ee28abb2b942ce8ae8845f1c7c117430986124a4a1c2c2cf070a1572479c3bd168522464488c030b3a3092311c62315f100e647980391dc918961c4894e8a7b14f429b80768a2b01cc28a46238c4618943108f5687e3272c1f883ef1e39272e8a984031e4127263da907e938f473c89847df8fbe46ba288c71d0a56144487749c19a42058c65849b9a4121d324dbcec102d2380a41fc9b7107e09cc13b8d9e907f20fc6d049b782d221264248e9d04ea386a452c719091222924d6c6cd0d8a07dc3a3408581ba02124d4c71b204526963f68a8e853b1c7c14e874884db09b40c5818f1e010336234846f1fa5032e0658f27019a375a065c0d1019637ba244c48d09121d3a239c00b08e6119c6c645118a9a14424cdc2b9057601da4c9c9650822105471c43c9877e0f2450149918d921b443a6498d8dee1d324c5c47b04f9193e7f1864e930718342fb49819a46058c6594979836a0ed24bbd0d5227d0a26883828885170a44145868e92db0a1c14886de88031054200495b92b639040c98ede92b706340c58e2e89a30dd41f6446189a21182399c5571fd10c062f283008b470674399446b88d6168a33ec7970cf9255e1ca91c290ff037c43f46298c9a18a223ec76908f91a6e38f869a845f1ed4117494b82ce058c6574051878e014249bc3ab08f524ce76381691c0d249e2e485df0bb62ea2486c32506463ba241fc2751bbd20f641e896c881b10342f385d517bd20f641e8183107d12de8fa930b269211ec24d872a853f1b0c365829e85070a0c25b4909a38a0faa47ac8f5121205cc0b28e8c921305ac47ac8f51d06059c75e48f582da05847a048f3827604bc77b44b582ca059c6b74245848a375a1fcc4b1096a37446fa83f91bfd068e0d1873302e205b46d448c79c4205a46d248a9803e06f445448bb82aa055c5c74893a57602da43fd2c5246101a603485cf0baa296a43ec8c71ec117761d983b104be06d2206cbe30b9e2faa205c40b081911fe41e816d12d911863448fd8863f0c7c1d8440d881a44321fec56d1d1d0f360b181611b610cfe19f816102c636ea19fc8f31d110a0e25a84b11ba1061e0f7891503d905fe620811516d905de1ea8282823b0cfc2d486370c6204740bb87d70f66256c02641778b5204740a686310c6e18e4304833f02ee47d463184e882ef05dc80881b70e5a423c4868461029a16bc088810b090a465400e84e91176025c2ee8187149e13b44ab887f02fe39ba0bbc72d211e2434449411d88fe16a431886370c72182419f83fd0fae1f64487890b0f661cb43c588f50e5e242449382cb050e025412c893302ee04741e6890c87fb16a4304847f23ea18c431b8639067e242c48783fd265e051c8b893410f4212144a543fd8e5a423c486890b036e21dc8a392df22761d7482288bb0fb61ca4484903907fa21f2499c937099111fe19f85a90c6e18c427484850c1218e42d781471216180c23f466589d21c0489d84e5093a110a23fc4e9090a113c396847f126646c4332914692671e2c0d189331fe21fac4b08a710b9e) (ReplayFast.packedGroup 6 0x70418483b1000a2bd40259023171e09dc5e1404b8cc60074087400583820ec418487c32506012c00280d10bde49145c79023049a1fec34087d50f3e185a068c00506120ec4941804b01a21c6c4d487fb0b7617d215ec15b14710346002830903823a1c3fc83b10f864a0c02581af248a0444087929f0bea1da403885bb1f2a0fa47b3834b0006276434e400583820ec418487c32506012c00285ef0a5649145d087d70c2d00160e08309000a04442fa860f0a29001618481c11d0e1fe41d887c32506012c1c181af248a0444087929f0bea1da43c7807300e214542dd86830c161c7439587fb07d23d9c0db834b028a284c068800484532c5c53941c198660ec438192830096070412c825304522e3c03d902284530ec40e084b704a6096418487c32506012c2dd85b90bde27247ca8b1d0c521c6c1f4861904521d3c15e82e387d206bc001869d0066276410882e303d90af612c83b12506012c89b917726764fc4815809916620baa114c3e90cc6139c949801f00ea07b4019c1af000600cc3f38b0083830ec418487c30e064a0c02581af07262e3c2fa81c1067e408c3a3824d0ff60af415b88190d0225643ea84c717420f8c17282150c4e1c320e0c393061217d45c781af07621f0c3819283009614ac26185371742185c30980851f2a1b7c3fd81c107c6118c1148a33268a2d0c19842e5911215fc2c1805d08560b921c9c1af06120ec43819283009616ec2f78f9507260cfc424824d0ff60af44e486290e36186400183390c4e1cdc10a89d9226e4fc42c2808e909326a4424439387624a0c0258f95072606bc28d884908c6183c99292e3158d21260d783e91599139e2d4933b0c164f2a184c30918650c7e39a82f886130c7c3b183b122761c0c02581af0612068c3fc8e870222043c039807100d60094011844303aa1a5c386862309ce4ca446287450352172413e80f714f9139e1d89283009606bc0d1929f14fe1c345c7870309ce1fec49389ee8d2f09cc7f484a50a2a18b63118002880b09f44b484b10cad0c26381928304b2094c2028b8f163a408c99a89b909ee0c22202c9e904e50f664128fc90c5a189c20242778bde2a6213ac5a9042a0f640a24273a57e1f1a019c27504e600cc315894e84e72124139827702c238d213ac69704ea3e6c3158f2084eb212413a81611c792f86269854297bb2d945abcb571eb92f46269929297971d3c912874c88cf119c2388d888abb39640c98ef887b322441ec855c965f05b40b88db2945b1d343a78a218e321aa24f4c99101c627a2454c0e3035a22a24f6c0c1035a23d2454cad113d910ee21d81651151284e5008a2114260f4c516494f82c23a92097c965028a2cbc00240c5818a04bc4a78f32834306844084bc3821e491c0884bb580da01c495e4187830e0a9a5aacb5514712bd612c890c904b2bd40b28824974f09745a987cc9743184c2d0861697333ccc0b18df696574d9c24d8b2b0a212e460a28214971f1c6c38e861681af035c68e4b8996ca2d9e310800296cb059c0b88dd496c7019c17c4b5582b629ba5a8c04f0df927ae87e90ef013120d612e80e1106a3eb43ea81848b1f2d544f54299853206ea27dc7b109f630842c74afd8b562bf20dcc1b903d925d62fc897495e30eb447a4a95964e302c54a8aba95cb2b045724ae795e22b9a598d09504aa26443148b3095cb000c3f381a916de2e7c1dc8f2c9583000c3f390ac84cb1f9c0d490ad16022b2c1558f1c806b3fdc01a92fd04c92aae560817315c9226675a816d1f7d1dbe115914c842b2aac10a462d8c5a18ac0b18e0883d71d8c3b787690ee24912069c0d303d5095636590d283e71be45a8825501a7034c0f940379e4e22647728f5d1ea2391c078803708e2031c8904b5782c6383a5a9c7b1250603845a94b5582de05ac6d842038412080c7b54223844602ea017c031005e3dc25a9c00d1f592d460de934a968701742ac490d8222043c0359382916b22d44868ef680f7038c03d454b8e7e13942a58380967705940b78dca865339d474d83291d592bc60b58af0966b4b1c8f74b318f4e023a597c1631bd92c7e36a89e8963b094c13186de95bb2b746fe4ac19f5e05ac759495195822c7a403d0b102e205b46d847cf8f9e25440b98806963305b474248e191c22c62585c02d005e39f222cc45903e52aae0b081631b7922fe55588be818b04f40624af595ea3cfa583c07302190a4607082911f592c161558ab896073ce40b08eb4953f0e7454f48bf917e3cf2068c16301a122864508ed695f334440b18ca295ef4c1c6874af582c637ea578c1651d0122a60b58e7e880b05bc6e941b9837222a218ac40506292aae0b2816b1d1129261ca8aaa8ce329243384ae79d560584795466f871219ba572cfaf02da3aaa006c0e1001a48d256ec1691d792b660c88149206a1d32569c3cd07f61cda566c73707fe146a563c41107992b061ac8b54957f0d645ad4aab87120e745884aa18aaa2162382c1691d9d0fc61f880912429153e02f805d06da1c12278c7750a9e11343cb88cf11fa13c22e4c5c90bb6302a54cc10f0abe3fa24bad34912e9241e4838abc952f05847104a95989e09245e041d1813a027c4218079270a008400f806f00da1d3c38c81d10d512a2604e93d3013d2a1e543816702c637ba543cf2702e2372253fd15902ce))) (q (q (ReplayFast.packedGroup 6 0x3f220e0cac500ea0cb400a80050f6e323411587d9246a0702196c32d00ea001400a8ac5035e23d48ea87d918660cc4070876f0d090cc637b87b713721d34115813a865b001400a87b700ea2b140d788f503822a2203ac075002a0ed41318259000a08ac3db8ac501fe30ca18ac71b0dee04ec38a874c84df1bdc38e871521dd08e630b87330c3103fe38d89b880eb30cc00a83b5000a1edc0688ac4802b001400a8075035e07ac20487f904064a0c07f8c3283d70d9413a92cf1a1903fe36686c5239a03fc3a3874901d2469c64540ff984e2cd203ac015035e10243fc81a7000a30cc3b986d7070201d407f83df25f213fc4d6806f00e6224a07fc7f90d9a1b141f5828f0e9a3a1c27f845d0c3101d63b986d707021b3436291cd123a4be456284ff250626b43a680751195021e7a481631c01005600a8c3280671b7c0dd8086802b06bc0198005123a47641b28239002a09d453f81eb04062eac3e180ff065a06bc1b285a11d0e05142b040ff8f6e1f5c922401584721fe4002803323b206bc38d87b7002a1f6c0db876b25f21af41c084ff0dea03fc12a40158472001401991d90f6e005437a8331000a08e43fc8033123a0d940d7818d000609bc20381a084df0014019891d06ca08e43fc81af031a000c00a86f50e363a1c175826f04f9005611c8005006606bc3db83150d961be437b83b50f9e0dfc74385f900061d941ec860f00290c5611c8005006647643db831506634be407f84ff04aa06ea18ac2390ff2001401981af0e36000c18a87cf03423a1c54f83d9202a130c2dd85f8862b001401982390ff206bc001871b0f6e0dd474386df05d609f4184c5bb0bed0bae3108b6484730014019891d06ca06bc1e6823904eb278c50e4239835e03040d18005006624741b283cd04721c6c569826f800a1edc1ba86df0b760b920f6c0bf01fe421405b4033800a00cc0f691130eca09964318ac483db001401982e106fe08ac36581af01822b143e481ed263e102a0f5cb3b274906e630a906d0c31063e0ca818f1dad00ce01981eb000a06e4087811105d201c40358a5b070107b68e6832c83732b140d781a30f8606e41b28ad2837306bc39b8005239a153c170826f0b3e0e02019c1eb000a2b1413a80330c2e043c13b811105d214540dc40338ff22b1437a8005126a19b40d787b70e3a07b4842874d0e9208c4297803306ca099400140338a9e148c43c803284eb07ac0d78acc84df06bc13a800284731f1483741eb800a0dd40d787b7158a1bd411c871d0d0207b436f84a509ee140c4698615043609bc3fc81eb1d0e409c135916515821c2400142e582ae0efa137c1af146908e637a81af000a185c30c82390aae068c0888e870d2d08e637a83750f6e1f0c2dd939909fa1b7a0f6c71d0dbe13dc3a641b984aa0e020c6ce39031a062c7134181a56a325c687818119a104d694e813480670d2c93781ec800b06bc002866f075a00cc57b890d122100ce0028033037206bc1d6890d11ea04b445f82f90e6a1cbc21d912f0ce106e611c87b1000a00cc37a826f171e06e2137c6f50f620eb47f3890d013e452498892e30e361c7c1f4826e847330cc0028033075a06bc48688f5158a27b42fb85fd0f661c6c8068207801a09520dcd33502762012019cc3300661bd400283ad035e03043e78e870cde2be47fb87c9263e0444087807300d60094011801d0886000c1ec892103722e3c8dd86df26ce08e45d08287081506e67f3882507b218ac28a8dcd0c160fc2019c005075a06bc3e785f7000a0eb40d781b9018100563fc8515021a449c00e87d70a6606da002c1af000a005401992831492343c0d4870c806b00d47964033802a0b940198703000a1f348dd84d318661c0c5c78b53204500d61938f16806700140d7803305ca1c0c3d887f9002a3fdc8da8035263e0444087807100460754910820705d6101c59d42eb800606845aa42e5800a00540198a49035e17dc743804f1e821dec7e64203934a000a019c005035e00cc101426f835e0c52101c26f0e061ec400281af11ea030400a91bb1fee025426984cb117e0b9410182f90e6a1cbc21d8671174e1c8435142e58c2e30cc38e818513d509be0028015035e030447a85f90996134c56287b31866080e5c781851351005600281af002a1fe4088810f1d0e4a7c03980710256008c2af82e50c96002c9418c05001209bc44781d5006229244548cfd1ace35c467a8d6b18ea15dc101930c85cb0054087855f003a04440358e87000a0b9404c8fe705d50b9600a8111000a0b947f38703035e3a1c41287f9006a0c24001814507b2182c28a4309835e1f3c2dd87b500e2081c0db83390c1e14541ec800285cb00140d7801503733a1c047c825158a18344e98002802b00140d7801500674a0c5248910802b00140d788f50b7216ec06087b5011e0bac7f383091866000c1728f950c160fa40198fc902d60052019c1af186648f447a8bd101c646fc933807508ae06e40194309800a06bc06088f50b72023c1758fe70f6a183c06885430a3222fa175c1af149222a47e4800285cb1ed4562861918661c0c7f3871d21fa3eb2047c005035e1ed406088f50b7644dc2d4917726764fc42c2860d158a30cc3818fe71f2a3eb41f48719011e2b920e0cc3301a31be438d8fad01c62eea002c0051865012e58b870c800b) (ReplayFast.packedGroup 6 0x6e47bb81ed23b207420f6c3b309260f8a0e8c2031896069a0dcc01503661b3436281b903831d1c11f880c837300540d98bef0282002c216864b0146000c0d48c1b075d06ce5568014828b212c3a6412389da24ca00ac1af002903fe151829c815f1c6c5e5404b97622f2a00ac01500961ec485540878b322d0c99e406781e640ac2c1857f0b6610ac033404b800a03fc02580af010e447c380936d024630cc38d85a105d62fdc3a641238c2604bc6194087800a03fc05780f3010e18342fa8308810f001407f804b015e03cc2d480870f8a17d430785bb05c630cc38d834a810f4dfc116862c809703fc025800526da0e9c5aa800501fe012c9b683a70865019e02e82de809703fc0578015038202bc03380050c1a03fc1d380870bea012a043c5f50345019e00280ff074e02bc00a8067060e0c0c2eb9301000a03cc02593510bea001407985b90eee1f5c0db8145010e2e62025c00501e64dfc025800501e61f1c364860f04b6000a033c0ff015e005400280f303721f140e881b3013a01e404f884326220074037806d00d61f6439086ab024606dc033822883a300140798015015e07440838ad3000a03cc08383cd0fae27949aa84cd00e201ac48a8a0283a307440db820683a303fc00280f3002a06e40e8801501fe001407980af037207b43eb87c50eee0bfc0f942078b522e420f9c5f50b7625b451941ed800a03cc00a81b9074e0f8c22081d18b7217d20dcd13b26fe068c03c809f108627345b140ff815e005400280f307660b6c8ad80ff260206e430686110f3e13640f9804f267a01ac05e827d040506e60578005002a0ecc16d915b0372074461980338e361bdc097914f0065074600a81b9076602bc00281d105b6456c2fc81f30c1e11448a787d7070107461018015037211ec07f9301015e00141d982db22b607b44b1826d03a2453a0f6c015037211ec00280ff060e02bc61987d7009a07b439e862c83db29fc5c489ee837303fc98080af002a0ecc0dc87d5040d06e607f80af2602001400a83b3040606dc3eb8451009a07cc13e85d7171103fe0028015076602bc07f832d0c1a17dc02781a31316080a07fc0af002a0ecc8db800505b603cc07f87d503da09bc0838127025206d4035801d247e40140dc41ed800a0b6c8ad8c330e361bdc36f823703d909be1d98207840630cc0db871b0dee10da07fc0af002a0ecc8db800501e603fc0838127025201ac91f809f03731f5c56940ff815e00541d9800505b6456c1018c3301fe475c4ba81a30c1e453c10340ff800a06dc3eb845112c216e42fc40af815e2b14002936d0c2e126c38080ff074e03cc619826f0a2243bc27d833906060bfc56940af81fe001456283a701e60c543e281b906064c049a880ae85c7440c11680850e7a1c7c17b41cd93224ed2057c005186617d4001860b015e0f9c0e681b70d42189c4ae910301ba1cf499293b6839b000c3f38a9083732b1418a87c501fe00141d3801501e630cc0dc847b025a01e404f93110e9e2e3c38c871f0aae4cec17141b9800a17d400180af07ce1cdc3f381cc825f141c1c940ff958a005400280f30c2a18649b683090f8a03fc980833081ff185400280f3002a2b149b683090b721f1430c83a706620c1c18185d70eee16a430a8619094a30cc0dc8393067e05145cc80ff010f0fec04340ff8b520cfc0a28b99067203fc208812e87271c7427f834b8a9a1d3219fc18d036e0ce42088964866316a461980030e3a4c4410a87e711210cb62cb859108a107360e68b6e862b00140798ac506131f1c37a8c3285d7037423042958e761d0212dc5bf0ed211f499e85150c4508b627f8542840f1c6c01986f70bf9074636e86cb0c1e13fc272850c837b058c6f141258d9606f406940ff868a0a541f640758e0a383a00ac07504b2098c129801518661ecc07f80d080eb049403a80150f6600141d58c330e360c243fd4125835e01d400a87b3000a0eac07981d106060c3c46281f3088213643bb81250fae30cc3d9871b0df23e5436f822d03da06dc10141f38b7217da0e8cc3300ea005400283a50756080c2fb851b0df21c6c3a489a90f6600142dc85bb0c1e110439c8f9511aa07cc1f1883f0e6e0f0c56b4075835e30cc00a807504b609340d187b30e360adc3fd800506061ecc1d283ab01e64c04101803304fa06dc3eb8777009a16f4175870c80eb06bc00281a3060e2a1c2088a7e802b00141d58ac4800b01d43b986d7000a0dfc00281d1035e01d494187670d9a1b143b080150f8e04b410391b920d20d9413082c3251909860fc84bf0e99081e00a807503a24a0c36287610f8e04b425b86cd0ca230cc3a693850e8e26b404b910b00c2120400e82610c2d07461da801500ea001412c8ac5035e1d9c834930b03a21fe40d3820283a3005403a81af034230cc0d6c6cd0d8a06b43a641a195a22d4203ac1a100ea005400281d10f6e196c0968c330dea1f243b2907b06fe1b4c10341d1800a2eac03a41a1834201d400283a9002a1edc0e0cc3303671bd438d83152621068603a8005075200543db81a118661f0c0d9910b04de185a0d9c7c30f8a07420d0c075000a0ea400a87b718661bd43e38763034209bc11c41a1a6224e1c5c74075802a07044868015065a07040968a9f00ea001456291d306ca06bc3db923d15ce09d400181a10366)) (q (ReplayFast.packedGroup 6 0x10b4362924315a2186a02ac15917b21794611404182820024322861d00fa14e4298804100f204d2020c14100fa041c1ab81b30012002c01886cd0d8a1d24599824703ea1a1c007861b0a0a15d468f8d9519ce0104044400f95a2002600780090009003e055808f001e00248b480950ee6064418c400f811e002404a87730c961944002800f062e2b8c033400f812a1b143b087c9011e021c97280ab01d2025400480a3010e052c972805501560d5c239800903c20254047824f09a6003c2fc87df0c1e2f82055c00900aa1b3436287471865021e004808f012a021a051c2190ee61d8461891a7122a2b12043c7730c961944002818115c60c7202ac08f00122a4c03990350c9a192c0478095152601cc03780a3047e1a8c004808700aa06640334055828a001403387730c9619445718317001f192c3288ae3056e3fac11d86d70ee60dfc36287610f9216b488e82ed00aa2b143b386cd0fb64c2c19b800e811f04f4055808f00121b3432586c50c9a2b64351408f80121b34362808f026d04f600486cd0d8a04de3a48c328157025436287610f920024005842d0daa1dcc2fe8005010e0c648b78ffc812b0024008408f8c9a192c55686a2801318cc004407d8fc2193432586a30016130413f81b8801318c400440158016192c3f08bd918fa10d461140098c6a002403e85ed0be2025409b9301002a322c3b386cd011e02ac3ed8141034207b2055c6cd0eda1b1427081a716a9023e8f181eb011e069a04ac00900fa1022047c0db25061b5c3b98381122625bc53482c280fb17c494191490029002631a8008801f069c47b4009801e019c04793010011015609e8d0f008206b2004c08f001e051430e800b00621d9c36687730eda192c362864d0ca21d8400480ab002a2b8c07081e519160c5c28e809503e61d1c0e888030222043c4868073003a08ec04c8055095e15d4213858b04fe119403e83a11a5507ce0fb80730221079604780150d9a1b140a581e50e8e086482981f322390796007808f002a03840a5929f05da192c05581450ece1dc432686a30f721664070864b0ca22b8c00486d70ee60dfc32681fd03ca066411181f883fb192c3288ae300121b5c3b9837f0c9a4d248a481f9834e08ec47488f7035907ce48a8652811f003c04340898ad62022007c08f081200540f98829001e02244d6806f00e617ec0858601003a02e40d381ed8016192c5228a59086a29f2044c82903da17ea007c6d50dae003c43d808901b62fcc9f480bc83e7086481341ed8c9a192c35188290c0605044c0833305e5023e047801504b203840cc807300e226b4165408f83da1b343b9801517de0964070808f24c6230c4bc408f83ee01cc04786c122390056366864b0d8a193400a41ed8d9a192c362864d00f200563a680148383070400541d183a208240fe8d3883a3358c0fd8d4683972eb49e68bd4838f1f84460404f8202013a0e0c5650ada33920dccc3b1b2d015600580312196200c02a88411a6635140e38d968367119c005413d9a1e04f46b541ad9a5612ec69d41a18796344c0c58cf881571a4c0554145801611bc2388d8e8213159485a4107a61e4c4a075cad10a090346353810880fb2104423807c815734740998cec812b00fc01e8cf0811f1dcc325865110ba25e2043c91125e205ac6684067a60e2bdc0b78c968073252c64b81711a3d00de36a877102ba1414657816919cd00be002801101d6003407988630f664c0408388f506321dac3ba898313c9003604780eb000a004438d87b3005e0384006890311ea1bdc99a927104ae061441a849d0f3e054c16f87f0805f03ac047800501e6004438d802f131a218c3d985fd11ea03442eb402f81d61ecc047923d000a03cc00888630e36038c0a2813b120623d437c81cb012a4824267852b0a6e1314055822702a61524309804f0aea1e7c2ac8067010e09f401789cb20660c3401c8459141e208c01b8165085d054e00c805d02150036070800d1205051607184d3120504b625a8d2102e63442076c2db0fae0dea047c00501e6004407588630f9e17dc30685a9011d03ae00280f304ca00460d7801118650056351847905f1004600880150d9a1b5c3b9800501d64a0c0d98bef01da24dc070930110e606d41608bed06760a9a076c3a725061d9c36a86d70ee61024183800f0112054c06d887b17e60d341608c4b07d2086c0fc40eb8022005436b8773000a05145f780ed04b2025c4b1801d01d64c040da40ed802a0514008800b085a1b5436b86c5025a102400781ad01da138c2fc808912c606844b740ed811203b44b141ad801e1b5436b82bf056e17dc0d080bd011106863059010828b004400a81a1035a05120d0c011002a1b3436a86c5000a070420483b3001e277c43d874d239a312a0a2d301034104b69808134802330cc00a87670d9a1b1400280f303720044183814525064dfc7bb8409025a26b413083e1243905160028011060e06e400a86d7028a0864204825901c20ecc16083df12c5051600880150d9a1b140a2874883831b5c3628269061e1022008c0150d9a1b140d980110381035e8ec82c08023001400a877303662fbc0da876703723ddc051801125060e9c080812d03c2000c005842d0d9a1db432586c509c2069c06b8a7d0c56306a008c0150366028c3b986510ece193400880150ece) (ReplayFast.packedGroup 6 0xe7c08287850492154c47888e711ca23ac455885710da20cc08091f3085a06fc42c89571416473451441bfa6a60abc0df840f04850bb614c85ed05d7302c0ab8a58831317b42f885c117564324548819f02ae2f146078b29157a241c16f8105031220c4417885710da4c8c4ab8aef239a2d8204ac09518c10b8e082891e85bf0e541cc8a9a859716ac14c85ed0dd50afe0df9352857b055c3c442a382ae0af209ec15702790a6631980328283055c0a0400980120a62097c009025d0a56004829480f7002403d429d80122caa006c009001900be004802e8527002458e429180122972144c009068109fe004859c84df002439e4269801214420c2c009030904ee004813a84cb00244e442618012272a12ec00912d9096e004935484af0024988424f80121a22123c0090cfd08fe0048292845b002426441bb801206ea114c00927e9021600480848447002426c4209801211f2026c0090099081e004890283fb002438a41f9801215320fbc009103107d6004869a83e7002483541ed801241f20f5c00926e10796004923a83c300247ca41d180123e4a0e5c0090619071e00486808383002422841b980124cd20d9c00909f106b60049266834f002491f41a1801248f20ccc009088106460049234830300247ec4159801240ca0a2c009153904de004902a81eb002480a40eb80121b7a055c0090eed016621686668067016407580330bd629bc2f58310806703ac02c85eb18be04dc8db80eb00b217ac5378059026e03ac30386090bd605645f48b5f00660f7c8348925211e1e3c1c18c2b001208c41ef87290efa1ea42e0855101ea234446687f707461f0426e86e10d5e1ac435a937127c613d426380ab164903d62778c54806700242f5860917d2181c0ac87b301ea1d7c0198691185600243d98115028a2bb40548c550f3a2ec40cf84192736388a0accbfd17be2d3c0ac91d915c105661e1879b022a24a441c8837207a21d416a91bd155e468c58d414589de415449540eb82ae03ac547414182b628ea075c157026e03ac8db82bc81d703ac0ab813711ee181c304813d02823f7c24188eb0d6e221c5159049147105065258a2f14ea288a09ec15b146103ae0ab813700b218243038a59149e3f7c47388ff01d6476409e40eb8b82055c52c8fdf0ffa24c43f582f9176203ac26e8a7c827b04f43af8691028224ac5424141940e289433d8a60827b04f43f58a62827b1fac5068b6b05022a0a09bc0590bd604dc3f08c5f02ae02ca09bc5eb0dd504d61e7912c82670de43e041258d961b4c3a34107990a1134620404fa692013a080c091094d036e0878111004a036a07ac7eb0979036e039843e80171d640054069982e4f4202cc0590c0617ea02cc0db00d20162075c39d151d01a62fd87b50b8218042dd806901a32a44059c7e1151d01a605980690fc21a52059c00901661be47ca90150e0e1c6406887e115fe2f646208bf9190a0f2c248917b0152113490c40d1991e0e745808c2517f6323c5ed8c43190e46340548491089a427c49740b3801203ac83e82310de641d41db80d10fc22b245ec8c4117f2308c0598c7c81a3323c1ce8acb184a2fec6478bdb18fe034489240eb81d61f845648aff17b222e462040eb991e0e745658b01184a2fec6479125207e0b5206dc5ff0bf5013e02781b68167477424880b31279034e446856b12d10346248892f016722ac18040ab989a237455b40a38f2e0d9a04ac1570f01023e827800901b60a22044c2c32346271a043c65712de257203ec34327460fa2033c00900cd01a60aa8b9e80cf452412e829080b317ec301865280ab00241a083e6809f049c923812880832afc5914039902e034a01bd3e1024900c63cd8672802b14b42f0400f82660162005c797206d002600481af001d002600a800f0012002c2168038802b0024080800901d6003c004800b085a00c46cc8037002a00e631d83f6806f18e400740158016003c0048015195e00e401b8009001e4b64005842d0c9605bc6b6830f17922f3201cc0091b2a003c0058ce70ad62ebc01bc4b30c76364200ac00f10fe005401c40318012002c216803700820fdc01840378c9a192c351800f0c8612344d640318c9a192c351872d0c3a00240058d9508e2005465780411b2212cc0678527117a0024326864b0d460054657800b1b2a11c40078031006e48c496c80f51a0605bc40e8d6d188a0c3c6b082011a6900de00487610c9a192c351937f006e003a020c63b001d0056004800f10fe339c0b58009001e1b343628d6d00f240b2007c009002a0104007804e8083005400180090352347a00ac0090202005431b80550d9a1b1400a874700ce0024005842d07ee003c0208d930962072c0e381410c0e047202ac0550029019e00a800908da0156366864b0d8a193411f835c8083192c326827f25ae0ccc2f185cd177900e6326864b0d4600240058d951b32339c2b592d6802b005400480d0802b002432283570366187400a86070c0618240339301007214e42828d1f1b2a340c1fa818b01e2001a01cc0090c8a0d5c02a8041007214ec88d40678012191403385390a0a1bf2033c0090c9a1bf40e0840d1816296496b8bff08ee3062020c64d0c961a8c00481a700d202ca00ac14100121914020930108ba019c00a40558012192c32686a300aa02ca033c0090016)))) (q (q (q (ReplayFast.packedGroup 6 0x15d418e805d00b6006400b88fb00361914024852900fd006e18e80d30aea017c00b88fb00b6006c021804500c217c404c843f02a625a40aa8215111a15ac4c3415b911a08540b085772229034e02f815b00860c74022827d0c62016c00b801b00c217b42f88099087e054c10a80d302ae268a0adc15b00bf017c435415b8b820c7402e805b0032005c0ad892d27aa3ffc08681a282b726ec2ff815a80ff026408581a2809318dc02f800d00b6012402280610a8e451c3b1826b1fd2186a02fc31d0086011448086030c0e18241c1839f00be09f42e782a71341017e30389010c120c741c181eb03ba010c022800d00b6017c31981bf12ce01fc16442a78c0e2404304831d0c060e0c0f581dd073e17042e7913b132a269c96a847683bb180c0ee41eb801a26d41c4899883bb00340ab81ea82b7055c0aa8988808f064c73d400d808e213c0064047862a254c0ad86030c12181c480805d00b606ac1c1819f008e0cb433b833282b7180c3048607120200340ee807f02b625044a68947128a24fc3a5894882b7016c02e81ab0706067c023839502ae0e4a006c00d0629011e0238043008a0e82006c00d02b6263c0aa895482b7017402d81ab001a2554006805d00b6010c022805f00c2056c0a989ab034622341c38105234625f20adc045008618cc3188657001a067c1c1805b002e006c021804500c2054c4d5888d020a25f48d18fff1dba085427680d3133e261421f400d80ba016c00b801b0086011403082a703560ee400683150be2054c04c843f02b6250c2b7898701a608520adc15502b6252218ac05b00ba06ac1d7400d80b601740d58045001a1ec400d80612276054c22181a3062a4b9a1dcc05b00ba06ac37a83b9075e0e8c0a98b1f03450ee602d805d035617b41d7c04500190eae38d80ea854f43241d5805d0032043402d81ab002e24d47ff82a715990eae02e8019021a011c021805f06da0eac86282e100b601740d5805f075e0f345d58a02875f017402d805f00c20e1c3b783a906fd0eae00284fd00b6005c00d80610606026421f805f00ba0db400c810d00b606ac0218045079a068c13a895101a618c410a43a38bda09ca1d0ced3032638d203fc3df00fd0e7e4d88393937a11344cb42f182620bc20f5c9bf0fd627120eec7a107ba0e4a03fc07f03ba07aa1cac97f12d6077c4d942a780b6017c52d82a705810cce19989da87270b8487c42a7808e010c38f82a6871311344ea43838092010c022895a86f71f845ed437997b231042e28c5e86d30e741c48b9c86cf1a647c340e386b20d5a04dc0e301350d7611382b70cba47d48494279844a09e21abca1d06ae0554587435786ba2cdc83b835d06ae413459c435d891e2ce40028357943a180c3ee434b8c6a04021a0c7190605069e0d3858d22e10bc60fd832705e10cfe28488d886770074583408589fe021219cc43d083d0cde37a81ec85331bbc14c4333933a254c4dd847713850cc61f584fd0541061637b849b0e3a43bc0dc818524e10cb64de894d02be2e5a18ec05d00b606aa18ac5390dee44fc47a81fd278500ce0198644862317cc286827c834f069c8574129834e04a2187c1af005d09e63cb8278861b0e2c7ef848311d61adc4439048861324241be4307a28e17c429c93c30f0e0e5c89f874f0e324df424380210d5201b47ff43038dea1ec48a386e50be24f0c3c381fd072d09e622686490f5e155424b89191f1e1d6c45782790d650c06200830107f60ffc78e4301880247ea17fc7e515210bde971841115010bce2098a7e85db16ac5eb41d783ae007c04e42df90e60b0216bc489015d0b2e1dc891681eb1be407a42bfa4062f4c88e831685571bcc34f87468063191c3c1803085330e6c24142438c9e0784884909483d321545828938834b16ac6124101853204040df4189961e4e2c5544101853206242f885ed236e4764080860703d22eac8f181a514a629044fc8a17144e282499190ed12ad06965d586f50e364e148f185c1048606945898b4505562eca0d2cbab23c6090c0cf81a505962a8c55982ab92ae476c62341a5833e2a6c5848acf16420aac04881151b8606946e44243955e2ea458d8b4f15c22ff49918c4710e221420f4c299031217c45d5860723b246dc8f18157057e07a4522855305ae090c2db42d790b227fa15fca05147e27dc5508a50820317b48db85f11756478c08082bf05ae29044fc8a17144e255c437885723b24c8c50442d78bda17c45d591e302020afc8db85c11576067c16f8b2705962efc5a282b30786255c1ac886d1116105a165c1051756478c16f91f3106220bc42b886d2646255c8ec8ad4857f294c6048aaf17522c6c1598091033e47648db82c3169e37241ac809f06d23c72080c5f123c6055c52c81e9148a04048ec91b711e2090e47388e510ae21b49918957140104061cc8a1b0566040447388f08203024424a88ab10ae04041808243085a0afc50c41e99756478c4fa82d713e221b44ab91b713e5062614c8189037f0a8c0df85ed14dd06fe2f6843283130a6416585ed0be20bb40df8bc10bda29bc0c485c10bda17c45d582f3020a432455d839f0796067c8f98831105e20b442b886d1fba4c8c4ab879109322d7c54a81e918a90bce8648b26837f0b2c14c82ed0be206fc157c157148906fe5d590c90b82055c4fe8a1d0122) (ReplayFast.packedGroup 6 0x58c51b819f0bb22a9c88f8b71012244ec5c9830b088a2dec21a85e502df3d448f48e04828305bc0b180f30f8e1bd49cb83a7048e058c0a080f30f8e1bd43018155151905be07987c70dea16aa0b1c7e502824e5c1d3802b0c0623220a0c011272d04c605e871d030104be3f08c5e821b0434581411b8002231a08cc3cb079101fe36d807e819f12bc28240cd8ed213c2065c7ad14d5029614980a4814f0ca40538e9d064e39da053c325064639ca04ac8b504d5024e8a6829080eb2cbc56e403f835205cc597402b88662d52007c121024e156c07d8222800300040d084b70f6e1ecc3da80950fc222ec0a04009851a413a000c07502de1f3c622816f000200443e7400182de29fc4e0826900ea0024364802b000200fc3228209009a16fc2c2861a800305bc134896f150e08140658075260208d409880f101ba440c05c8271053600840de83270c6e2d5c00080a70126135c2ba8675023621340f34001801e207c000925480571814285816f001229fc03a89c1260208d409884ff148e182430084eb007a18740538469019a15dc5ab8119082629fc3e78dd70056033c122851f04021f8a08cc14d0d961b0c24293bb06a10336234816f00ea4c0411a813101e21f3c13483b7019a062c0ab8dd7185e26bc06782f1037a08043f29002819b11a45338a5f0232209c44e935b08aa106c20e90250f21029e7aa81631c0d00fe3eb804d0c8900260b78a7f001205bc134896f13dd00260b78a7f13821f3c134803f0c12002426881ba807f05bc4e08269007e06cc322403f89d618740b789c104d201d402683450f4a1e9c1a381bd046a00fc0fd8131050a06cc52385070a16143c004812f04fe03340c08a870196029c39a85cb213506ce280824f00fe06ca142c14d18c5091e15e93b1171508061008205048e0cac543426b9f0222d478083271f6509a613480751c06058c26a8f4a837b06f478d426982de01d43e783fb188a29fa123cf1102c6377211acdc702c63b920b7c4d500e905060a08a7081b32b7435f816f1b7d01d60d1821b047e08d406c81ab201606bc8878151100e01d419289b7048e09ac3008268848f091c0d1426b834603640d5815100ea06bc31d895f08ea402c4038235043608fc19289b70c3a0234078800702ae05541358b8106b2104459084db2346232a135c1a3035e03648058807046a086c11f8325136e1814134c41112de136a11fce7b02d2371a11ac1a301b24b6c0d581af02a2187403a823502d2371c11f8e07103e42e4235423f8346036413489b7046a05a465886bf2016201c046823e846b068c06c81ab02a201d4095910f25b639ec078826b0236207c2ba823484d736fc0b78add0346036413489b725b639ec674900b100e06ac0a88075035e1874046882b11be11ac499823f845e232c11f896e84d3068c134814f07f6201a134d2390345091e2ba8577046b1f2c499422f8822136a10dc0d925b5085610e91628427032499041f9978217345ec4027842e19a401391fe82cb18ec042410d82ca04320d4c8f9032e231a0bbc1a90005002e0bb8115089a002a0d6c1010c89038603c8701012e128401080e104b245340d6829509be219c22141f38e4e07ca0f5c64102010776295871d0dee279c87740339d0e4b6401941c7a40642620dfd2d9020103ae24d901901d506260df8915167e06245bb8a390c12183c0018b8d0b8a2394467908916f906260c481eb147106260e3800303ba2e740df889f114e20040c482c516f907ae0e38003122a2cfc0df88cd22e62df20e3c603038d07760e386030159071e1518b8c837f071c0df8b850c1a2e7430884af000617d489d8b8d16ee2df41568b94838f02b40dfc607170906c603880730d5a1a320b0c7e502c1061630d9301009a0444087859900e644e20b0c1612716001437f8b9e82c30a143968c33093e1c0c1d1415b86de014450841538f1a059c58c410d82d63a1206bc7a704c1034e0248bca80ff1b4c36580dd030101de1a5913a801b00341554061801a162202fc00d045d0176006899a80b700342d24049801a1652022c00d101d010e0068586807300342bd4037801a15c201ac00d036100a60068544803700340144019801a01da00bc017114600d200bc8a11db5004e00b80130a720042009c017074a1c6c37b874d0e8e086c00980e501ad004e16d80f30f66006409b8019002e0e9400d871b0dee1d3400b87b3074a43248dc80128037003438d86f70e9a1ecc0fe801b0c62152a00dc71b0dee1d1c246874d07be480c2d74019a1920b6c01980030c46006407982470bed0066864801700661bdc38d874d074a46e43d980138dee1f5411480eb03f2004a00bc019001a0b6c07980170f3e15ea00bd1d505b603cc3d980170fae02aa00bc00d0e364f0c8dc8587002d006600682db22521c6c8dc86f72466468c1bf803924060afc36e911d06ce0c5c10982c10a7a49ac19e874680270dd411b9203012e426409381b7002614e41014013a132004c63180330405005e37b87b30c261f548778269038e08a411b801706ea025c847829c802f1ecc0e38235006e4e74240871b03e643bc37b80170f3a061414e401785b603cc3d9842706ce0afa006c953002e003461940178036017c0698575063a017402d8019002e010c022838311f6478c5d5810d1ffe056a00dc05f01a6)) (q (ReplayFast.packedGroup 6 0x1cfc36c814900d601c46cd80b71b6903ae039844f242e13a439f86d900d601c40708da5016f4ca49c680b709ca10f4075921f053619840d840cf8e46050c0a48181034a06540c98151019e06a46d140cf819e06940c98723029201ac0398baf0ad215946cd8db72652111c211913b0b7e07e2067c723028605240c08723034a064c0b680ce835338040a8814f1bee01c40cf84111bd9033e0a4806b00e636fc6cd84b1265236dc22384232276033c2df850c819f057406741a58e46050c0a48174833f42fc46592e9051e1be40fb418182ea064c08d41759b8e05b46d3415ba132443c0d7808d035601140ba811102b606041a580e7221e199489d803b139a20f4176418182b606ac073910f011a06bc84c89910e9e095431480770d51056e0d7834b02b505e60bc87e10cbe2c020bccaff01522fe20add09902f206ac887808d008a05d4088818101ce194c12a874f132249a4203841102b60ed49c790230e320cf421c813883031c8c403412f825e31820bac1ab01ce443c0468045035e05e484c834b0c72180c0ba8665030244ec01d8447175e3abc11785cf178105d60d786030696443c046804502f204440cf8807236e0b9413a415b82ea3e5a028c05102b628f20cfc3b1149201d20bec11b032608fa0bcc08d06d905d66f381831d4105be3d983aa827b0d2c017413986f62f62081c141162903de01e889a81c3065470140db8f561e5431e83d681b301d49b488f4818f1a3c22d868a812f1be487089a90c3501ee38087c70eba018c0a0913b0f621bfc03d81a3072e0134088810f00e61a94911802508862a1c29288831ec23d4c2b28f5e80f71c043e686ff028244ec3d8807b060e024618190bb1036038203dc1410dfe243438087cd00f6008404b8fff05ee40e203dc1410dfe24343d887010f8e1d94031913b00f60e0404886d1018e133c06d903901b21f6457e40d98e4a1a8c29280d881b7097416140d990fa059c1fe8f52818f050489d897702dd02460a086ff121a1ec438087cd027607f43c5831f207101ee380814122761ec436986dd0276137c86a816e80c700ec5d787010f8e1d8c7f482ea807712bc03187030f9a0ea406c803b00f6037c04c8083018d01ee0a0800500f60504031870302de00ec3e680d904b20ea489d80910c0617fc48588a5034901ee01d80630e061f3406c825307521ec403d86d1018f09cc048c13d181500ee03187030f9a036412f82590f6205040d080db012208ec257913b0bca03dc7468e471e4e2c2c7888103020a00ec06381ff02723d449b2935702df19140024139886a10c442240f78bca018c38187cd01b2096406d84af028244ec887920f0496111c75784111f49036689d80630e061f341d480db0346443c07b80d9095e111c87b8155172903de0d184af221e111c53e90f714b1036e04880630e061f1c3ae87cd075212bc0a0913b0f621fe496c81cb0222043c06d800500e201ac011801d013e4c6c04c85a714fe1044543861f0272296453e85e501ed04e613e85e501b305545be409180c61c0c3e3875d095e05043d8819d0122072c088810f00d6007404c82f28123168c03187030f9a09640ce84152071018e257814100c6024420a93dc8123018c0ce8139095e03640a0913b082605d48d6816f02f202449b293570c461914001409181222b0c1b189f08123024432c8e05086a28620bcc9f7142a22b452a416f8bca05e40be89f7142a29540e18daa8273018c0ce8141253e0bca06cc19f00c5027689d86f50139027e0a08e870c89022e0ce816704f9018e03185d30bca177c25781412276022c04880d91826302c04f86f5013a04e474381a282734dfc3b181410c8a15040d187f91b8616fc9948d9d0326296204fc0630bca177c25785d3011603646098c0b0282027c32288430c02441408881a2813f018c2f285df095e022c06c8c1322764d5c04f86370505027e0a08e87227612bc9ab85d30bca302c3d881a11086027c9ee93870f1601ac39a932b096225a452b40d982824b6489d910f035e12bc8f48091088e18ec0b68db7096236ea045c0630bca2ac2031c4af028244ec031808b01222b0c06c910f25b2111c87b8ab0824318ec00240d980c6022c25781410346036c0a080630122022c00081a30ff209f489d8ac3271227da031c4af0282018c1b780d91bae243457840d9a3d205041b792d9075a0362031c4af02820484031813902dd06060a0811082df375c42193dd0e6a3d6209cd13b23d24284046910f1bde1cc43568e10824344ec25786f5013a375c046913b0dea04840a092d91b7e07646ee81ab029e37e417a8356824301bc03680e701ca28b204ec8432292027c9c2874f00de01b45104063895e050489d87b10302018c09c816f1bae068404f809d27ba01ac00e81a902421ba453d41219c8e09f40cb815702423d2c1ed81e883531bec55c416f828247a48508def241e10446fc4139827247a404681d91bb904e66eb81d71e21018e257814122761ec40318dd70342027c04e938700da01ac04185c703b21ae453d89fb14ae0d2450d4063828244ec8f490a11bde000496c8da500c636fc01d81af011a443c016861d0c7207642238e0f1bba05bc238813903fe15ac84e4181828244ec5538b0d172609245bd414181e64e5c1d387c70dea058c12380f30f8e1bd49cb83a70282) (ReplayFast.packedGroup 6 0x94187403b82320142016c57503e62a3c1bc88e510ea311c8d18356804b009430180a30e360c0c1a5803b1782028c012834b0e360c0c01d82ae804b009403180c90059018e0e2802580c6009406b406380c6009403b87b118c216ac54a86e50be20c1c048839680c71c0c5d5807100ee018c37285f101460e5c25c8303068209641f4913f0e9e121c5169337011a0c02031c34b004a018a038c02503d6028c29c806380762f02012c5ed01d2033c03180e7013a0094038809f034501c603b80630bfe00942f6937f0eba18049ca86f502820eb4887808d145a071c38f83370e8e405c354828b05cd00962f6806301ce00ec2f6863b0a82027437a81a30bda0504980929f02220e8c0389109148a0094160899281d316ac067406381ce17b4031803b0205018e2f680e700c617b438187cd0752180401d8b73174a0e142ff8bb6819f039c2f680ce81cf17b49eb402d82ae00b2070c5c90005035680e8c22814700c417c40898f2e1fa203dc21d05ae44ca01ec3d1089a02a4731403181121f943f78003006216d42f6803b27ae00f2018c0d50fde000c0518031011201ec0ab82fc80f7055c03d80d7a3c600aa03dc2b30e5a0d5c015807b178200ec2e091d90a2e2bb203dc3570476451c2f8807b0f0e302c04690a125b2313c08281d903863a4206ac0a30112055c06a8abb02aa2eac5c640d58fde000c3f280890c0617b45658161019f00ec5ed40c986960502051c2ff06e200c404486030696181c532913b14fa1b8c537855502c60d5c24b87ad14b2173c85288e711ca028c14b8a8514561c848dc802a806300c406487ef0006182452740c985fe00c63968031019230cc17e86010fca2fea064c03106e2180c3048be8806300c43f287ef0006057c5bb8609173d00c604487e50fde000c1a5816322760d5c0e286090c0e2fc45f28031236e2d32044c7eb01110316468857c811321dc3968c330ca6022430389150e5231040bf8b6d0f3603245fc869520d20f7c11886030f3a03140838c850aaa125c2be870f11a1032639686530c1230ca044c72d1866194c044860917f102263968c330ca602243038c40811321dc57f80a909d60f1c39691170ca61ecc6198575019204740bf8b6d019e0354430886510ea23f441d8c470502066c1ab8c85033a104c079908f0f3a06b409483e322060634044896481ab02a406a827b0892041c0ed879d2335033e05488b1116e21d43ff8c4705aa087c1ab94051591032643b8aff078e1cb42ba86530c122fe405480c90e42041c64280cf116e1ffc10f91b71739033e054870b09e60354397886111fa24aa064c72d0ca646e43018b9d02be031639688ed18bd030e5b787e116d902de0c791991e5902669b491e9003e45b40dc402584e206fc89d811100e2043c01181d500e60094221806b01f2007494f8e870c8a1ec43fc80630b4e02dc7ff809903ca131413b914705620cbc3ae8184816f031453f8bdd016e159420981711ba102de35d827d01ee104c7238f511bae3c44061932108e204fa059c58101ad02ae2ef85db175d01fe51b80a916e900f65e0860317b5006600c803d00fe122416d80190e9e03cc3db80ab063204dc5e340ab829a04dc2d7407f85b602dc07987b700fe0dfc09b890f14b501fe00c803d835a00ba00cc2db0032033c1bf401985b60064579837e803301fc20590c900320b6c2458ac50a8200f4889407f81ce402c225845280871edc88480dd03da04c201cc6150a62186a00cc0ed0f6e03cc16d80ab00860b6c8ba8019007203cc43180130f6e0b6c055807f0166109401740b38e3614c4256863b02de03d411b809b0f9d01fe1a585f280331edc07982db0156004c431803908a60c5c07c842902de033c00c807f0c76102a03fc51502150066894807f20221c6c30485350a5e000c3a48217134a00640a4831080730b6c07980b30f3e00e2059d18305b61b4c36580b30192012405b92a705b602dc36986cb062e085c3a440cf85b603a405b8a5a8193432456240b3a306432403580b30296053c3b78ac5020205ea059d18304620b6c1158453062e0524059840a816f086431f40b381d2495a01ec35f06c20062016c0b307220d2c2da802b175600b452c85cf072200f44fe8a5906ae44ec03d8a7d011a07643cc403da5b201ea016c03b1489001e391814902a2033c1f980e11c16083c1f980e11c16052408d80c91b7e11d4077802d0286371c0a78df9016e04ac30e80070aea15dc703803d09d62364878856b14b100f62bb8e070aea00f415292b106420c9c40a8de30fea164c70840e187e602dc0a1814900e62d9c0ba816d01e236ec23a80e11b36187400385750aee1f2c6dc40e1829205b46dd8475028605d4078814f100e02dc09580e1029236ec23a861d025601cc00385750aee36e480b8109067236da070c0c901e2235c46d881310420d4c10981171b5609c41908327041636b2067ce0f02da36f205bc15100e61c8c0d28193016e033c6d180e11c11033e0398723034a064c05b8149019e03ac0b68dba81d703846cd85690c76188460940e18c7613fc04286830f6608e2067cda51962059470540b7816e144c0d2819503261c8c03880eb02da03846d28e110e5e033a075c14900e2366c6da8897019f0be40cf874e816f144c0d2819503261c8c06780eb02da01cc227921709d2))) (q (q (ReplayFast.packedGroup 6 0x423c018800b26b21e847bb8603069600948db80370d861c1c3d9807b0c76175401ec6c3171629b45758be7007a0f44054833f1246399c7328e6109622efa03dc07b00ca2e2c5368aeb17ce0f449e0406580fe01940af8a0c80cb01940ed815f1506298c4828a4c80ff2b6c5cb807f16ea1bc45c1407b8f761efc3de807b124600f404a8adb172e28dc03f8b75170606dc226879702260bea04ac7a902be28345418a4d14c60894324849702a2202c50d80cd04c100f65c58c2914da2bac5f3803d18a501ee03d81b7022602543ac87570eaa029c5c58c2915d62f9c6298bbf044a11341a780c4814f17440af8b72812b02545c58aeb17ce314c5df822507a20dcc3248884812b174456f8b7317462f3c13c8bb680f729b42e88a42804b002c3d0834b0c121ecc8fa91e5024a01340d1400b8146002c01b83010c12181c8478f77001e0094005834b006e496c0db80ed220601ec3a7400b9eee003c84786070c12002c012c0d1141d002e01b863b0e9e085484781f11352181c8f386091eee003c30189e10016009408381151dda1044779400b8c12181c84791e51eee003c01b863b0e9e07c438d834b0c064f0c5748bb700ca002c2e88c2a806f423c30386090f66025409f80cb006e028c38d834b0c064dd48f389e11ff2413c84c81492406099c0dc80a70df227742ae81fd0306001a01bc0e50c0e1ecc3d08f77239e48340a5825b006e273a09fc0631eee4552068ca8514ca28e40bd8a4e812b028c7bb878f0c060d2c38d93590062025484786070c12032c09f8ad701960f0c30486070696413c06881b6827f3fe482782a9001604fc11283d1029e058c05491791cce217c3df93c882c7057c5f4414f8552053c0af8b4a829f0f4411280a922f2399c71e886110be1efc467888102be0dcc5ac8b5d03161d648c3413f972e2cfc1ea81df1c9602a45bb400b827e2e5c0c0817f0016058a09fc13f02be053a065c175141e028c38d935900620254154908f150a28ac0658a3882f70b445154151871e1dfc167827881a340440a940cb871608f204ad08f0c0e18240318f770c060d2c1619031236e2dac8e7832101963fe409389c7012a17540688a6c829703cc3b2920d041a16b41a6412581da479408040d198522bac5f3800b18a5032e0a5813480c71f5c007401584aa0b1c092400f802a1dac0e4800f01460e0411586d30d96071c816400f802a1e840e4876b070208ac30480d10f3e1d7400780cb1455003e0db800f24b6018a0a5cb6b026e04bc099800b023104fe0a0814b02ea04fc0058090820f2b5c5b48b5f169a2a9432486ef06d500960128140819727f40658a0e804b052c0ba8ee7027d005600180251866072c3d0879d0f3e1fb40a0814b02f6041c0a881d1027e15e41e0809110be005447181be83a31dac0e841078f3a1fb40a587a10282072c3b5860f0122041c005813f03a3004489440258ed600940089156804b000c61981cb0f421e741ef81070fda05040a5813f001602440e8802483971f5c0e5879f156a1dac115838081a303441c041cb8f421e743cf81c90146072c0098bb716b62ba44298c3883971e843cf8b5b0f3e1e8411d8a65073201041e187a106ca045c3eb8fa883931dac8ad400b83be1c4400541c5800207140d140dba022068a068c231229d016e30185ff00b6310c0d480d1173d016e30183ed0c0217fc02d8175039628e202dc85b13b2016c0e5838d027d016e42d87ab06962b6c59f8b850a42464c16681150aa224ec0e480db1af233dc43d805a8397216c1c783d301a22ba20e2d30104f9070e1f3822907d5016e2b485670ac6336c48d402d8b7a016a012c0250059030e01280c28273009409c41bf804a0de20dec0251d4d06ee0129096837300941b441b3804a2a7a0d8c025149106a60128c8e823f009408f4053804a014a0d2c0250bb9067e0128962833b0094312419b804a1af20cac0251771063e0129074831300942824185804a0eca0c0c025168105fe0128b7882f700945644179804a31020bac025151d05960128b9c82c700945c34161804a2c420acc0250bed05460128c5e829f0094616414b804a32120a0c02516d904fe0128afe826f00945454135804a30f2099c02517e904be0128afa825700945cd411d804a316a08cc0251905045e01283b4822300942fe410f804a3002085c02516fd00d601283b0803700d43368061070212a425582e90035042630185e702120b2c30491d9171a2ddc0c48b7309720a6455441098c0e30ac08491d9170904263038609061a2f92056ca2b01a202b4301815f16bd03463f08b6f026a2a42040c255010215ca065c025019629bc08186030405032e01280cb149e041c30480d0820f009410140cb804a040c06582028207009406840cb804a088454786ef0736181c532879b0baa155438b80cb0ea61d5c09940f982e2370a07bce4704fa4c0454b40f582e2367206bc16d01ad03c60b38d1481df00940bc40eda206479432240eb800209f2074c14500e9039e012812e81af059c70a40d5804a035430385ff025d03560ab80250c0e0342019c0250066033e91880f302b103260718ad6813f009406a409da3ea0a82048c02517f101460128ac4802b1bdc38e90ef002a0772012c051004a30ca03bc3bd13c20f0c0c48b3c80e30f1425183cb11e5018e901830080a3) (ReplayFast.packedGroup 6 0x25ec2e1861a8093032404291a306ae0124082809e80930b84115808f07b6032c01b808500ee03bc1db804901761c4c8d1815b0166073c8f286350bfe01fc3e9837f12760d5c3d58149241e388470f8cb51c32027c2b181710ace246c6cd82ef04be09642088e90817701248d1815b016600dc042808f01960f6c07791e50c6a052404f8b2d1c42179c0d4404981660d2c04783db019600dc04280ef016600c407180490bfe05e4092811301760a142d7814701ae09f2024c0e3011e0f6c0658037010a03bc0598031234604e401b85ff01ba02ec07b80d70ff20a140a68bb50092101206ec037034607143fc92f901b9038e04783db019600dc04280ef016600c40d680ed014e04e407b85e5013d037604580f4819708ac0648031027d017602e80e68193021401b815701cd02ce0428050811f08ac1708380810b468c047404381621edc098804302c9010607980b3034d00d606b80f6805700dc0cb80f6800700d401581b1006e03240658d110696000c02080c10ff23a1c01e8fc9010a0cec2d34041805603241a5804102b1032e064834b02ed032601581b1006e1f3c47a812d0ff2068401e40ad8286056a04ac14b01fd00ae01a81af005600243ec86030f6606c41a5863b0c72483c01b815b00d6050c0a480751556068400d83e10076060404a403b80ea0204097822d0fa2055c605402b835e06c41a5863b0076056c035814900ea00c40b2802b019500ee0d781b106960fa40ad803b0292226204dcef10326395204ac5b10e6a25ca02cc61701aa186a020c7b5034200dc0d8803d0ff223d41a5817702aa000c3f6816105c6042a009c031002500de0ba87eb0fda0164001401b837a25440188275037202dc00d806323b2037406483b700820efc044860901360254470803701c6029c5a440418372180c044401b834a00c40dc827512a206f40af83bf0c1a01043f680030036042405641b9837a1f8485641a581c62cfa0cdd3af05f100de01b82f880b3016417c4015802a0be20c5c35d05f1061e18782f88307070c17c410982120be2040c08105f10606396915482ff117c17c416f82de0be20bdc33105f1006600c82f8827b04f417c403980720be2021c04305f104c609882f8812f025c17c4179a6860be2069c0d305f1004e00982f882d7073417c41658c9e0be20b1c8b305f105465e582f88097012c17c402f805e0be20a7c25505f1024e04982f880bf017c17c414b93220be20a2d09305f104fe13282f8826f408c17c413583c60be2099c4fd05f104be10382f88257197417c41258c5e0be208fd3c305f104760fa82f882334f1417c4113a27a0be2083d21f05f1040e0f082f88093012417c40ffa4d20be2074d0e105f103767bb82f881a3425417c40cda05a0be2065c14505f1031638f82f881731c7417c40b78e360be2058c6f905f102be37b82f881571bcc17c40a9856e0be2053c53905f1028e29882f88143150417c405b8e9e0be200dc01b12a2016c1ab401b8c060fac1a5801a8137181c0208095037a1d443bf8356812b0e740de40918156047a047c3dd05c2066a044c30f1865021e004801080fb01f41f3407f8f26002a014c34b005101ee44c816b1d8101de53b809080e71b3c36d8fc080d329e40b240658fa2027a015c7b70f6a00aa02ec5d302710166081805d020605d4303800b073a016437b86f3148a02c453e4059820605d41ce805914fa1b9c3048a4f0906296202cc1030e3601643a3869102ea181c0058bb1150a182452785d500d10166032810302ea181c005839d0a2614e429887450e86291452785d101621d449e88a7d0ef2239c02c866a80cb040c0ba871b0c0e002c1ce93c3148a01942988a4f00e629bc2e893d10162239c53e88ff0de64e443a488ef150901ce301810280cb040c0ba871b27862914303800b073a1d343798a7d016201763018a6e80a70f74004403d93a2204201bc4830d6e1b849f291f6804b06140e08116801f0b6412089d704820692005c00b001e000c532860305a5003e3f681788017002c621400d87be0022005c7e102f10026051800b001214fc88781ac8017002c00682b90c121fcc00780090f66090c02e8025006e0d2c303803d0c7614e404d80db0c12181c847800b0e52180c0db8a6f150a2994527817500a6291437680a0807b002c3f9800f00121ecc121800d00ba0aec1a581ad029206140ce80e8806f002c394908f003e08cc0c3402586961ecc8fa826f035a052400bc185033a01d2006c00b122a423c30480ff004a037405c863b003e08cc9ae83008013002c48a908f0012181c8b886390b36180c30481b714de2a145328a4f02ea175404440098146002c1a586030e52423c30386090f6600dc244913d011e1b840048a6f150a29945278053014100260518037001624543948489243a182403780b9003e1ecc121863700e600345e98009090a12341a5913d23ea181c8b886390fe6003c043826d016e01dc20983f9002e19545a34037801618248fa86370c720d2c012805d029a068a012c00b0e52423c3a680af0e9e084414f400ba11e181c304803100161e847bb8603004a04dc0998135025e046408e80a90f2e113433e82fb03b6044c1aa82e102be04aa012c02500161e847bb834b0c064d6438386c3006e00c484786070c121ecc8db807b0c7600f403286090c0e)) (q (ReplayFast.packedGroup 6 0xc4004801f0dba1b4c36d86cb0016003c1f2803b04660a1c0bf80d880431b7436d8031001e0014012401f801e0dd41f282270309005e0058017003e06bc086401f802e021c02840178da61b2c00580310696054c00f808d019a03941268a5b0309002e005834b0092002e00b82410015005e0058031001e005c004803710f603ac06a8021004e11ec0db802b0f6e04cc1f582310bae00ce00480af011d00ae007887b006e002c00b80eb004e11ec0db803100120f9a013c031006e0024007800507ce01c40db80f10341008606a80370062002400780a7014200e4421804f163e0014058805f07d9005e018802e801700c40058107001e21ec0108017029221a496692410129005e01b801701d50086018800902f2016200bc03104720214070400b80160244005800f10f600dc0d780ea8017003c43d800b0042000606a8031001200dc00780eb00aa000431d805b029e005c02c816b0b2605ea010c0310042005c0c44021801e21ec01b8021001e009c08a8b490bd20502013c0d5176e06542f4810e801703540188009001e21ec01b886901d600840618115001500860b380f8803f22640b9807a8037012447a4015a2fa0672007c08900620d2c00d863b002a003c0a490990482443c04680090296058c00b8059017203a40a887a50d8e00ca00ac021022e000c0ad835b05c20dfc018806b0029003e00d863b011a0d2c0108035004e00648f4936901be007c805800f07761edc04c81d3227e19a423f805a803300c4004814b02c6006402e402780560d2c01b802702f900d616c8a1f038e0c648e68184804f0d2c00d8031001218ec887808d01aa00848f480df008a02bc03f900b0232009c1dd402b8036035401f80ac80370d2c01080370036068c47a847b022e061401a87b700a64734025803d01de00ac0218153008206b2025c34b006e03ac01ec0210696006c47a8185239a014c0d1847b006a013401b401b8696035401080372022006c0c2819d0f9e11ec01e401b806e0d2c06a901101d6014c8e68057189606b400d804a80af015c02980370696035480880eb004200c402585d727e6029c10481ac809700c4025805880af473402980370696035480880eb011603d4026c03101de1804025c13500b90086010800d801a0222010c021009a00b41158308805b012c01b4021806247340018227009a02a409580c50042062c04e83e1068a016401687b50205008601080c5009a04ac05491cd0006089c01b8057028a4e8c19a800f031a00f420189648043013409591cd0042015c8fa402181520c6c0104057816a169c0b2405580022772026c031002200dc0028009009705540344035806a00da024c1af005100ee012819c805300c409e402582060f92010c0c5015201f4068401b8bfe180448780bc803300c400bc635002e00a430086390c76001401b85ff0c06006c887811723d200fc012809f027200843e58018804b452c210815c8043027c03b81390bca257c091811a802f18e431d86350c06005c001830b0036443c8c0843f030a06740324017802e180c04f40178c6a18ec00b801b82920c4c84c814a803301cc03084b10aca15b476440178c7218d401b85ff0c06000c1858445007e04e42f2800100c1004e0008037038a36948f381931b8d003601880098c0e021405b87b30012014c3d089150696003431d80190026015c00b401980121ecc05b80850c0e014c3d0834b001a033c00140178c76004c50f8097002d004e00182d907760c640c28251026d003600686450142029c02a812f01b5003631b804d034623d40c281bb026d002601b8607010a00240068063000a00841a5803b004a480c093801b0026070400c80790346082402a402580760024031834b000a012443d84cd004a23d2024c0b7023e00ec004834b004200dc042818904f900ee0048005016e00340e3811f0c7601bc30391e70696008401b80850076062420889708077062405140098c0e002404280b70f66000c079834b0fae04a4036863b00de18e401b83e3009205940ce804b01ca42640a4803a80970674046910f0c76000c01b804b05ba135404d84110b6101be50f821500b501b600180f30252015431b800301e604a401b80490f9e23d40d083e3029a00f408e819c80ab00dc0758645014e0622010c609001a014c30380b7017a413c33c80bf00de01b4035802100aa034a051cef70326395a030c06100e50216301818680e701cc04285691e0a064c73540859e06064c73440739c3a064c73c4061856a15ac73d81931c41006e1b2801b031901563ce80c68047086c04681432132479c8ae83eb004603ec07e8231033600141bf81ef0f460092020c14701e601040d3834704b501260c2816507c5010e0288031014500fe8f3926101fa03cc0a18305213200fc3db91a30512063c018814e807f050c0d580df0436426418291e724c203f48088037008618d401f8031030a052c0ae8096808706640798055068601ca002c049234600dc03080050696035400d8365010a056c07291e70292010c05981931cae05b470c40b39dee05b473a408f845a01fa030c0852346056c0a481af00920d9400d822b069603540908aab100e098c0188165029605bc04b83eb00c1010e0188042810b468c024836500361edc002834b010a00dc0c681a114fd02163fc8a8080ff) (ReplayFast.packedGroup 4 0x8003234600c404480090059000e00080050005000600a8011002e06140cf801f002a06140068011033e005c018800f0112035431d834b004604cc0009099001605c4003400b806e002c0078013023605a402340018062006408f8000802f002c0188025001a00c400b8843014e014200bc051005211ec00a8117030a0b6c3db8011033e002c018800f01aa04cc1f580930066019c0cd919704ae06d40558894802b004400b91830016006c06081af033a005200dc0110062006c8f480af26d2020c0b7800f003a457423d8037002e460c0ce818300e2157200dc00b11ea040400d40178062000c008837d002e007c00588f5001e04043db81330322044200fc7b70062003c06f81330125005e00580c1036606bc00ac34b00e9004636e86d30db6002c018800f003e005c0108015000a040c00189d9001202149b180a50022163c0ac83ef00e9004601880090021005601086d30d9600c4044801501ca033200ac00b002a045c0c2837704620b7c01086d30d9600c406640158042009c00f800b002a00ac03a4015802a06ca015c7230041009e06f914c8043008436986db0062009c09d8080804f002c0188025827a068a010c01f002e1b7436d8031001e001408189d9001200ba00fc0890062003c004802122a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30278 : (runProg 6 (evenMask 217) (s30278,get4 s30278 0) p30278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h13 h14 h32 h60 h64 h78 h79 h96 h106 h111 h124
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30278 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z984 4),(R Z4922 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5759 u106 106),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u111 Z2429 111),Z6851,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3591,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1154,(R Z5046 u79 79),Z1154,Z1154⟩,⟨(R u68 Z1854 68),Z5862,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2647,Z7071,Z2647,Z2647⟩⟩,⟨⟨Z440,Z3791,Z440,Z440⟩,⟨Z1316,(R (R Z5311 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2013,Z6214,Z2013,Z2013⟩,⟨(R u117 Z2787 117),Z7261,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4358 u60 60) u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1499 u77 77),Z5551,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2219,Z6610,Z2219,Z2219⟩,⟨(R u57 Z2954 57),Z7601,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z4952 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1692 65),(R Z5785 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2466 64),Z6897,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z281,Z3649,Z281,Z281⟩,⟨Z1178,Z5087,Z1178,Z1178⟩,⟨(R u117 Z1907 117),Z5990,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2705,Z7108,Z2705,Z2705⟩⟩,⟨⟨(R Z540 u79 79),Z3861,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1341,Z5382,Z1341,Z1341⟩,⟨Z2053,Z6336,Z2053,Z2053⟩,⟨(R u117 Z2843 117),Z7425,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z762 14),(R Z4556 u106 106),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u14 Z1519 14),Z5586,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2266 u60 60),Z6722,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z3038 121),Z7663,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3489,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R Z4994 u79 79),Z1093,Z1093⟩,⟨Z1761,(R (R Z5814 u60 60) u124 124),Z1761,Z1761⟩,⟨Z2495,Z6939,Z2495,Z2495⟩⟩,⟨⟨Z334,Z3696,Z334,Z334⟩,⟨(R Z1229 u96 96),(R (R Z5175 u60 60) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1950,Z6058,Z1950,Z1950⟩,⟨(R u53 Z2736 53),Z7141,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4064 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1379,Z5429,Z1379,Z1379⟩,⟨Z2076,Z6422,Z2076,Z2076⟩,⟨Z2898,Z7449,Z2898,Z2898⟩⟩,⟨⟨Z879,(R (R Z4638 u60 60) u124 124),Z879,Z879⟩,⟨(R u32 Z1558 32),(R (R Z5684 u60 60) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2348,Z6746,Z2348,Z2348⟩,⟨Z3183,Z7743,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3539,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1121,(R Z5024 u79 79),Z1121,Z1121⟩,⟨Z1816,(R (R Z5836 u60 60) u124 124),Z1816,Z1816⟩,⟨Z2598,Z7001,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z372 68),Z3733,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1274 121),(R Z5269 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1972,Z6142,Z1972,Z1972⟩,⟨Z2753,Z7196,Z2753,Z2753⟩⟩,⟨⟨(R u14 (R u13 Z653 13) 14),(R (R Z4178 u60 60) u124 124),(R u14 (R u13 Z653 13) 14),(R u14 (R u13 Z653 13) 14)⟩,⟨Z1423,Z5487,Z1423,Z1423⟩,⟨(R Z2131 u106 106),Z6518,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2932 121),Z7484,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z938,(R (R Z4722 u60 60) u124 124),Z938,Z938⟩,⟨Z1597,(R Z5713 u106 106),Z1597,Z1597⟩,⟨(R u14 Z2364 14),Z6813,(R u14 Z2364 14),(R u14 Z2364 14)⟩,(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3355,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z4929 u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u32 Z1620 32),(R Z5764 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u111 Z2435 111),Z6869,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨(R Z225 u77 77),Z3613,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1158,(R (R (R Z5051 u60 60) u79 79) u124 124),Z1158,Z1158⟩,⟨(R u68 Z1862 68),(R (R Z5869 u60 60) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,Z7076,Z2660,Z2660⟩⟩,⟨⟨Z469,Z3803,Z469,Z469⟩,⟨Z1328,Z5319,Z1328,Z1328⟩,⟨(R u111 Z2020 111),Z6298,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2807 53),Z7279,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z678 14),Z4392,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5559,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2223,Z6634,Z2223,Z2223⟩,⟨(R u121 Z2979 121),Z7639,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3428,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R Z4960 u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u65 Z1703 65),Z5792,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z6907,Z2472,Z2472⟩⟩,⟨⟨Z301,Z3674,Z301,Z301⟩,⟨Z1182,(R (R Z5112 u60 60) u124 124),Z1182,Z1182⟩,⟨(R u117 Z1914 117),Z6002,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2716 u124 124),Z7116,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z545 u79 79),Z3874,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1358,Z5396,Z1358,Z1358⟩,⟨Z2058,Z6358,Z2058,Z2058⟩,⟨(R u117 Z2847 117),Z7432,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R (R Z4578 u60 60) u106 106) u124 124),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1535,(R Z5664 u106 106),Z1535,Z1535⟩,⟨(R (R Z2289 u106 106) u124 124),Z6733,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7688,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3500,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R Z5001 u79 79),Z1101,Z1101⟩,⟨Z1765,(R (R Z5820 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6944,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3713,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1233 u96 96),(R (R Z5190 u60 60) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1957,Z6078,Z1957,Z1957⟩,⟨(R u117 Z2740 117),Z7158,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4092 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1387,(R (R Z5451 u60 60) u124 124),Z1387,Z1387⟩,⟨Z2080,Z6450,Z2080,Z2080⟩,⟨(R Z2907 u128 128),Z7456,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z890,Z4670,Z890,Z890⟩,⟨(R u32 Z1562 32),(R (R Z5690 u60 60) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u14 Z2352 14),Z6781,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R Z3206 u128 128),Z7754,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3550,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R Z5029 u79 79),Z1125,Z1125⟩,⟨(R u4 Z1825 4),(R (R Z5844 u60 60) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,Z7011,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z379 68),Z3739,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R (R Z5282 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1976,Z6156,Z1976,Z1976⟩,⟨(R u53 Z2759 53),Z7223,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u14 (R u13 Z657 13) 14),(R Z4214 u106 106),(R u14 (R u13 Z657 13) 14),(R u14 (R u13 Z657 13) 14)⟩,⟨(R Z1444 u124 124),(R (R Z5500 u60 60) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2149,Z6546,Z2149,Z2149⟩,⟨(R u121 Z2937 121),Z7508,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z961,(R (R Z4726 u60 60) u124 124),Z961,Z961⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5729 u60 60) u124 124),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u14 Z2368 14),Z6821,(R u14 Z2368 14),(R u14 Z2368 14)⟩,(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z4936 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5770 u106 106),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u111 Z2444 111),Z6879,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u14 Z248 14),Z3632,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1164,(R (R (R Z5055 u60 60) u79 79) u124 124),Z1164,Z1164⟩,⟨(R u53 Z1874 53),Z5954,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,Z7083,Z2666,Z2666⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3823,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1332,Z5338,Z1332,Z1332⟩,⟨Z2026,Z6312,Z2026,Z2026⟩,⟨(R u53 Z2819 53),Z7407,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z710,(R (R Z4502 u60 60) u124 124),Z710,Z710⟩,⟨(R u14 Z1510 14),(R (R Z5569 u60 60) u124 124),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u111 Z2228 111),Z6658,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3010 57),Z7645,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3455,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4969 u79 79) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1723,Z5798,Z1723,Z1723⟩,⟨(R u111 Z2481 111),Z6911,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨Z306,Z3683,Z306,Z306⟩,⟨(R u32 Z1191 32),(R (R (R Z5154 u60 60) u106 106) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1935,Z6016,Z1935,Z1935⟩,⟨(R u53 Z2722 53),Z7123,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3878,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1368,(R (R Z5409 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2064,Z6378,Z2064,Z2064⟩,⟨(R u64 Z2877 64),Z7438,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4592,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5670 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2293 u124 124),Z6737,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7700,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3527,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1108,(R (R Z5012 u79 79) u106 106),Z1108,Z1108⟩,⟨Z1788,Z5826,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6977,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3721,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R Z5205 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1964,Z6110,Z1964,Z1964⟩,⟨(R u117 Z2744 117),Z7168,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4110 u60 60) u79 79) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1391,(R Z5467 u106 106),Z1391,Z1391⟩,⟨(R u57 Z2086 57),Z6470,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2911 u128 128),Z7464,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z911,Z4690,Z911,Z911⟩,⟨Z1567,(R (R Z5699 u60 60) u124 124),Z1567,Z1567⟩,⟨Z2356,Z6785,Z2356,Z2356⟩,⟨Z3211,Z7782,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3572,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,(R Z5034 u79 79),Z1129,Z1129⟩,⟨(R u4 Z1833 4),(R (R Z5850 u60 60) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2610,Z7038,Z2610,Z2610⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),Z3763,(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,⟨Z1299,Z5294,Z1299,Z1299⟩,⟨(R Z2001 u47 47),Z6182,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2763 53),Z7238,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 (R u13 Z661 13) 14),Z4252,(R u14 (R u13 Z661 13) 14),(R u14 (R u13 Z661 13) 14)⟩,⟨(R u13 Z1450 13),Z5528,(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨Z2159,Z6562,Z2159,Z2159⟩,⟨(R u121 Z2942 121),Z7542,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z968,(R Z4905 u79 79),Z968,Z968⟩,⟨(R u32 Z1608 32),(R (R Z5740 u60 60) u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2388,Z6827,Z2388,Z2388⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R Z4946 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u1 Z1663 1),(R (R (R Z5780 u60 60) u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6890,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨(R Z276 u78 78),Z3642,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1169,Z5074,Z1169,Z1169⟩,⟨(R u53 Z1888 53),Z5974,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2693,Z7091,Z2693,Z2693⟩⟩,⟨⟨Z515,Z3835,Z515,Z515⟩,⟨Z1337,(R (R Z5370 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2038,Z6322,Z2038,Z2038⟩,⟨(R u117 Z2833 117),Z7418,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z722,Z4540,Z722,Z722⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R Z5581 u60 60) u124 124),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2239,Z6694,Z2239,Z2239⟩,⟨(R u57 Z3014 57),Z7650,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3464,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1070,(R (R (R Z4976 u60 60) u79 79) u124 124),Z1070,Z1070⟩,⟨Z1735,(R (R Z5808 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u111 Z2487 111),Z6935,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R Z329 u79 79),Z3689,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1215,Z5168,Z1215,Z1215⟩,⟨Z1945,Z6042,Z1945,Z1945⟩,⟨(R u53 Z2729 53),Z7131,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3882,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1374,(R (R Z5416 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2070,Z6406,Z2070,Z2070⟩,⟨Z2891,Z7444,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4610 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1554 32),Z5678,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2322 111),Z6741,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3158,Z7708,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3533,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1116,(R (R (R (R Z5018 u60 60) u79 79) u106 106) u124 124),Z1116,Z1116⟩,⟨Z1805,(R (R Z5832 u60 60) u124 124),Z1805,Z1805⟩,⟨Z2580,Z6992,Z2580,Z2580⟩⟩,⟨⟨(R u68 Z365 68),Z3726,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1265 121),Z5224,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1968,Z6130,Z1968,Z1968⟩,⟨(R u117 Z2749 117),Z7192,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u14 (R u13 Z607 13) 14),Z4134,(R u14 (R u13 Z607 13) 14),(R u14 (R u13 Z607 13) 14)⟩,⟨(R u32 Z1395 32),Z5473,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u121 Z2123 121),Z6502,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z7475,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z916,(R (R Z4698 u60 60) u124 124),Z916,Z916⟩,⟨Z1573,(R (R Z5705 u60 60) u124 124),Z1573,Z1573⟩,⟨Z2360,Z6791,Z2360,Z2360⟩,(R u111 Z3257 111)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3578,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,(R Z5042 u79 79),Z1146,Z1146⟩,⟨(R u4 Z1838 4),(R (R Z5857 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,Z7045,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z422 65),Z3782,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1310,(R (R Z5307 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2007,Z6198,Z2007,Z2007⟩,⟨(R u117 Z2783 117),Z7248,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4302 u60 60) u124 124),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1495,Z5540,Z1495,Z1495⟩,⟨(R Z2210 u47 47),Z6585,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2946,Z7584,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z976 4),(R Z4913 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1612 32),(R (R Z5750 u60 60) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2398 u78 78),Z6835,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),(R Z4923 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u32 Z1617 32),(R Z5760 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2430 111),Z6852,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3593,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1155,(R Z5047 u79 79),Z1155,Z1155⟩,⟨(R u68 Z1857 68),Z5864,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2648,Z7072,Z2648,Z2648⟩⟩,⟨⟨(R u14 Z453 14),Z3792,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1320,Z5312,Z1320,Z1320⟩,⟨(R u111 Z2014 111),Z6218,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2788 117),Z7267,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z670 14),Z4368,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1500,Z5555,Z1500,Z1500⟩,⟨(R u111 Z2220 111),Z6614,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2955 57),Z7633,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z4955 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1694 65),(R (R (R Z5786 u60 60) u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2468 64),Z6902,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z289,Z3651,Z289,Z289⟩,⟨Z1179,Z5094,Z1179,Z1179⟩,⟨(R u117 Z1909 117),Z5992,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2713 u124 124),Z7112,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z541 u79 79),Z3866,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1346,(R (R Z5387 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2054,Z6342,Z2054,Z2054⟩,⟨(R u117 Z2844 117),Z7428,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4560 u106 106),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u14 Z1520 14),Z5659,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2267 u60 60),Z6726,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3039 121),Z7674,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3493,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1097,(R Z4998 u79 79),Z1097,Z1097⟩,⟨(R Z1762 u106 106),(R (R Z5815 u60 60) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2498,Z6940,Z2498,Z2498⟩⟩,⟨⟨(R u4 Z335 4),Z3708,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1230 u96 96),(R (R Z5180 u60 60) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z1952,Z6066,Z1952,Z1952⟩,⟨(R u117 Z2737 117),Z7148,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4068 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1384,Z5430,Z1384,Z1384⟩,⟨Z2077,Z6426,Z2077,Z2077⟩,⟨Z2901,Z7451,Z2901,Z2901⟩⟩,⟨⟨Z882,(R (R Z4640 u60 60) u124 124),Z882,Z882⟩,⟨(R u32 Z1559 32),Z5685,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2349,Z6749,Z2349,Z2349⟩,⟨Z3203,Z7744,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3540,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1122,(R Z5025 u79 79),Z1122,Z1122⟩,⟨Z1817,Z5839,Z1817,Z1817⟩,⟨Z2599,Z7002,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z373 68),Z3735,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),(R Z5273 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1973,Z6146,Z1973,Z1973⟩,⟨(R u53 Z2754 53),Z7197,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 (R u13 Z654 13) 14),Z4182,(R u14 (R u13 Z654 13) 14),(R u14 (R u13 Z654 13) 14)⟩,⟨(R Z1441 u96 96),(R (R Z5491 u60 60) u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2137,Z6526,Z2137,Z2137⟩,⟨(R u121 Z2933 121),Z7490,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z940,(R (R Z4723 u60 60) u124 124),Z940,Z940⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5715 u106 106),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2365,Z6814,Z2365,Z2365⟩,(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3357,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R Z4931 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R (R (R Z5765 u60 60) u106 106) u124 124),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u111 Z2438 111),Z6870,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z228,Z3616,Z228,Z228⟩,⟨Z1160,(R Z5052 u79 79),Z1160,Z1160⟩,⟨(R u68 Z1863 68),(R (R Z5870 u60 60) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,Z7077,Z2661,Z2661⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3805,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1329,(R (R Z5324 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u111 Z2021 111),Z6302,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2810 53),Z7283,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u13 Z706 13),Z4394,(R u13 Z706 13),(R u13 Z706 13)⟩,⟨(R u32 Z1504 32),Z5562,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2224,Z6638,Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z7641,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3430,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4963 u60 60) u79 79) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1706,(R (R Z5793 u60 60) u124 124),Z1706,Z1706⟩,⟨(R u64 Z2473 64),Z6908,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z302,Z3675,Z302,Z302⟩,⟨(R u32 Z1184 32),Z5113,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u117 Z1917 117),Z6006,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2717 u124 124),Z7118,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,⟨Z1363,Z5399,Z1363,Z1363⟩,⟨Z2059,Z6362,Z2059,Z2059⟩,⟨(R u117 Z2848 117),Z7434,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4584 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1544,(R Z5665 u106 106),Z1544,Z1544⟩,⟨(R Z2290 u106 106),Z6734,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7689,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3501,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1102,(R Z5003 u79 79),Z1102,Z1102⟩,⟨Z1773,Z5821,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6962,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3715,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1234 u96 96),(R (R Z5191 u60 60) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1959,Z6086,Z1959,Z1959⟩,⟨(R u117 Z2741 117),Z7159,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4094 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1388,Z5456,Z1388,Z1388⟩,⟨Z2081,Z6454,Z2081,Z2081⟩,⟨Z2908,Z7457,Z2908,Z2908⟩⟩,⟨⟨Z895,Z4672,Z895,Z895⟩,⟨(R u32 Z1563 32),Z5691,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2353,Z6782,Z2353,Z2353⟩,⟨(R Z3207 u128 128),Z7757,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3563,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,(R Z5030 u79 79),Z1126,Z1126⟩,⟨(R u4 Z1827 4),Z5846,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2607,Z7012,Z2607,Z2607⟩⟩,⟨⟨Z387,Z3741,Z387,Z387⟩,⟨Z1282,Z5288,Z1282,Z1282⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨(R u53 Z2760 53),Z7228,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 (R u13 Z658 13) 14),Z4220,(R u14 (R u13 Z658 13) 14),(R u14 (R u13 Z658 13) 14)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5503 u60 60) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2151,Z6550,Z2151,Z2151⟩,⟨(R u121 Z2938 121),Z7512,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z964,(R (R Z4727 u60 60) u124 124),Z964,Z964⟩,⟨(R (R Z1604 u79 79) u96 96),Z5730,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2376,Z6823,Z2376,Z2376⟩,(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z4937 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6884,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩⟩,⟨⟨Z251,Z3633,Z251,Z251⟩,⟨Z1165,(R Z5056 u79 79),Z1165,Z1165⟩,⟨(R u53 Z1877 53),Z5958,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2667,Z7084,Z2667,Z2667⟩⟩,⟨⟨Z493,Z3829,Z493,Z493⟩,⟨Z1334,Z5355,Z1334,Z1334⟩,⟨Z2030,Z6314,Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z7411,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u13 Z716 13),Z4512,(R u13 Z716 13),(R u13 Z716 13)⟩,⟨(R u32 Z1511 32),Z5573,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 Z2232 111),Z6666,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3011 57),Z7646,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3458,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4972 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1726,(R (R Z5799 u60 60) u124 124),Z1726,Z1726⟩,⟨(R u111 Z2482 111),Z6913,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨Z317,Z3684,Z317,Z317⟩,⟨(R u32 Z1197 32),Z5157,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1937,Z6022,Z1937,Z1937⟩,⟨(R u53 Z2723 53),Z7124,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3879,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1370,(R (R Z5412 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2065,Z6382,Z2065,Z2065⟩,⟨Z2878,Z7439,Z2878,Z2878⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4604,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5672,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6738,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7701,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3528,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1110,(R (R Z5013 u79 79) u106 106),Z1110,Z1110⟩,⟨Z1789,Z5828,Z1789,Z1789⟩,⟨Z2560,Z6978,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z352 4),Z3722,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1250 57),Z5208,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1965,Z6114,Z1965,Z1965⟩,⟨(R u117 Z2745 117),Z7189,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4112 u60 60) u79 79) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1392,(R Z5468 u106 106),Z1392,Z1392⟩,⟨(R u57 Z2089 57),Z6486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2916 57),Z7466,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z913,Z4692,Z913,Z913⟩,⟨Z1568,(R (R Z5702 u60 60) u124 124),Z1568,Z1568⟩,⟨(R u14 Z2357 14),Z6787,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R Z3237 u47 47),Z7799,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3574,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1134,(R Z5038 u79 79),Z1134,Z1134⟩,⟨(R u4 Z1834 4),(R (R Z5851 u60 60) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2611,Z7040,Z2611,Z2611⟩⟩,⟨⟨(R u13 (R u1 Z404 1) 13),Z3775,(R u13 (R u1 Z404 1) 13),(R u13 (R u1 Z404 1) 13)⟩,⟨Z1300,(R (R Z5295 u60 60) u124 124),Z1300,Z1300⟩,⟨(R Z2002 u47 47),Z6190,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2780 117),Z7239,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u14 (R u13 Z662 13) 14),(R Z4274 u106 106),(R u14 (R u13 Z662 13) 14),(R u14 (R u13 Z662 13) 14)⟩,⟨Z1469,(R (R Z5529 u60 60) u124 124),Z1469,Z1469⟩,⟨Z2161,Z6570,Z2161,Z2161⟩,⟨(R u121 Z2943 121),Z7568,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z969,(R Z4906 u79 79),Z969,Z969⟩,⟨(R u32 Z1609 32),(R (R Z5747 u60 60) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2395 u106 106),Z6829,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R Z4948 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u1 Z1672 1),(R Z5782 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6892,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩⟩,⟨⟨Z277,Z3644,Z277,Z277⟩,⟨Z1172,Z5080,Z1172,Z1172⟩,⟨(R u117 Z1900 117),Z5978,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2698,Z7096,Z2698,Z2698⟩⟩,⟨⟨Z517,Z3837,Z517,Z517⟩,⟨Z1338,(R Z5374 u106 106),Z1338,Z1338⟩,⟨Z2044,Z6326,Z2044,Z2044⟩,⟨(R u117 Z2834 117),Z7419,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4542 u60 60) u124 124),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1515 32),Z5582,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2242,Z6713,Z2242,Z2242⟩,⟨(R u57 Z3015 57),Z7655,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3465,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R Z4977 u79 79),Z1076,Z1076⟩,⟨Z1736,(R (R Z5811 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u111 Z2489 111),Z6936,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z330,Z3690,Z330,Z330⟩,⟨Z1218,(R (R Z5169 u60 60) u124 124),Z1218,Z1218⟩,⟨Z1947,Z6046,Z1947,Z1947⟩,⟨(R u53 Z2731 53),Z7132,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3883,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1375,Z5417,Z1375,Z1375⟩,⟨Z2071,Z6410,Z2071,Z2071⟩,⟨Z2892,Z7446,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4612 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1555 32),Z5680,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2323 111),Z6742,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u64 Z3170 64),Z7718,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3534,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1117,(R (R Z5019 u79 79) u106 106),Z1117,Z1117⟩,⟨Z1813,Z5833,Z1813,Z1813⟩,⟨Z2581,Z6995,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z366 68),Z3729,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R (R Z5232 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1969,Z6133,Z1969,Z1969⟩,⟨(R u117 Z2750 117),Z7193,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u14 (R u13 Z609 13) 14),(R Z4150 u106 106),(R u14 (R u13 Z609 13) 14),(R u14 (R u13 Z609 13) 14)⟩,⟨Z1396,(R (R Z5478 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u121 Z2125 121),Z6506,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),Z7477,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z917,(R (R Z4700 u60 60) u124 124),Z917,Z917⟩,⟨Z1590,(R (R Z5706 u60 60) u124 124),Z1590,Z1590⟩,⟨(R u14 Z2361 14),Z6798,(R u14 Z2361 14),(R u14 Z2361 14)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),Z3579,(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨Z1150,(R Z5043 u79 79),Z1150,Z1150⟩,⟨(R u68 Z1848 68),Z5859,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,Z7049,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z427 65),Z3786,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1311,Z5308,Z1311,Z1311⟩,⟨(R u111 Z2008 111),Z6202,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2784 117),Z7251,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4304 u60 60) u124 124),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1496 u77 77),(R Z5547 u106 106),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R Z2212 u47 47),Z6594,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2951 57),Z7586,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4917 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u64 (R u32 Z1613 32) 64),(R (R Z5751 u60 60) u124 124),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6843,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R (R Z4927 u79 79) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 Z1618 32),(R Z5761 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u111 Z2432 111),Z6859,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3594,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1156,(R (R (R Z5048 u60 60) u79 79) u124 124),Z1156,Z1156⟩,⟨(R u68 Z1859 68),(R (R Z5866 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z7073,Z2649,Z2649⟩⟩,⟨⟨(R u14 Z459 14),Z3799,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1325,Z5313,Z1325,Z1325⟩,⟨Z2016,Z6226,Z2016,Z2016⟩,⟨(R u117 Z2789 117),Z7268,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z671 14),Z4380,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u32 Z1501 32),(R (R Z5556 u60 60) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2221 111),Z6622,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2956 57),Z7634,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R Z4957 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u65 Z1698 65),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2470 64),Z6905,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z290,Z3671,Z290,Z290⟩,⟨Z1180,(R (R Z5099 u60 60) u124 124),Z1180,Z1180⟩,⟨(R u117 Z1911 117),Z5994,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2714 u124 124),Z7113,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z543,Z3868,Z543,Z543⟩,⟨Z1347,Z5392,Z1347,Z1347⟩,⟨Z2055,Z6350,Z2055,Z2055⟩,⟨(R u117 Z2845 117),Z7429,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u32 Z768 32),(R Z4566 u106 106),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1531,(R (R Z5660 u60 60) u124 124),Z1531,Z1531⟩,⟨(R Z2268 u60 60),Z6727,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z3040 121),Z7678,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3495,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R (R (R Z4999 u60 60) u79 79) u124 124),Z1098,Z1098⟩,⟨(R Z1763 u106 106),Z5816,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2506 u128 128),Z6941,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z3710,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1231,(R (R Z5187 u60 60) u124 124),Z1231,Z1231⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨(R u117 Z2738 117),Z7150,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4080 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1385,Z5446,Z1385,Z1385⟩,⟨Z2078,Z6430,Z2078,Z2078⟩,⟨Z2904,Z7453,Z2904,Z2904⟩⟩,⟨⟨Z885,Z4644,Z885,Z885⟩,⟨(R u32 Z1560 32),Z5686,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2350,Z6759,Z2350,Z2350⟩,⟨Z3204,Z7750,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3542,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,(R (R (R Z5026 u60 60) u79 79) u124 124),Z1123,Z1123⟩,⟨Z1818,(R (R Z5840 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2600,Z7003,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z377 68),Z3737,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z5274 u60 60) u106 106) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1974,Z6150,Z1974,Z1974⟩,⟨(R u53 Z2757 53),Z7198,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u14 (R u13 Z655 13) 14),Z4188,(R u14 (R u13 Z655 13) 14),(R u14 (R u13 Z655 13) 14)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5494,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2147,Z6538,Z2147,Z2147⟩,⟨(R u121 Z2934 121),Z7501,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z941,(R (R Z4724 u60 60) u124 124),Z941,Z941⟩,⟨(R Z1601 u96 96),(R (R Z5722 u60 60) u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u14 Z2366 14),Z6818,(R u14 Z2366 14),(R u14 Z2366 14)⟩,(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R Z4933 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5766 u106 106),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u111 Z2439 111),Z6872,(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨(R u14 Z242 14),Z3619,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1161,(R Z5053 u79 79),Z1161,Z1161⟩,⟨(R u68 Z1864 68),Z5871,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2662,Z7078,Z2662,Z2662⟩⟩,⟨⟨(R Z490 u106 106),Z3806,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1330,Z5336,Z1330,Z1330⟩,⟨Z2022,Z6306,Z2022,Z2022⟩,⟨(R u53 Z2817 53),Z7400,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u13 Z707 13),(R (R Z4410 u60 60) u124 124),(R u13 Z707 13),(R u13 Z707 13)⟩,⟨(R u14 Z1506 14),(R (R Z5563 u60 60) u124 124),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2225,Z6646,Z2225,Z2225⟩,⟨(R (R Z2998 u106 106) u124 124),Z7643,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3451,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4965 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1712,Z5794,Z1712,Z1712⟩,⟨(R u64 Z2474 64),Z6909,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z303,Z3677,Z303,Z303⟩,⟨Z1186,Z5114,Z1186,Z1186⟩,⟨Z1919,Z6010,Z1919,Z1919⟩,⟨(R Z2718 u124 124),Z7119,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3876,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,(R (R Z5400 u60 60) u124 124),Z1364,Z1364⟩,⟨Z2060,Z6370,Z2060,Z2060⟩,⟨Z2859,Z7435,Z2859,Z2859⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4588 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5668 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6735,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7692,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3503,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1104,(R Z5008 u79 79),Z1104,Z1104⟩,⟨Z1782,Z5823,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6967,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3718,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),Z5192,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1961,Z6094,Z1961,Z1961⟩,⟨(R u117 Z2742 117),Z7161,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4104 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1389,(R (R Z5461 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2082,Z6456,Z2082,Z2082⟩,⟨(R Z2909 u128 128),Z7459,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z901,Z4674,Z901,Z901⟩,⟨Z1564,(R (R Z5695 u60 60) u124 124),Z1564,Z1564⟩,⟨Z2354,Z6783,Z2354,Z2354⟩,⟨(R Z3208 u128 128),Z7759,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3566,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,(R Z5032 u79 79),Z1127,Z1127⟩,⟨(R u4 Z1828 4),(R (R Z5847 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2608,Z7027,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z389 1),Z3756,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R (R Z5289 u60 60) u124 124),Z1288,Z1288⟩,⟨Z1984,Z6174,Z1984,Z1984⟩,⟨(R u53 Z2761 53),Z7229,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 (R u13 Z659 13) 14),Z4238,(R u14 (R u13 Z659 13) 14),(R u14 (R u13 Z659 13) 14)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5506 u60 60) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2154,Z6554,Z2154,Z2154⟩,⟨(R u121 Z2939 121),Z7514,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z966,(R (R Z4728 u60 60) u124 124),Z966,Z966⟩,⟨(R Z1605 u79 79),Z5734,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2377,Z6824,Z2377,Z2377⟩,(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z4942 u79 79) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5772 u106 106),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u111 (R Z2450 u79 79) 111),Z6886,(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩⟩,⟨⟨Z264,Z3637,Z264,Z264⟩,⟨Z1166,Z5065,Z1166,Z1166⟩,⟨(R u53 Z1879 53),Z5962,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2691 u60 60),Z7085,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨Z1335,(R (R Z5360 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2032,Z6316,Z2032,Z2032⟩,⟨(R u53 Z2821 53),Z7412,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u13 Z717 13),(R Z4516 u106 106),(R u13 Z717 13),(R u13 Z717 13)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R Z5574 u60 60) u124 124),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u111 Z2233 111),Z6674,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3012 57),Z7647,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3462,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4973 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1729,Z5802,Z1729,Z1729⟩,⟨(R u111 Z2484 111),Z6933,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨Z323,Z3686,Z323,Z323⟩,⟨Z1205,(R (R Z5162 u60 60) u124 124),Z1205,Z1205⟩,⟨Z1939,Z6029,Z1939,Z1939⟩,⟨(R u53 Z2724 53),Z7128,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3880,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1372,Z5414,Z1372,Z1372⟩,⟨Z2066,Z6386,Z2066,Z2066⟩,⟨(R u64 Z2879 64),Z7440,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4608,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5675,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2295,Z6739,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7703,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3530,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1113,(R (R Z5015 u79 79) u106 106),Z1113,Z1113⟩,⟨Z1790,(R (R Z5829 u60 60) u124 124),Z1790,Z1790⟩,⟨Z2576,Z6982,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z353 4),Z3724,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1253 57),Z5214,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1966,Z6122,Z1966,Z1966⟩,⟨(R u117 Z2747 117),Z7190,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 (R u13 Z602 13) 14),(R Z4116 u79 79),(R u14 (R u13 Z602 13) 14),(R u14 (R u13 Z602 13) 14)⟩,⟨Z1393,(R (R (R Z5470 u60 60) u106 106) u124 124),Z1393,Z1393⟩,⟨(R u57 Z2095 57),Z6494,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),Z7470,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z914,Z4696,Z914,Z914⟩,⟨Z1570,Z5703,Z1570,Z1570⟩,⟨(R u14 Z2358 14),Z6788,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u111 Z3254 111),Z7833,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3575,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,(R (R (R Z5039 u60 60) u79 79) u124 124),Z1135,Z1135⟩,⟨(R u4 Z1836 4),Z5852,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z7042,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z415 65),Z3778,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R (R Z5300 u60 60) u124 124),Z1302,Z1302⟩,⟨(R Z2003 u47 47),Z6194,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2781 117),Z7243,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u14 Z663 14),Z4286,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1475,Z5538,Z1475,Z1475⟩,⟨Z2189,Z6578,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z7574,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z970,(R Z4909 u79 79),Z970,Z970⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5748,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6831,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4949 u60 60) u79 79) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u1 Z1674 1),(R (R (R Z5783 u60 60) u106 106) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2454,Z6893,Z2454,Z2454⟩⟩,⟨⟨(R Z279 u78 78),Z3645,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1176,(R (R Z5085 u60 60) u124 124),Z1176,Z1176⟩,⟨(R u117 Z1903 117),Z5982,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2699,Z7098,Z2699,Z2699⟩⟩,⟨⟨Z518,Z3839,Z518,Z518⟩,⟨Z1339,(R Z5376 u106 106),Z1339,Z1339⟩,⟨Z2051,Z6330,Z2051,Z2051⟩,⟨(R u117 Z2835 117),Z7423,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z758,(R (R Z4544 u60 60) u124 124),Z758,Z758⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5584 u60 60) u124 124),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2243,Z6716,Z2243,Z2243⟩,⟨(R u121 Z3036 121),Z7656,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3467,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R Z4978 u79 79),Z1088,Z1088⟩,⟨Z1738,Z5812,Z1738,Z1738⟩,⟨Z2491,Z6937,Z2491,Z2491⟩⟩,⟨⟨(R Z332 u79 79),Z3691,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1221,Z5171,Z1221,Z1221⟩,⟨Z1948,Z6050,Z1948,Z1948⟩,⟨(R u53 Z2732 53),Z7133,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3884,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1376,Z5419,Z1376,Z1376⟩,⟨Z2072,Z6414,Z2072,Z2072⟩,⟨Z2895,Z7447,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z849 65),Z4632,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1556 32),Z5681,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u111 Z2332 111),Z6743,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u64 Z3172 64),Z7723,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3536,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,(R (R Z5020 u79 79) u106 106),Z1118,Z1118⟩,⟨Z1814,Z5834,Z1814,Z1814⟩,⟨Z2582,Z6997,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z367 68),Z3730,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),Z5234,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1970,Z6134,Z1970,Z1970⟩,⟨(R u117 Z2751 117),Z7194,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u13 Z614 13),Z4166,(R u13 Z614 13),(R u13 Z614 13)⟩,⟨(R Z1418 u60 60),Z5483,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 Z2126 121),Z6510,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2930 121),Z7479,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z926,Z4708,Z926,Z926⟩,⟨Z1592,Z5707,Z1592,Z1592⟩,⟨Z2362,Z6802,Z2362,Z2362⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u13 (R u1 Z186 1) 13),Z3585,(R u13 (R u1 Z186 1) 13),(R u13 (R u1 Z186 1) 13)⟩,⟨Z1151,(R (R (R Z5044 u60 60) u79 79) u124 124),Z1151,Z1151⟩,⟨(R u68 Z1851 68),(R (R Z5860 u60 60) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,Z7068,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z428 65),Z3787,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1314,Z5309,Z1314,Z1314⟩,⟨Z2010,Z6206,Z2010,Z2010⟩,⟨(R u117 Z2785 117),Z7259,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z667 14),Z4308,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1497 u77 77),(R (R (R Z5548 u60 60) u106 106) u124 124),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R Z2215 u47 47),Z6602,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2952 57),Z7593,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4918 u60 60) u79 79) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 Z1614 32),(R Z5753 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6844,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3353,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R Z4928 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5762 u106 106),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u111 Z2433 111),Z6865,(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3596,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1157,(R Z5050 u79 79),Z1157,Z1157⟩,⟨(R u68 Z1860 68),(R (R Z5867 u60 60) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2659,Z7075,Z2659,Z2659⟩⟩,⟨⟨Z464,Z3801,Z464,Z464⟩,⟨Z1326,(R Z5317 u106 106),Z1326,Z1326⟩,⟨(R u111 Z2018 111),Z6294,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2806,Z7274,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z672 14),(R Z4384 u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u32 Z1502 32),Z5557,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2222 111),Z6630,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2977 121),Z7638,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3427,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),(R Z4958 u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u65 Z1700 65),(R Z5788 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2471 64),Z6906,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z291,Z3672,Z291,Z291⟩,⟨Z1181,Z5111,Z1181,Z1181⟩,⟨(R u117 Z1913 117),Z5998,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2715,Z7114,Z2715,Z2715⟩⟩,⟨⟨(R Z544 u79 79),Z3873,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1349,(R (R Z5394 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2056,Z6354,Z2056,Z2056⟩,⟨(R u117 Z2846 117),Z7430,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z4572 u106 106),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1533,(R Z5663 u106 106),Z1533,Z1533⟩,⟨Z2275,Z6731,Z2275,Z2275⟩,⟨(R u121 Z3041 121),Z7683,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3498,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R Z5000 u79 79),Z1100,Z1100⟩,⟨(R Z1764 u106 106),Z5819,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6942,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z3712,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1232 u96 96),Z5189,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1955,Z6074,Z1955,Z1955⟩,⟨(R u117 Z2739 117),Z7154,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4088 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1386,Z5448,Z1386,Z1386⟩,⟨Z2079,Z6442,Z2079,Z2079⟩,⟨(R Z2906 u128 128),Z7455,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z887,(R (R Z4662 u60 60) u124 124),Z887,Z887⟩,⟨(R u32 Z1561 32),Z5689,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2351,Z6760,Z2351,Z2351⟩,⟨(R Z3205 u128 128),Z7752,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3543,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,(R Z5028 u79 79),Z1124,Z1124⟩,⟨(R u4 Z1822 4),Z5841,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2601,Z7005,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z378 68),Z3738,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R Z5276 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1975,Z6154,Z1975,Z1975⟩,⟨(R u53 Z2758 53),Z7218,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 (R u13 Z656 13) 14),Z4198,(R u14 (R u13 Z656 13) 14),(R u14 (R u13 Z656 13) 14)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5496 u60 60) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2148,Z6542,Z2148,Z2148⟩,⟨(R u121 Z2936 121),Z7502,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z942,(R (R Z4725 u60 60) u124 124),Z942,Z942⟩,⟨(R (R Z1602 u79 79) u96 96),Z5728,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u14 Z2367 14),Z6819,(R u14 Z2367 14),(R u14 Z2367 14)⟩,(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4934 u60 60) u79 79) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u32 Z1623 32),(R Z5767 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u111 Z2441 111),Z6874,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R u14 Z243 14),Z3620,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1163,(R (R (R Z5054 u60 60) u79 79) u124 124),Z1163,Z1163⟩,⟨Z1871,(R (R Z5872 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2665,Z7080,Z2665,Z2665⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3809,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1331,(R (R Z5337 u60 60) u124 124),Z1331,Z1331⟩,⟨(R u111 Z2023 111),Z6310,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2818 53),Z7402,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u13 Z708 13),Z4416,(R u13 Z708 13),(R u13 Z708 13)⟩,⟨Z1507,Z5564,Z1507,Z1507⟩,⟨(R u111 Z2226 111),Z6654,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z2999,Z7644,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3454,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4968 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1718,Z5795,Z1718,Z1718⟩,⟨(R Z2476 u47 47),Z6910,(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨Z304,Z3682,Z304,Z304⟩,⟨(R u32 Z1190 32),(R Z5149 u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1924,Z6014,Z1924,Z1924⟩,⟨(R u53 Z2721 53),Z7120,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3877,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,(R (R Z5405 u60 60) u124 124),Z1367,Z1367⟩,⟨Z2062,Z6374,Z2062,Z2062⟩,⟨(R u64 Z2876 64),Z7436,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4589,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R Z1548 u96 96),(R (R (R Z5669 u60 60) u106 106) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6736,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7693,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3505,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1105,(R (R (R Z5009 u60 60) u79 79) u124 124),Z1105,Z1105⟩,⟨Z1787,(R (R Z5825 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6972,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z3719,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),Z5200,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1963,Z6102,Z1963,Z1963⟩,⟨(R u117 Z2743 117),Z7163,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4106 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1390,(R Z5465 u106 106),Z1390,Z1390⟩,⟨Z2083,Z6462,Z2083,Z2083⟩,⟨(R Z2910 u128 128),Z7462,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z908,(R (R Z4682 u60 60) u124 124),Z908,Z908⟩,⟨Z1565,Z5698,Z1565,Z1565⟩,⟨(R u14 Z2355 14),Z6784,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨Z3209,Z7764,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3568,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,(R (R (R Z5033 u60 60) u79 79) u124 124),Z1128,Z1128⟩,⟨(R u4 Z1831 4),Z5849,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2609,Z7032,Z2609,Z2609⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),Z3760,(R u13 (R u1 Z392 1) 13),(R u13 (R u1 Z392 1) 13)⟩,⟨Z1290,Z5291,Z1290,Z1290⟩,⟨(R Z1998 u47 47),Z6178,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2762 53),Z7234,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u14 (R u13 Z660 13) 14),(R (R Z4242 u60 60) u124 124),(R u14 (R u13 Z660 13) 14),(R u14 (R u13 Z660 13) 14)⟩,⟨Z1447,(R (R Z5507 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2157,Z6556,Z2157,Z2157⟩,⟨(R u121 Z2940 121),Z7518,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z967,Z4732,Z967,Z967⟩,⟨(R u32 Z1607 32),(R (R Z5735 u60 60) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2382,Z6825,Z2382,Z2382⟩,(R u64 (R u32 Z3284 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3386,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z4944 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u32 Z1627 32),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6888,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩⟩,⟨⟨(R Z275 u78 78),Z3641,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1167,Z5072,Z1167,Z1167⟩,⟨(R u53 Z1885 53),Z5970,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2692 u60 60),Z7086,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z514,Z3833,Z514,Z514⟩,⟨Z1336,Z5369,Z1336,Z1336⟩,⟨Z2033,Z6318,Z2033,Z2033⟩,⟨(R u53 Z2822 53),Z7414,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u13 Z719 13),Z4524,(R u13 Z719 13),(R u13 Z719 13)⟩,⟨(R u32 Z1513 32),(R (R Z5578 u60 60) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 Z2234 111),Z6682,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3013 57),Z7648,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3463,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4975 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1734,(R (R Z5804 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u111 Z2485 111),Z6934,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R Z328 u79 79),Z3688,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1212,Z5167,Z1212,Z1212⟩,⟨Z1942,Z6034,Z1942,Z1942⟩,⟨(R u53 Z2725 53),Z7129,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3881,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1373,(R (R Z5415 u60 60) u124 124),Z1373,Z1373⟩,⟨Z2068,Z6394,Z2068,Z2068⟩,⟨Z2882,Z7442,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4609 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R (R Z5677 u60 60) u124 124),Z1553,Z1553⟩,⟨(R Z2316 u47 47),Z6740,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7707,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3531,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,(R (R Z5017 u79 79) u106 106),Z1114,Z1114⟩,⟨Z1799,Z5831,Z1799,Z1799⟩,⟨Z2579,Z6988,Z2579,Z2579⟩⟩,⟨⟨(R u68 Z361 68),Z3725,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),(R (R Z5219 u60 60) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1967,Z6126,Z1967,Z1967⟩,⟨(R u117 Z2748 117),Z7191,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 (R u13 Z603 13) 14),Z4122,(R u14 (R u13 Z603 13) 14),(R u14 (R u13 Z603 13) 14)⟩,⟨Z1394,(R Z5472 u106 106),Z1394,Z1394⟩,⟨(R u121 Z2121 121),Z6498,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2927 57),Z7474,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z915,(R (R Z4697 u60 60) u124 124),Z915,Z915⟩,⟨Z1572,Z5704,Z1572,Z1572⟩,⟨Z2359,Z6789,Z2359,Z2359⟩,⟨(R u111 Z3256 111),Z7838,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3577,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,(R Z5041 u79 79),Z1137,Z1137⟩,⟨(R u4 Z1837 4),(R (R Z5854 u60 60) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2623,Z7044,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z421 65),Z3780,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,Z5302,Z1305,Z1305⟩,⟨(R u111 Z2005 111),Z6197,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2782 117),Z7244,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u14 Z664 14),Z4298,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1478,(R (R Z5539 u60 60) u124 124),Z1478,Z1478⟩,⟨Z2198,Z6582,Z2198,Z2198⟩,⟨(R u121 Z2945 121),Z7580,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4911 u79 79) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1611 32),Z5749,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6834,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3420,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z4951 u79 79),Z1023,Z1023⟩,⟨(R u65 Z1689 65),(R Z5784 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2465,Z6896,Z2465,Z2465⟩⟩,⟨⟨(R Z280 u78 78),Z3647,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1177,Z5086,Z1177,Z1177⟩,⟨(R u117 Z1905 117),Z5986,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2704,Z7107,Z2704,Z2704⟩⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,⟨Z1340,(R (R (R Z5379 u60 60) u106 106) u124 124),Z1340,Z1340⟩,⟨Z2052,Z6334,Z2052,Z2052⟩,⟨(R u117 Z2836 117),Z7424,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),Z4548,(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,⟨(R u14 Z1517 14),(R (R Z5585 u60 60) u124 124),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2264,Z6718,Z2264,Z2264⟩,⟨(R u121 Z3037 121),Z7661,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3488,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R (R Z4992 u79 79) u106 106),Z1090,Z1090⟩,⟨(R Z1760 u106 106),Z5813,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2493,Z6938,Z2493,Z2493⟩⟩,⟨⟨(R Z333 u79 79),Z3694,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1224,Z5174,Z1224,Z1224⟩,⟨Z1949,Z6054,Z1949,Z1949⟩,⟨(R u53 Z2735 53),Z7135,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4056 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1377,(R (R Z5428 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2073,Z6418,Z2073,Z2073⟩,⟨Z2897,Z7448,Z2897,Z2897⟩⟩,⟨⟨Z864,Z4636,Z864,Z864⟩,⟨(R u32 Z1557 32),Z5683,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2346 u77 77),Z6744,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u64 Z3174 64),Z7737,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3538,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,(R Z5021 u79 79),Z1119,Z1119⟩,⟨Z1815,(R (R Z5835 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2585,Z6999,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z371 68),Z3732,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),Z5254,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1971,Z6138,Z1971,Z1971⟩,⟨(R u117 Z2752 117),Z7195,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u13 Z615 13),Z4174,(R u13 Z615 13),(R u13 Z615 13)⟩,⟨Z1422,(R (R Z5485 u60 60) u124 124),Z1422,Z1422⟩,⟨(R u121 Z2128 121),Z6514,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),Z7481,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z935,(R (R Z4721 u60 60) u124 124),Z935,Z935⟩,⟨Z1594,(R Z5709 u106 106),Z1594,Z1594⟩,⟨(R u14 Z2363 14),Z6809,(R u14 Z2363 14),(R u14 Z2363 14)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3589,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R Z5045 u79 79),Z1153,Z1153⟩,⟨(R u68 Z1853 68),(R (R Z5861 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,Z7070,Z2646,Z2646⟩⟩,⟨⟨(R Z436 u77 77),Z3789,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1315,(R (R Z5310 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u111 Z2012 111),Z6210,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2786 117),Z7260,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z668 14),Z4336,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R Z1498 u77 77),(R Z5549 u106 106),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u111 Z2216 111),Z6606,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2953 57),Z7600,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4921 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R (R Z5758 u60 60) u106 106) u124 124),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u111 Z2428 111),Z6848,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30278 ok30278)
