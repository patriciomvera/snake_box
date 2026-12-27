import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s38583 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 1022431477910601798) (lf 155653)) (node (lf 56628540153895) (lf 98964972716084) (lf 6051252716781923729434) (lf 56628540153895)) (node (lf 13490512069) (lf 918828887084285996) (lf 13490512069) (lf 13490512069)) (node (lf 57731139018789) (lf 8486529206778466173004) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7379454317793767374980) (lf 3440955) (lf 6789140486433576091660) (lf 7379454317793767374980)) (node (lf 11611185293) (lf 1117004866834595916) (lf 7305658340891777351716) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 8412553062806469427246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909387) (lf 1144037459110920282) (lf 909387) (lf 909387))) (node (node (lf 5570224147) (lf 3408241) (lf 87970459942926) (lf 5570224147)) (node (lf 12416622771) (lf 1135032459349426276) (lf 118760544075846) (lf 12416622771)) (node (lf 48934106587159) (lf 1116991671688183860) (lf 48934106587159) (lf 48934106587159)) (node (lf 1974385) (lf 1022405085873045518) (lf 1974385) (lf 1974385))) (node (node (lf 2214813717) (lf 131948911771653) (lf 7010591491709087449108) (lf 2214813717)) (node (lf 69823216672799) (lf 1026922976333217822) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389402701) (lf 1144052852273938486) (lf 8389402701) (lf 8389402701)) (node (lf 8121147495) (lf 1022418281220735008) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335435) (lf 3227925) (lf 1044959923018727518) (lf 1335435)) (node (lf 3825541159) (lf 113258623778870) (lf 8191102050933888303130) (lf 3825541159)) (node (lf 13758980235) (lf 9150503889449974857772) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798886) (lf 8412679181188222074958) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5167521805) (lf 3342663) (lf 7969849200743446724620) (lf 5167521805)) (node (lf 97318524477583) (lf 1135020364721520718) (lf 7010591501604692099110) (lf 97318524477583)) (node (lf 101553310987325458780586000) (lf 9371873826633658515502) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859755) (lf 9298185957018279116896) (lf 1859755) (lf 1859755))) (node (node (lf 12147925139) (lf 3187075) (lf 96766553096206) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 1144050653250650119) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 9372062981116543303732) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587504) (lf 1022408384810631188) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52229017165847) (lf 837764097616855084) (lf 6051225692985136201750) (lf 52229017165847)) (node (lf 1450145) (lf 1008919572671741982) (lf 1450145) (lf 1450145)) (node (lf 69825364451415) (lf 963872580879171642) (lf 69825364451415) (lf 69825364451415)) (node (lf 2039929) (lf 1022425978070679588) (lf 2039929) (lf 2039929)))) (node (node (node (lf 122887) (lf 3260709) (lf 6051198665889813790732) (lf 122887)) (node (lf 15637815465) (lf 138547525812278) (lf 122056126218266) (lf 15637815465)) (node (lf 114912724033677) (lf 9298167914032467279916) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642343) (lf 9298167932724164952142) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113811198697611) (lf 3227993) (lf 8559955861018387841038) (lf 113811198697611)) (node (lf 97318524526761) (lf 1135024762902249558) (lf 8560118009296671146032) (lf 97318524526761)) (node (lf 132505178579089) (lf 9298194936729743179822) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177957) (lf 9372081021903331885156) (lf 16175177957) (lf 16175177957))) (node (node (lf 1677910037) (lf 9060139013) (lf 127552879132686) (lf 1677910037)) (node (lf 1116994424494424216) (lf 927837185984806942) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526963769431) (lf 1144026463994478646) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007267) (lf 1022413882503069718) (lf 2007267) (lf 2007267))) (node (node (lf 1318945) (lf 1135001673158066220) (lf 7969714098252183502870) (lf 1318945)) (node (lf 13758963909) (lf 136347495645214) (lf 13758963909) (lf 13758963909)) (node (lf 139653010940118) (lf 9298239979323086733370) (lf 139653010940118) (lf 139653010940118)) (node (lf 9187586568371679461560) (lf 15235072038) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 79791760605869320014184452) (lf 3244337) (lf 7010456379322219577356) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1135009369605242938) (lf 7969849211738563002400) (lf 12550758539)) (node (lf 100949364581849158054887438) (lf 837765192095285294) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 136905372803301) (lf 9298167937122211463254) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5436219409) (lf 3457381) (lf 6125012664882062114830) (lf 5436219409)) (node (lf 3691421747) (lf 139647037456474) (lf 118759604551736) (lf 3691421747)) (node (lf 14430134419) (lf 7896125296833490157620) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 1022407284762116108) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563877013) (lf 102263507337246) (lf 6789122476433113088020) (lf 14563877013)) (node (lf 12550840493) (lf 1135006070465789982) (lf 12550840493) (lf 12550840493)) (node (lf 16711950553) (lf 1026943867054456886) (lf 16711950553) (lf 16711950553)) (node (lf 8121131109) (lf 1022418280818081818) (lf 8121131109) (lf 8121131109))) (node (node (lf 55528894308389) (lf 1008901983103090734) (lf 7969822184643240591382) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 1135039055815114782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025179297) (lf 9150548943038434689100) (lf 123710025179297) (lf 123710025179297)) (node (lf 14093884496544902529086) (lf 1130525564609478712) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 1044959921408114758) (lf 286731)) (node (lf 88859811120682653817520134) (lf 1035926879268028468) (lf 7010483408616565243930) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 1135001672419295276) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132933) (lf 9371972922318135263308) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9597722763) (lf 3309887) (lf 90169349013516) (lf 9597722763)) (node (lf 1433647) (lf 1144026464598868044) (lf 96768029491236) (lf 1433647)) (node (lf 8781650092016033906830) (lf 9297996778346138517550) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 614443) (lf 1135032458745249882) (lf 614443) (lf 614443))) (node (node (lf 14161191059) (lf 3359091) (lf 7305649321597894688782) (lf 14161191059)) (node (lf 99517816152213) (lf 1080990363332509798) (lf 122059750096976) (lf 99517816152213)) (node (lf 65426915254295) (lf 8486511179185817124916) (lf 65426915254295) (lf 65426915254295)) (node (lf 13577312605488510992432) (lf 1022418280012775438) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 221205) (lf 136348368306206) (lf 7969849205141493235732) (lf 221205)) (node (lf 17114325179) (lf 1144016568389681182) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 8265060181606887161914) (lf 1826911) (lf 1826911)) (node (lf 8523800663) (lf 1022431475360464928) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597603) (lf 3162391) (lf 16846225512) (lf 1597603)) (node (lf 7046766629) (lf 8926216246) (lf 8191183115727181119514) (lf 7046766629)) (node (lf 1679437) (lf 963864884297777196) (lf 1679437) (lf 1679437)) (node (lf 135805324288199) (lf 9298122896727891165262) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552835723) (lf 3178833) (lf 8560181039900245147660) (lf 112711552835723)) (node (lf 131403384938639) (lf 117656670388310) (lf 8560118003799113007142) (lf 131403384938639)) (node (lf 123709085573325) (lf 1008901980485795886) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224444023323630321834) (lf 9371981940512506298464) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 47832447049751) (lf 3416479) (lf 7674701296663068655630) (lf 47832447049751)) (node (lf 66524279136309) (lf 837764092583575582) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 1008908577555300406) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085497268139327664) (lf 1022431474555158548) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 17044242358287) (lf 927836090164428844) (lf 7231817313704694988822) (lf 17044242358287)) (node (lf 4765294659) (lf 117653784674334) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451359) (lf 1026922976333479994) (lf 69825364451359) (lf 69825364451359)) (node (lf 13872496543863466033208) (lf 1022413883576811558) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1171591) (lf 3309863) (lf 81373255860236) (lf 1171591)) (node (lf 3154485291) (lf 139647037456438) (lf 6789140497428692369440) (lf 3154485291)) (node (lf 936861435992506508) (lf 8855473077860397006892) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66527500738601) (lf 9298239990318203011150) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 927837190414786694) (lf 3391835) (lf 6051207674188580175886) (lf 927837190414786694)) (node (lf 11879702697) (lf 123154362794074) (lf 107763951239216) (lf 11879702697)) (node (lf 8265082710607389065360) (lf 9298276001523035996206) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980484325) (lf 9372063008604333998182) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214797333) (lf 126452897726469) (lf 6789077440436839301140) (lf 2214797333)) (node (lf 11585104751532957843482) (lf 1035923578652311582) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 103972048137830297584074776) (lf 117653784674358) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023651) (lf 1022431474689376278) (lf 2023651) (lf 2023651))) (node (node (lf 15100813465) (lf 95666437537838) (lf 6125057705276382412822) (lf 15100813465)) (node (lf 1630279) (lf 1035951066443415582) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 927853679464792140) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 1022431476434206768) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384583) (lf 3473717) (lf 84671790792716) (lf 1384583)) (node (lf 11068532859376786292772) (lf 927853682484691020) (lf 7674728328156437577760) (lf 11068532859376786292772)) (node (lf 114912858300559) (lf 95663551856686) (lf 114912858300559) (lf 114912858300559)) (node (lf 136904835899561) (lf 8855473100950141190230) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14026940559) (lf 3424615) (lf 7305604285601620901902) (lf 14026940559)) (node (lf 12148170915) (lf 1035951068658057312) (lf 108864402407486) (lf 12148170915)) (node (lf 16443449541) (lf 8486421107193269551156) (lf 16443449541) (lf 16443449541)) (node (lf 8523735087) (lf 1022425976460066828) (lf 8523735087) (lf 8523735087))) (node (node (lf 7969822190145161576596) (lf 113258757996574) (lf 8560009907512451268628) (lf 7969822190145161576596)) (node (lf 2072749) (lf 113254932594718) (lf 2072749) (lf 2072749)) (node (lf 136904298930377) (lf 1144037459110920246) (lf 136904298930377) (lf 136904298930377)) (node (lf 7852564533) (lf 1022431474957811738) (lf 7852564533) (lf 7852564533))) (node (node (lf 125905692565667) (lf 1080959577006932014) (lf 7969849206241004863510) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 1144052852273938462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976446263456) (lf 1026932871938129996) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 140204310388959) (lf 1022425979815510078) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 1022439175163199568) (lf 1138821)) (node (lf 783718705347707014) (lf 1135006071070359604) (lf 7969714100451206758426) (lf 783718705347707014)) (node (lf 15638077641) (lf 8855274919476792344620) (lf 15638077641) (lf 15638077641)) (node (lf 8707908163813707907236) (lf 9150666036628746534988) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10403045515) (lf 3227973) (lf 8560036924712169029644) (lf 10403045515)) (node (lf 26941189316623) (lf 113258758094926) (lf 114360215797796) (lf 26941189316623)) (node (lf 62127843434569) (lf 8265060175009817395246) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056429) (lf 1117024657037197402) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 3506547) (lf 7674593210272011567118) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 1144040758115811430) (lf 127558247841886) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 8486529193584326639668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074449) (lf 1130525561790906382) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 270349) (lf 138546786844679) (lf 8560172037099036901396) (lf 270349)) (node (lf 1564857) (lf 1008918473160097822) (lf 1564857) (lf 1564857)) (node (lf 53332690034719) (lf 9150503897146556252218) (lf 53332690034719) (lf 53332690034719)) (node (lf 7986667575) (lf 1044959918857977888) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 172037) (lf 3293463) (lf 5903597691702104670220) (lf 172037)) (node (lf 11342766245) (lf 125353251864630) (lf 7969849208440028119066) (lf 11342766245)) (node (lf 5436448837) (lf 9371909854331165917228) (lf 5436448837) (lf 5436448837)) (node (lf 135805189808295) (lf 1035941170838716494) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918828891447050372) (lf 3342673) (lf 122055186694156) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 1026938371710943318) (lf 8191210143922015158310) (lf 8781505959783715651726)) (node (lf 132505178595529) (lf 1135002771931217966) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194637) (lf 9372081019704308629600) (lf 7584194637) (lf 7584194637))) (node (node (lf 84023517546408279848181766) (lf 3359103) (lf 104463134605326) (lf 84023517546408279848181766)) (node (lf 11511308765289750265880) (lf 1008900880973791262) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804116066455) (lf 1144016568389681206) (lf 135804116066455) (lf 135804116066455)) (node (lf 974947) (lf 15234924564) (lf 974947) (lf 974947))) (node (node (lf 52228882915343) (lf 1008900883457245228) (lf 8191048005539336503318) (lf 52228882915343)) (node (lf 14161600707) (lf 1080981565829988382) (lf 14161600707) (lf 14161600707)) (node (lf 69825364353055) (lf 1135009369000984634) (lf 69825364353055) (lf 69825364353055)) (node (lf 136905775325369) (lf 1022424878693253158) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 139271) (lf 3522861) (lf 6124994649384040972300) (lf 139271)) (node (lf 11745468587) (lf 102263507599418) (lf 6789194540624220913696) (lf 11745468587)) (node (lf 1062963875027648652) (lf 9372080991117006307372) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136904835916005) (lf 1008923970718351446) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731791) (lf 3539291) (lf 7305586271203111387150) (lf 2214731791)) (node (lf 11879686313) (lf 126452897726554) (lf 122057602613296) (lf 11879686313)) (node (lf 8855446076609772716176) (lf 98962086740020) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980484269) (lf 1022395190134030348) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972959257) (lf 94567060045854) (lf 5903651739295679725588) (lf 5972959257)) (node (lf 12819325099) (lf 1144009971319816222) (lf 12819325099) (lf 12819325099)) (node (lf 16711885015) (lf 1117010363385823286) (lf 16711885015) (lf 16711885015)) (node (lf 2056403) (lf 1044959918186889238) (lf 2056403) (lf 2056403))) (node (node (lf 11208532131) (lf 918829990555516974) (lf 7010510428015306260502) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1035953265466703902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018385) (lf 8855365009061525962828) (lf 53332690018385) (lf 53332690018385)) (node (lf 2072827) (lf 1044959919931719728) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384581) (lf 3473719) (lf 6789122472035066576908) (lf 1384581)) (node (lf 11611234469) (lf 1008918475643289676) (lf 8191291205416773091360) (lf 11611234469)) (node (lf 131406606508239) (lf 1116988373153005614) (lf 131406606508239) (lf 131406606508239)) (node (lf 9150666052579048063144) (lf 9298239994716249522262) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11879587985) (lf 3359083) (lf 84671925010446) (lf 11879587985)) (node (lf 837768498751226002) (lf 1135030260460388448) (lf 118760007204926) (lf 837768498751226002)) (node (lf 134154915823812) (lf 8855364995867386429492) (lf 134154915823812) (lf 134154915823812)) (node (lf 16175194319) (lf 1130525561656688652) (lf 16175194319) (lf 16175194319))) (node (node (lf 6107389979) (lf 8926216222) (lf 8191093040436098662420) (lf 6107389979)) (node (lf 34638576148527) (lf 125351036895262) (lf 34638576148527) (lf 34638576148527)) (node (lf 6107586587) (lf 1135032458745249846) (lf 6107586587) (lf 6107586587)) (node (lf 16712114357) (lf 1022439171539320858) (lf 16712114357) (lf 16712114357))) (node (node (lf 125906229502117) (lf 1144009971790233646) (lf 8191237156723686408214) (lf 125906229502117)) (node (lf 5973286983) (lf 9150368781461153497132) (lf 5973286983) (lf 5973286983)) (node (lf 123709555343520) (lf 1135019264605634636) (lf 123709555343520) (lf 123709555343520)) (node (lf 1148555360443678910) (lf 1044959920871243838) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1138823) (lf 3260687) (lf 1022439175700070488) (lf 1138823)) (node (lf 1035923583015338118) (lf 102263507337270) (lf 6493992588950267789338) (lf 1035923583015338118)) (node (lf 6107537483) (lf 8265060173910305767468) (lf 6107537483) (lf 6107537483)) (node (lf 57731273252903) (lf 9372062994310682837068) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624369291) (lf 3162439) (lf 96766418878476) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 1026933973798649934) (lf 7010555472807673069606) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 9371864819434403758126) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056431) (lf 1144050653250650202) (lf 2056431) (lf 2056431))) (node (node (lf 3556974613) (lf 3408249) (lf 7010555459613533536270) (lf 3556974613)) (node (lf 31339772698647) (lf 1144046255673950320) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 9371981916323250487348) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856689) (lf 1022399588717477908) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 34636831121435) (lf 783720902088310828) (lf 118757188632596) (lf 34636831121435)) (node (lf 12819308705) (lf 1135019264605519902) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701903) (lf 8265069188806141919290) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114783975) (lf 747687706351681572) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1220741) (lf 3522847) (lf 7010402336126691033100) (lf 1220741)) (node (lf 11879653541) (lf 131950455947318) (lf 107762474844186) (lf 11879653541)) (node (lf 114912724082885) (lf 1116987273641672748) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870067985174806694) (lf 1144027563506221134) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81604190059559036492267526) (lf 3473751) (lf 5903624714399380570126) (lf 81604190059559036492267526)) (node (lf 62125695688749) (lf 1080981567239487574) (lf 114360350015526) (lf 62125695688749)) (node (lf 123709085556937) (lf 9371954891426951331886) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693613) (lf 9298240002412830916708) (lf 7315693613) (lf 7315693613))) (node (node (lf 963853893275631750) (lf 3473791) (lf 8191291195521168441358) (lf 963853893275631750)) (node (lf 136901614280873) (lf 810743593928343582) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076770979996205891734) (lf 1008918473160097846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 679987) (lf 1022405086409916438) (lf 679987) (lf 679987))) (node (node (lf 52231030431767) (lf 1116987274514333740) (lf 6493974572352735019030) (lf 52231030431767)) (node (lf 11953940561512800755716) (lf 123151745499166) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 140202833862863) (lf 9371954898024021098554) (lf 140202833862863) (lf 140202833862863)) (node (lf 136904835801273) (lf 1022435873809694758) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 204817) (lf 3457327) (lf 5903651734897633214476) (lf 204817)) (node (lf 11745452195) (lf 1035930177802911802) (lf 7969822190140798730272) (lf 11745452195)) (node (lf 52232238784527) (lf 810743596478529582) (lf 52232238784527) (lf 52232238784527)) (node (lf 132506789404873) (lf 1144031961552732246) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288473613) (lf 3514795) (lf 8559964868217642598414) (lf 3288473613)) (node (lf 16174686377) (lf 136348502523994) (lf 104465953177656) (lf 16174686377)) (node (lf 1761491) (lf 7527109350565335220276) (lf 1761491) (lf 1761491)) (node (lf 7584211047) (lf 1022401787203895308) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416393367) (lf 98964972404766) (lf 8191048004439824875540) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 963869282075574302) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509721) (lf 125351037190198) (lf 123709622509721) (lf 123709622509721)) (node (lf 1728691) (lf 1130491477735243802) (lf 1728691) (lf 1728691))) (node (node (lf 12013854883) (lf 963865986829303854) (lf 7010555464011580047382) (lf 12013854883)) (node (lf 127008023060679) (lf 1080990361923141662) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510288929) (lf 963882476483821644) (lf 6510288929) (lf 6510288929)) (node (lf 1711436586065756268) (lf 1022421581366280248) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1646737) (lf 3277113) (lf 8191075021639542636556) (lf 1646737)) (node (lf 97318390243469) (lf 1035940073407561804) (lf 122056528871456) (lf 97318390243469)) (node (lf 122609439694991) (lf 7600896323561772761134) (lf 122609439694991) (lf 122609439694991)) (node (lf 9150666052578913616040) (lf 1026943867054456922) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1204243) (lf 3506539) (lf 7010483402019495477262) (lf 1204243)) (node (lf 11363716797751741530148) (lf 1035953267681312868) (lf 122058944790596) (lf 11363716797751741530148)) (node (lf 134154513055892) (lf 9298122882434240004148) (lf 134154513055892) (lf 134154513055892)) (node (lf 16040911023) (lf 1022399588314824718) (lf 16040911023) (lf 16040911023))) (node (node (lf 12483518610) (lf 125353251864606) (lf 91269397528596) (lf 12483518610)) (node (lf 69823216705583) (lf 139646432886814) (lf 69823216705583) (lf 69823216705583)) (node (lf 794715) (lf 1135039055815114806) (lf 794715) (lf 794715)) (node (lf 16443547829) (lf 16845586458) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526040113556504708) (lf 837768495797583924) (lf 8191327228716233981974) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 7527082324569524437036) (lf 7047028805) (lf 7047028805)) (node (lf 1892579) (lf 8855446073854818779212) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 1022431477776384068) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 1022435875957178438) (lf 548869)) (node (lf 56628540203047) (lf 1008905281503756340) (lf 6125039693076896153626) (lf 56628540203047)) (node (lf 14027399367) (lf 963864884029079596) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076773038304280644) (lf 8855464088253328293964) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3473723) (lf 7231862344203410636812) (lf 1138699)) (node (lf 15906218149) (lf 1135019265209892940) (lf 7674593222366639472676) (lf 15906218149)) (node (lf 8781587041621250719886) (lf 8486340039101441851438) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 909355) (lf 1035953265466703962) (lf 909355) (lf 909355))) (node (node (lf 10134659219) (lf 3441009) (lf 6125057700878335901710) (lf 10134659219)) (node (lf 101716973740181) (lf 1135032459483644004) (lf 122059079008326) (lf 101716973740181)) (node (lf 52232775721031) (lf 1135006070466101300) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129722695761) (lf 1130491476929937422) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214813709) (lf 131950321729566) (lf 8191183112428646236180) (lf 2214813709)) (node (lf 69823216607263) (lf 1080966172666970142) (lf 69823216607263) (lf 69823216607263)) (node (lf 794701) (lf 7600977394952135344186) (lf 794701) (lf 794701)) (node (lf 8121147479) (lf 1022421579755667488) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597579) (lf 3277077) (lf 15235530846) (lf 1597579)) (node (lf 7046766631) (lf 113258757996598) (lf 7010555466210603302938) (lf 7046766631)) (node (lf 13893198019) (lf 9371864818334892130348) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563297027211302) (lf 8486466157483194499150) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5167751181) (lf 3440975) (lf 8191210129628363997196) (lf 5167751181)) (node (lf 105015240155279) (lf 1135020364855738446) (lf 7231952430489609371686) (lf 105015240155279)) (node (lf 101553901283135817486237712) (lf 963865983809404974) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056395) (lf 9371972933313251541088) (lf 2056395) (lf 2056395))) (node (node (lf 12147957909) (lf 3219847) (lf 7010591488410552565774) (lf 12147957909)) (node (lf 93696104730988573316399126) (lf 1144052852743716988) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 9372080995515052818484) (lf 135804250415255) (lf 135804250415255)) (node (lf 8892402629997261095088) (lf 1022413882368851988) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 34636831121423) (lf 837764097751072812) (lf 6493947550754970746902) (lf 34636831121423)) (node (lf 12416589985) (lf 1080977167783411742) (lf 12416589985) (lf 12416589985)) (node (lf 52232909938719) (lf 8265105217603160948794) (lf 52232909938719) (lf 52232909938719)) (node (lf 66527500640313) (lf 1022439172210409508) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 188423) (lf 3309861) (lf 6789068428839538032652) (lf 188423)) (node (lf 15637881001) (lf 139646432886789) (lf 127553684439066) (lf 15637881001)) (node (lf 130306155323533) (lf 9371954890327439704108) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454243881) (lf 9371954909019137376334) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 783705509597364358) (lf 3277145) (lf 81373390077966) (lf 783705509597364358)) (node (lf 11879702701) (lf 1144031962022789206) (lf 101166881374256) (lf 11879702701)) (node (lf 132506252353737) (lf 9371981913024715604014) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980517101) (lf 9298240003512342544486) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797335) (lf 8925921287) (lf 5682272796012252938260) (lf 2214797335)) (node (lf 1531963) (lf 963865983540641822) (lf 1531963) (lf 1531963)) (node (lf 66526426882073) (lf 1008919572671742006) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007251) (lf 1022418280549646358) (lf 2007251) (lf 2007251))) (node (node (lf 6509830175) (lf 1144008872278605868) (lf 8191075027137100775446) (lf 6509830175)) (node (lf 125907840344261) (lf 138546787336222) (lf 125907840344261) (lf 125907840344261)) (node (lf 139653010940110) (lf 9372026955618059157562) (lf 139653010940110) (lf 139653010940110)) (node (lf 1121531562716496056) (lf 16845684774) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1106053) (lf 3309873) (lf 7674539165976971395084) (lf 1106053)) (node (lf 6862972516324592599178) (lf 1135009369739460666) (lf 8191210140623480274976) (lf 6862972516324592599178)) (node (lf 100949364644900102929465358) (lf 918829986595913774) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789388489) (lf 9371954913417183887446) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731956877) (lf 3539301) (lf 6493947546356924235790) (lf 9731956877)) (node (lf 3959857203) (lf 1026943869269082208) (lf 122058139484216) (lf 3959857203)) (node (lf 14564352197) (lf 918833286070501428) (lf 14564352197) (lf 14564352197)) (node (lf 7449927759) (lf 1022408384273760268) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416458905) (lf 102263641554974) (lf 7010483405318030360596) (lf 12416458905)) (node (lf 16980074677) (lf 1144013269854748702) (lf 16980074677) (lf 16980074677)) (node (lf 15101272217) (lf 1035951066443415606) (lf 15101272217) (lf 15101272217)) (node (lf 8121131061) (lf 1022421579353014298) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528894341157) (lf 1026916381478387758) (lf 8191183113528157863958) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 1144046255204073502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025113761) (lf 9298122895628379537484) (lf 123710025113761) (lf 123710025113761)) (node (lf 14093884496544902398014) (lf 12348842040) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 15235334214) (lf 548875)) (node (lf 88859811120685952419553286) (lf 1080962875541815348) (lf 7231844337501482516506) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 1144008871808253996) (lf 14564270277) (lf 14564270277)) (node (lf 128108474179749) (lf 8855473095452583051340) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403029131) (lf 3350935) (lf 6494001588452941152268) (lf 10403029131)) (node (lf 26941189349415) (lf 963883578881130574) (lf 8191210142822503530532) (lf 26941189349415)) (node (lf 1712209) (lf 9371783754641110941742) (lf 1712209) (lf 1712209)) (node (lf 109412288176133264657432618) (lf 1144039658134208602) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403111059) (lf 3391859) (lf 7674584203072756809742) (lf 10403111059)) (node (lf 12416622741) (lf 1117019160351539302) (lf 127557308317776) (lf 12416622741)) (node (lf 47834326425623) (lf 8855446060660679245876) (lf 47834326425623) (lf 47834326425623)) (node (lf 13577312605488510795824) (lf 936826794463068174) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 221197) (lf 136348502523934) (lf 8191210134026410508308) (lf 221197)) (node (lf 17114325167) (lf 927853678659469342) (lf 17114325167) (lf 17114325167)) (node (lf 53332690034775) (lf 8412634134196832010298) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523800631) (lf 1022435873407041568) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7158066364012550996100) (lf 3211543) (lf 5460875833932270125068) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 9060433974) (lf 8560117997202043240474) (lf 3825606697)) (node (lf 5167996997) (lf 8265105209906579554348) (lf 5167996997) (lf 5167996997)) (node (lf 135805324288167) (lf 9371909873022863589454) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 3211601) (lf 114358605185036) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 117656804606038) (lf 101166210285606) (lf 7010555477762724118670)) (node (lf 132505178595533) (lf 1026916379263713326) (lf 132505178595533) (lf 132505178595533)) (node (lf 1941613) (lf 9298240000213807661152) (lf 1941613) (lf 1941613))) (node (node (lf 84022336846697872777953286) (lf 3441021) (lf 7969849201842958352398) (lf 84022336846697872777953286)) (node (lf 66524279136297) (lf 918828887084204062) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653068487) (lf 1026922976333217846) (lf 135804653068487) (lf 135804653068487)) (node (lf 974965) (lf 1022435872601735188) (lf 974965) (lf 974965))) (node (node (lf 34636696870935) (lf 963864887183458348) (lf 7305604289999667413014) (lf 34636696870935)) (node (lf 13356277955) (lf 1008923970718318622) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418639) (lf 1035930175722438714) (lf 69825364418639) (lf 69825364418639)) (node (lf 113643491687329514818043960) (lf 1022418281623388198) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1237127) (lf 3375405) (lf 5682272791614206427148) (lf 1237127)) (node (lf 3959791659) (lf 918836587491065914) (lf 90170691190816) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 9371981911925203976236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642281) (lf 9372026966613175435342) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 927837190347636870) (lf 3440987) (lf 6493929531958414721038) (lf 927837190347636870)) (node (lf 11879702673) (lf 125353251864666) (lf 108863462883376) (lf 11879702673)) (node (lf 8855378520966094717072) (lf 9372062977818008420398) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 15906676941) (lf 9372081023002843512934) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410069) (lf 131950455947269) (lf 7010438369321756573716) (lf 3825410069)) (node (lf 11585104749883086422042) (lf 1080959575597105182) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12691900407449987383320) (lf 1008923970718318646) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023635) (lf 1022435872735952918) (lf 2023635) (lf 2023635))) (node (node (lf 15100813457) (lf 95666571755566) (lf 6493992586751244533782) (lf 15100813457)) (node (lf 56630151028807) (lf 1080987063388209182) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510338137) (lf 8265069198701746569292) (lf 6510338137) (lf 6510338137)) (node (lf 1040507) (lf 1022435874480783408) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646727) (lf 3522869) (lf 6051252709085342334988) (lf 1646727)) (node (lf 11068532859376786292748) (lf 963882479369502796) (lf 107762877497376) (lf 11068532859376786292748)) (node (lf 122609573945543) (lf 1008901980485500974) (lf 122609573945543) (lf 122609573945543)) (node (lf 136905372803273) (lf 9150621006130030886998) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10805715085) (lf 3457383) (lf 7674539167076483022862) (lf 10805715085)) (node (lf 12148170899) (lf 1080987064797626464) (lf 7969930293024530235454) (lf 12148170899)) (node (lf 14564237461) (lf 8855355988668131672116) (lf 14564237461) (lf 14564237461)) (node (lf 7449731119) (lf 1022431474018287628) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269787) (lf 117653515780101) (lf 87970862596116) (lf 1269787)) (node (lf 16980025517) (lf 117653515976734) (lf 16980025517) (lf 16980025517)) (node (lf 136904298930329) (lf 1035953265466703926) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980582645) (lf 1130517866014703642) (lf 16980582645) (lf 16980582645))) (node (node (lf 125906229436579) (lf 1116988374025961518) (lf 8191210135125922136086) (lf 125906229436579)) (node (lf 1646665) (lf 7527055302971760164908) (lf 1646665) (lf 1646665)) (node (lf 123709958062240) (lf 1035940071327088716) (lf 123709958062240) (lf 123709958062240)) (node (lf 140204310257855) (lf 1022435875420307518) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1044959922079203408) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1135006071204577332) (lf 8191075029336124031002) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 9371783753541599313964) (lf 15638143177) (lf 15638143177)) (node (lf 9003056068993060733092) (lf 9298239989218691383372) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476787339) (lf 3260741) (lf 7010555458514021908492) (lf 11476787339)) (node (lf 34637904994319) (lf 1008919575154917454) (lf 122056797306916) (lf 34637904994319)) (node (lf 62128917192783) (lf 8412634127599762243630) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941707) (lf 1135039055815114842) (lf 1941707) (lf 1941707))) (node (node (lf 14161240211) (lf 3539315) (lf 8191102044336818536462) (lf 14161240211)) (node (lf 31339772796967) (lf 1144040758250029158) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038389123694614) (lf 8855464075059188760628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192074417) (lf 1044959917650018318) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 172045) (lf 138547525812254) (lf 107762072190996) (lf 172045)) (node (lf 1564849) (lf 1026932871938015262) (lf 1564849) (lf 1564849)) (node (lf 53332690001999) (lf 9298077849736501100602) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114800375) (lf 15235022880) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 303109) (lf 3326231) (lf 6051171644292049518604) (lf 303109)) (node (lf 11879653543) (lf 126452763508790) (lf 8191210137324945391642) (lf 11879653543)) (node (lf 44535388872717) (lf 1008900880974168108) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394310) (lf 1080977167783510094) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891648401540) (lf 3359063) (lf 127552744914956) (lf 918828891648401540)) (node (lf 8781505959783715618958) (lf 1026938371845161046) (lf 8560145025396877279270) (lf 8781505959783715618958)) (node (lf 132506252353743) (lf 1144009971320176686) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194605) (lf 9298194966416557129828) (lf 7584194605) (lf 7584194605))) (node (node (lf 118207768879251) (lf 3383707) (lf 107761669537806) (lf 118207768879251)) (node (lf 11511308765289616048152) (lf 1080958476085461022) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571270) (lf 927853678659469366) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974931) (lf 16845537300) (lf 974931) (lf 974931))) (node (node (lf 52231030431771) (lf 1026915281966759980) (lf 8559982887014198624278) (lf 52231030431771)) (node (lf 8338874188302428700867) (lf 1117010363385823262) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105784551419033653416149022) (lf 1144016568389943354) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 136905641238745) (lf 1022425978204897318) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 204807) (lf 3359023) (lf 6789077436038792790028) (lf 204807)) (node (lf 11611234467) (lf 1008908580038639674) (lf 7010555469509138186272) (lf 11611234467)) (node (lf 1695823) (lf 810743594062610478) (lf 1695823) (lf 1695823)) (node (lf 128108608659657) (lf 1080981565830021206) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473615) (lf 3244383) (lf 7674521152677973508110) (lf 3288473615)) (node (lf 11879686289) (lf 131950321729626) (lf 127555160834096) (lf 11879686289)) (node (lf 1728595) (lf 1026919677798301748) (lf 1728595) (lf 1728595)) (node (lf 15906480301) (lf 1022398488668962828) (lf 15906480301) (lf 15906480301))) (node (node (lf 5973155865) (lf 95660598870021) (lf 6493947549655459119124) (lf 5973155865)) (node (lf 12819325083) (lf 98959670804510) (lf 12819325083) (lf 12819325083)) (node (lf 14564384921) (lf 1135024762163740726) (lf 14564384921) (lf 14564384921)) (node (lf 2056371) (lf 15234940950) (lf 2056371) (lf 2056371))) (node (node (lf 11476967587) (lf 927837189676056622) (lf 7674593214670058078230) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1117018059967332382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690018337) (lf 9150512914241415659596) (lf 53332690018337) (lf 53332690018337)) (node (lf 2089211) (lf 11811971120) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646725) (lf 3522871) (lf 7010483400919983849484) (lf 1646725)) (node (lf 95119232770189) (lf 1008918475777507404) (lf 114359947362336) (lf 95119232770189)) (node (lf 122609573945487) (lf 1135002771930923054) (lf 122609573945487) (lf 122609573945487)) (node (lf 8855486620552901755048) (lf 9372026971011221946454) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14027071633) (lf 3391851) (lf 6051252710184853962766) (lf 14027071633)) (node (lf 1482805) (lf 1144037459580928096) (lf 122058542137406) (lf 1482805)) (node (lf 118761350267028) (lf 9298086853637220974644) (lf 118761350267028) (lf 118761350267028)) (node (lf 16175194287) (lf 1044959917515800588) (lf 16175194287) (lf 16175194287))) (node (node (lf 50031738740763) (lf 9060433950) (lf 90169885884436) (lf 50031738740763)) (node (lf 34638576148511) (lf 126450682740766) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825607806998102042) (lf 1144039658134208566) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549861) (lf 1130525562596212762) (lf 16980549861) (lf 16980549861))) (node (node (lf 6641602578041397330052) (lf 1144009971924451374) (lf 8191246163922941165590) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 9297942734051098345516) (lf 7047028807) (lf 7047028807)) (node (lf 827491) (lf 1144026463994593356) (lf 827491) (lf 827491)) (node (lf 1148555360443547838) (lf 15235268670) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1204359) (lf 3326223) (lf 1044959922616074328) (lf 1204359)) (node (lf 1384489) (lf 102263641554998) (lf 8191093043734633545754) (lf 1384489)) (node (lf 6107553867) (lf 8412634126500250615852) (lf 6107553867) (lf 6107553867)) (node (lf 61029808136231) (lf 9372081008709192351820) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 7010591487311040937996) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 1080977169192976462) (lf 8191147093527231856678) (lf 91277957943849737030778894)) (node (lf 53331750395921) (lf 927837186790375470) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958091) (lf 1144052852273938522) (lf 1958091) (lf 1958091))) (node (node (lf 10182836929063844724740) (lf 3424633) (lf 7674638246268285353998) (lf 10182836929063844724740)) (node (lf 34638307680279) (lf 1135043454465704056) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653084887) (lf 9150666023434607001652) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057660081) (lf 1022401787740766228) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 52229017165851) (lf 810742499852582956) (lf 122055723565076) (lf 52229017165851)) (node (lf 12819243169) (lf 1144026463994478622) (lf 12819243169) (lf 12819243169)) (node (lf 53332689936415) (lf 8855364999165921312826) (lf 53332689936415) (lf 53332689936415)) (node (lf 17114783959) (lf 1022413883442593828) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1351813) (lf 3178785) (lf 78074720927756) (lf 1351813)) (node (lf 12416524453) (lf 136348368306230) (lf 108861986488346) (lf 12416524453)) (node (lf 114912724082829) (lf 1135001672419590188) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 8412724217184495861838) (lf 1908841) (lf 1908841))) (node (node (lf 81605370651179753903570950) (lf 3490135) (lf 6051198666989325418510) (lf 81605370651179753903570950)) (node (lf 11215841098488869093392) (lf 1117010364258517078) (lf 118758396592166) (lf 11215841098488869093392)) (node (lf 132505178579145) (lf 9150611976940543574062) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389501005) (lf 9372026978707803340900) (lf 8389501005) (lf 8389501005))) (node (node (lf 117657945956486) (lf 3506559) (lf 114358739402766) (lf 117657945956486)) (node (lf 136901614280857) (lf 95661135872030) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076798002144061472918) (lf 1026932871938015286) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111830139851395718072385586) (lf 1130491477466808342) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52231030431759) (lf 1116987273641295879) (lf 6789122477532624715798) (lf 52231030431759)) (node (lf 13758931139) (lf 125351037190174) (lf 13758931139) (lf 13758931139)) (node (lf 140202699579599) (lf 8855464078357723643962) (lf 140202699579599) (lf 140202699579599)) (node (lf 1121531563521933528) (lf 1022439172344627238) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 335889) (lf 3506479) (lf 6051225687487578062860) (lf 335889)) (node (lf 12550791339) (lf 1080966174076698682) (lf 8191183119025716002848) (lf 12550791339)) (node (lf 43435743043599) (lf 8264952088618760306734) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789404841) (lf 8412724221582542372950) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957261) (lf 3375461) (lf 82472901722126) (lf 5435957261)) (node (lf 16174686353) (lf 138547391594586) (lf 107764488110136) (lf 16174686353)) (node (lf 1728707) (lf 837768492777685044) (lf 1728707) (lf 1728707)) (node (lf 8523751535) (lf 1130488178260787212) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563877015) (lf 98965106622494) (lf 8559982885914686996500) (lf 14563877015)) (node (lf 1532085) (lf 98962086723614) (lf 1532085) (lf 1532085)) (node (lf 136903762043081) (lf 131948912263222) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056518695862450) (lf 1022407285701640218) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8338730055520019054755) (lf 95666437832750) (lf 8191147084731138834454) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 1117019159478976542) (lf 127007486173379) (lf 127007486173379)) (node (lf 6510223393) (lf 8412679180088710447180) (lf 6510223393) (lf 6510223393)) (node (lf 139105000128748) (lf 1022425979412856888) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1384601) (lf 3309881) (lf 8560009903114404757516) (lf 1384601)) (node (lf 11879686285) (lf 1035940073541779532) (lf 127554087092256) (lf 11879686285)) (node (lf 122609439662223) (lf 7896044228741662457902) (lf 122609439662223) (lf 122609439662223)) (node (lf 909421) (lf 1080987063388209242) (lf 909421) (lf 909421))) (node (node (lf 1543675923) (lf 3539307) (lf 7674566188674247294990) (lf 1543675923)) (node (lf 11363716797751741530132) (lf 1080989263820882020) (lf 127556503011396) (lf 11363716797751741530132)) (node (lf 134154915709076) (lf 1008905279020679220) (lf 134154915709076) (lf 134154915709076)) (node (lf 17114718415) (lf 1130485979371716622) (lf 17114718415) (lf 17114718415))) (node (node (lf 12483518602) (lf 125353386082334) (lf 7010555462912068419604) (lf 12483518602)) (node (lf 69823216705567) (lf 918836583665713182) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389353549) (lf 1144046255204073526) (lf 8389353549) (lf 8389353549)) (node (lf 2007221) (lf 1022407286104293408) (lf 2007221) (lf 2007221))) (node (node (lf 8412526040113757855876) (lf 918833288956182580) (lf 118757322850326) (lf 8412526040113757855876)) (node (lf 5973352521) (lf 7896017206044386557996) (lf 5973352521) (lf 5973352521)) (node (lf 1859779) (lf 9150593979034708475980) (lf 1859779) (lf 1859779)) (node (lf 3482023) (lf 1044959921273897028) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155655) (lf 3211529) (lf 1022439174492110918) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1026919680013271092) (lf 6493974574551758274586) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 94564040228908) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076773038304280612) (lf 9150611993433217990732) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1006739467) (lf 3506491) (lf 7674584201973245181964) (lf 1006739467)) (node (lf 15906218125) (lf 1135019265344110668) (lf 8560036937906308562980) (lf 15906218125)) (node (lf 8781650092566125297806) (lf 8855274920576303972398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811083) (lf 1080989262411497562) (lf 811083) (lf 811083))) (node (node (lf 10403094675) (lf 3457393) (lf 6789140487533087719438) (lf 10403094675)) (node (lf 12148170917) (lf 1144039658604183652) (lf 127556637229126) (lf 12148170917)) (node (lf 52232775720983) (lf 1144013269855060020) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129454063665) (lf 1022407284896333838) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 270363) (lf 131948911771655) (lf 101165002326036) (lf 270363)) (node (lf 11732412989545260630046) (lf 1116994970222805022) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1024097) (lf 7896125300132025040954) (lf 1024097) (lf 1024097)) (node (lf 8121147447) (lf 1022424878290599968) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 3293461) (lf 16846143582) (lf 1335443)) (node (lf 3288670245) (lf 117656670355510) (lf 96767358402586) (lf 3288670245)) (node (lf 13893197963) (lf 8855364991469339918380) (lf 13893197963) (lf 13893197963)) (node (lf 131407277777095) (lf 8855401038958056620110) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 104463000387596) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 1144027563976278094) (lf 7674674288259443916838) (lf 131403519221903)) (node (lf 101553901350691461298454544) (lf 8265105211006091182126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056363) (lf 8855473106447699329120) (lf 2056363) (lf 2056363))) (node (node (lf 810731505810817156) (lf 3375485) (lf 8560117990604973473806) (lf 810731505810817156)) (node (lf 1515577) (lf 1144052852877934716) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 918836583665713206) (lf 122609976631495) (lf 122609976631495)) (node (lf 1085498367919390896) (lf 1022421578950361108) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 52229017165839) (lf 918828890909671468) (lf 6789095455934860443670) (lf 52229017165839)) (node (lf 104465954111648) (lf 1135020364117164062) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364451407) (lf 8855401027962940342330) (lf 69825364451407) (lf 69825364451407)) (node (lf 13872496543863466164312) (lf 1044959919126413348) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 319495) (lf 3227943) (lf 7010429357724455305228) (lf 319495)) (node (lf 8560118009301034123428) (lf 139646903238710) (lf 6125057710773940551712) (lf 8560118009301034123428)) (node (lf 130305886822541) (lf 9298185928430976794668) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500754985) (lf 8855473096552094679118) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 927820697673220230) (lf 3293529) (lf 5682272792713718054926) (lf 927820697673220230)) (node (lf 97318524526737) (lf 1144031962157006934) (lf 8191210149419573297200) (lf 97318524526737)) (node (lf 132506252353681) (lf 9298239972726016966702) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177933) (lf 9372026979807314968678) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410071) (lf 113258757996549) (lf 5903633724897170210836) (lf 3825410071)) (node (lf 11585104751532957909034) (lf 95663551791134) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691792317210438467608) (lf 1026933971449659446) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007219) (lf 1130507970141470742) (lf 2007219) (lf 2007219))) (node (node (lf 53328528793625) (lf 1144008872412823596) (lf 8560009908611962896406) (lf 53328528793625)) (node (lf 15369609413) (lf 139646433181726) (lf 15369609413) (lf 15369609413)) (node (lf 1144037465621446862) (lf 9298276008120105762874) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1121530463204868280) (lf 1022418282294476848) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1187975) (lf 3375413) (lf 8191048000041778364428) (lf 1187975)) (node (lf 1417261) (lf 1144016568860000314) (lf 8560145022098342395936) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 927837185984872494) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789388457) (lf 8486529212276024311894) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10805715087) (lf 3359079) (lf 6789095451536813932558) (lf 10805715087)) (node (lf 3959873587) (lf 1026943869403299936) (lf 127555697705016) (lf 3959873587)) (node (lf 14564352149) (lf 8265060178308352278580) (lf 14564352149) (lf 14564352149)) (node (lf 7449927727) (lf 1022418279878557708) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563942553) (lf 112159112134686) (lf 7674566191972782178324) (lf 14563942553)) (node (lf 1482925) (lf 102258474139678) (lf 1482925) (lf 1482925)) (node (lf 16711885001) (lf 1080987063388209206) (lf 16711885001) (lf 16711885001)) (node (lf 8389566565) (lf 1130507970409906202) (lf 8389566565) (lf 8389566565))) (node (node (lf 88253503491431971867082756) (lf 1026916381612605486) (lf 101165136543766) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 1135043453861691422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709622460577) (lf 9371909871923351961676) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544365527102) (lf 15235219512) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 16845946950) (lf 286739)) (node (lf 127005338443943) (lf 1116991672560844852) (lf 7305631313796454940698) (lf 127005338443943)) (node (lf 15638012101) (lf 7527109346167288709164) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229124) (lf 9150621000632472748108) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476770955) (lf 3547567) (lf 7010510422517748121612) (lf 11476770955)) (node (lf 26941189349391) (lf 963883579015348302) (lf 104464611000356) (lf 26941189349391)) (node (lf 53331750412365) (lf 7600977388355065577518) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958125) (lf 1080990361923141722) (lf 1958125) (lf 1958125))) (node (node (lf 12013723795) (lf 3424627) (lf 8560027918612425900046) (lf 12013723795)) (node (lf 101716973625493) (lf 1135033558861054054) (lf 122060286967896) (lf 101716973625493)) (node (lf 52232641372183) (lf 9298167918430513791028) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488242360368) (lf 1022431474152505358) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214764557) (lf 138546786844677) (lf 104463537258516) (lf 2214764557)) (node (lf 140200551866543) (lf 963882476215304222) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690034767) (lf 8486421110491804434490) (lf 53332690034767) (lf 53332690034767)) (node (lf 7986798679) (lf 1022439171941974048) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 3227927) (lf 5534662810227242549260) (lf 1089541)) (node (lf 7046832169) (lf 123154228576310) (lf 101165404979226) (lf 7046832169)) (node (lf 42336231399437) (lf 8855401020266358947884) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608413863) (lf 1008919572671840334) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 774698310208405636) (lf 3244369) (lf 8560262104693537964044) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 1008923973201428566) (lf 7231979452087373643814) (lf 8781505959783715651750)) (node (lf 114912858316945) (lf 1080959575597465646) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584194661) (lf 9372026976508780085344) (lf 7584194661) (lf 7584194661))) (node (node (lf 84023517438318590189256710) (lf 3473789) (lf 8191210130727875624974) (lf 84023517438318590189256710)) (node (lf 11511025036863824265240) (lf 963864884028997662) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976533143) (lf 1116994970222805046) (lf 122609976533143) (lf 122609976533143)) (node (lf 958547) (lf 1022439171136667668) (lf 958547) (lf 958547))) (node (node (lf 52228882915351) (lf 94566926204972) (lf 7674539171474529533974) (lf 52228882915351)) (node (lf 13624713411) (lf 1026938369496236062) (lf 13624713411) (lf 13624713411)) (node (lf 52232641437727) (lf 1080966172667232314) (lf 52232641437727) (lf 52232641437727)) (node (lf 136905775456473) (lf 1022421580158320678) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1368199) (lf 3440941) (lf 5903633720499123699724) (lf 1368199)) (node (lf 3959808043) (lf 927843786745823290) (lf 6789149504627947126816) (lf 3959808043)) (node (lf 1062963875027697804) (lf 9150666019036560490540) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 108807751456828358694338600) (lf 9298276019115222040654) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 3473755) (lf 6789077437138304417806) (lf 1187857)) (node (lf 16174686383) (lf 125353386082394) (lf 114361021104176) (lf 16174686383)) (node (lf 8855446076609906966672) (lf 9372080992216517935150) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15906676909) (lf 9298276037806919712880) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893717) (lf 136348368306183) (lf 8191029990041315360788) (lf 5972893717)) (node (lf 94905178124557991190806554) (lf 1116988373152940062) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272279) (lf 1026938369496236086) (lf 15101272279) (lf 15101272279)) (node (lf 2023603) (lf 1022439171270885398) (lf 2023603) (lf 2023603))) (node (node (lf 123156108083344) (lf 837765197128482862) (lf 8191093041535610290198) (lf 123156108083344)) (node (lf 56630687899719) (lf 1135030259721961502) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338129) (lf 8412643151291691417676) (lf 6510338129) (lf 6510338129)) (node (lf 1007707) (lf 1022439173015715888) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187973) (lf 3408183) (lf 6125039685380314759180) (lf 1187973)) (node (lf 11068532857727317475340) (lf 112159112249420) (lf 108862389141536) (lf 11068532857727317475340)) (node (lf 131405666967751) (lf 1026916379263418414) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905372803241) (lf 9298194958719975735382) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11879456909) (lf 3506535) (lf 7969687072256372719630) (lf 11879456909)) (node (lf 12550824099) (lf 1080987064931844192) (lf 114361960628286) (lf 12550824099)) (node (lf 16443449493) (lf 9150503893848021368884) (lf 16443449493) (lf 16443449493)) (node (lf 16175194343) (lf 1022435872064864268) (lf 16175194343) (lf 16175194343))) (node (node (lf 3959676955) (lf 117653515780103) (lf 6125057704176870785044) (lf 3959676955)) (node (lf 138550948823212) (lf 6040240158) (lf 138550948823212) (lf 138550948823212)) (node (lf 9150593986187843141784) (lf 1080989262411497526) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114405) (lf 1022435873004388378) (lf 16712114405) (lf 16712114405))) (node (node (lf 99517413531813) (lf 1135002772535476270) (lf 8560145016600784257046) (lf 99517413531813)) (node (lf 4899528773) (lf 783720899202629676) (lf 4899528773) (lf 4899528773)) (node (lf 123709957996704) (lf 1080976068271882316) (lf 123709957996704) (lf 123709957996704)) (node (lf 140203773386943) (lf 1022439173955239998) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 15235416144) (lf 1335429)) (node (lf 1035920284480454790) (lf 1144013270325116980) (lf 8560009910810986151962) (lf 1035920284480454790)) (node (lf 1663051) (lf 7896125292435443646508) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 9372026965513663807564) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624270987) (lf 3293509) (lf 7674638245168773726220) (lf 13624270987)) (node (lf 34637770711055) (lf 1008919575289135182) (lf 127554355527716) (lf 34637770711055)) (node (lf 53331750412305) (lf 8855355985369596788782) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941675) (lf 1144046255204073562) (lf 1941675) (lf 1941675))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 8560036925811680657422) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 1135039056419192944) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110882003) (lf 9371972909123995729972) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507191877809) (lf 15234875406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18144022454295) (lf 139646903238686) (lf 8560181044298291658772) (lf 18144022454295)) (node (lf 1564833) (lf 1080976068271767582) (lf 1564833) (lf 1564833)) (node (lf 69825498701911) (lf 9371864826031473524794) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712130791) (lf 16845635616) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 565253) (lf 3408159) (lf 6124958620587021942796) (lf 565253)) (node (lf 12416524455) (lf 126452897726518) (lf 8560145018799807512602) (lf 12416524455)) (node (lf 5436448781) (lf 1026915279752085548) (lf 5436448781) (lf 5436448781)) (node (lf 9076870068535266394278) (lf 1117005965339344974) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171471) (lf 3408215) (lf 5534689832924518449166) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1035945570965700694) (lf 104464745218086) (lf 8781505959233624260750)) (node (lf 123709085573265) (lf 8855446057362144362542) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389501029) (lf 9371981942711529554020) (lf 8389501029) (lf 8389501029))) (node (node (lf 83573018345606) (lf 3408255) (lf 8560181040999756775438) (lf 83573018345606)) (node (lf 12416622761) (lf 1135001672419213342) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 963882476215304246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974899) (lf 1022401787874983958) (lf 974899) (lf 974899))) (node (node (lf 34636696838159) (lf 1035922481221517356) (lf 84672461881366) (lf 34636696838159)) (node (lf 1613893) (lf 1135024762163740702) (lf 1613893) (lf 1613893)) (node (lf 123710025162959) (lf 8855446063959214129210) (lf 123710025162959) (lf 123710025162959)) (node (lf 136905641238713) (lf 936839988602601510) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 335879) (lf 3408175) (lf 7010438364923710062604) (lf 335879)) (node (lf 12550774955) (lf 1026922978548154426) (lf 7674638256163890004000) (lf 12550774955)) (node (lf 52232238784583) (lf 6862999539014284247086) (lf 52232238784583) (lf 52232238784583)) (node (lf 128108608659625) (lf 1117010363385856086) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 3277151) (lf 7969669057857863204878) (lf 5435957263)) (node (lf 16174686381) (lf 131950455947354) (lf 7674701319752812838968) (lf 16174686381)) (node (lf 6107619411) (lf 1135006070465806388) (lf 6107619411) (lf 6107619411)) (node (lf 9298240007367613317292) (lf 1022399588180606988) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893333) (lf 95666437472286) (lf 6789095454835348815892) (lf 10268893333)) (node (lf 12550824091) (lf 837768490630152222) (lf 12550824091) (lf 12550824091)) (node (lf 123709622509769) (lf 1144031961552699446) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859795) (lf 16845553686) (lf 1859795) (lf 1859795))) (node (node (lf 12013838499) (lf 927837189810274350) (lf 8560036930209727168534) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 1135032458745249822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332689952801) (lf 9298086866831360507980) (lf 53332689952801) (lf 53332689952801)) (node (lf 2056379) (lf 15235153968) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253521) (lf 3211577) (lf 7231844329804901122060) (lf 1253521)) (node (lf 11611234445) (lf 1026932874152804428) (lf 8191327234213792120864) (lf 11611234445)) (node (lf 131405666967695) (lf 1144009971319881774) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150634525732254580904) (lf 9298276023513268551766) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14027202705) (lf 3441003) (lf 6493974567954688507918) (lf 14027202705)) (node (lf 31339638579237) (lf 1144037459715145824) (lf 127556100358206) (lf 31339638579237)) (node (lf 134154915823764) (lf 963869282344288308) (lf 134154915823764) (lf 134154915823764)) (node (lf 17114718439) (lf 15234859020) (lf 17114718439) (lf 17114718439))) (node (node (lf 102264984453258) (lf 123154228576286) (lf 7010510426915794632724) (lf 102264984453258)) (node (lf 69823216705591) (lf 136347495350302) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510305357) (lf 1117019159478976566) (lf 6510305357) (lf 6510305357)) (node (lf 2072821) (lf 1044959918455324698) (lf 2072821) (lf 2072821))) (node (node (lf 8412490009117514285188) (lf 98964972421172) (lf 108861718052886) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 9371729710346070769708) (lf 5436416069) (lf 5436416069)) (node (lf 843875) (lf 8412724216084984234060) (lf 843875) (lf 843875)) (node (lf 1148555359906676926) (lf 16845881406) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 15235481688) (lf 1335431)) (node (lf 2751782949) (lf 112159112134710) (lf 90170288537626) (lf 2751782949)) (node (lf 13893214411) (lf 8486421102795223040044) (lf 13893214411) (lf 13893214411)) (node (lf 65427854647335) (lf 963883575995449422) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155085) (lf 3260743) (lf 101164465455116) (lf 1155085)) (node (lf 97318524510375) (lf 1080977169327194190) (lf 8560081975002093977638) (lf 97318524510375)) (node (lf 62128917192777) (lf 8265069182209072152622) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958059) (lf 8486529217773582450784) (lf 1958059) (lf 1958059))) (node (node (lf 99516071190675) (lf 3449251) (lf 8191147080333092323342) (lf 99516071190675)) (node (lf 34638307581975) (lf 1135043454599921784) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 9298239976024551850036) (lf 122610110881943) (lf 122610110881943)) (node (lf 132506789224625) (lf 1022405086275698708) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18144022421519) (lf 94566925910060) (lf 127553281785876) (lf 18144022421519)) (node (lf 1515697) (lf 963883575726948382) (lf 1515697) (lf 1515697)) (node (lf 69825498701855) (lf 9150512904345811009594) (lf 69825498701855) (lf 69825498701855)) (node (lf 16577781975) (lf 1022418281489170468) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1613957) (lf 3244321) (lf 5682263784414951669772) (lf 1613957)) (node (lf 15637749925) (lf 136348502523958) (lf 114359544709146) (lf 15637749925)) (node (lf 112713566560397) (lf 1144008871808548908) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454243941) (lf 8486511193479468286030) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81605370723237347941498886) (lf 3178841) (lf 7010429358823966933006) (lf 81605370723237347941498886)) (node (lf 11216124826914795094032) (lf 1117010364392734806) (lf 122056931524646) (lf 11216124826914795094032)) (node (lf 132506252353741) (lf 9298185929530488422446) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389500973) (lf 9298276031209849946212) (lf 8389500973) (lf 8389500973))) (node (node (lf 117657878806662) (lf 3539327) (lf 118756785979406) (lf 117657878806662)) (node (lf 16711622825) (lf 837765192095219742) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 1080976068271767606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 1022407285433204758) (lf 2023669) (lf 2023669))) (node (node (lf 86441664369572614550798358) (lf 1116987274648551468) (lf 7010483406417541988374) (lf 86441664369572614550798358)) (node (lf 125907840311491) (lf 126450683035678) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144037465621446862) (lf 9298194943326812946490) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1121531563521933496) (lf 1130525563401519142) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 598033) (lf 3522863) (lf 6125012663782550487052) (lf 598033)) (node (lf 11745452171) (lf 1116994971095728186) (lf 101165807632416) (lf 11745452171)) (node (lf 52232104501263) (lf 9150395804158429397038) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835915977) (lf 8486511197877514797142) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288604689) (lf 3391845) (lf 5903651735997144842254) (lf 3288604689)) (node (lf 8855234388183685070992) (lf 138547525812314) (lf 108863999754296) (lf 8855234388183685070992)) (node (lf 1728659) (lf 8855274923874838855732) (lf 1728659) (lf 1728659)) (node (lf 7584211023) (lf 1022405085738827788) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805780629) (lf 8925921310) (lf 84672327663636) (lf 10805780629)) (node (lf 1532077) (lf 1008905279020367902) (lf 1532077) (lf 1532077)) (node (lf 136903762043033) (lf 138546787336246) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007157) (lf 1022408385213284378) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 95666572050478) (lf 96767089967126) (lf 1351717)) (node (lf 127008023044291) (lf 1135033558256893982) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332287299617) (lf 8486466156383682871372) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089087) (lf 1022435875017654328) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646745) (lf 3359035) (lf 87970325725196) (lf 1646745)) (node (lf 15906250925) (lf 1080976069681348684) (lf 6789149506826970382372) (lf 15906250925)) (node (lf 131406606491791) (lf 837765194242801710) (lf 131406606491791) (lf 131406606491791)) (node (lf 892971) (lf 1117015860944044122) (lf 892971) (lf 892971))) (node (node (lf 1812111379) (lf 3285391) (lf 8191075022739054264334) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 1117018060839911524) (lf 114362497499206) (lf 11363716796102272647188)) (node (lf 1761367) (lf 1026919677798596660) (lf 1761367) (lf 1761367)) (node (lf 17114718383) (lf 1022401787338113038) (lf 17114718383) (lf 17114718383))) (node (node (lf 102264984453258) (lf 126452763508766) (lf 8560081965106489327636) (lf 102264984453258)) (node (lf 34638307647519) (lf 102260621656094) (lf 34638307647519) (lf 34638307647519)) (node (lf 745549) (lf 1135043453861691446) (lf 745549) (lf 745549)) (node (lf 2023543) (lf 1022408385615937568) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 927840488210939956) (lf 122055857782806) (lf 1368103)) (node (lf 7047094345) (lf 810742496966901804) (lf 7047094345) (lf 7047094345)) (node (lf 1859747) (lf 9298167931624653324364) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 15235317828) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3227913) (lf 1130525565549002822) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1026919677798285319) (lf 6789122479731647971354) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 1008900880973873196) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076771388835266596) (lf 9298185946023162839116) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812062219) (lf 3522875) (lf 8191093036038052151308) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 1144026464464650316) (lf 91270471270436) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 9150422825756193669166) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811051) (lf 1117018059967332442) (lf 811051) (lf 811051))) (node (node (lf 12013707411) (lf 3482023) (lf 7231862345302922264590) (lf 12013707411)) (node (lf 12148170901) (lf 1144039658738401380) (lf 118761215164496) (lf 12148170901)) (node (lf 48934106488855) (lf 8412724202890844700724) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992464) (lf 1022413881966198798) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812111373) (lf 131950455947294) (lf 7674701299961603538964) (lf 1812111373)) (node (lf 12819325103) (lf 1135009369000722462) (lf 12819325103) (lf 12819325103)) (node (lf 1024077) (lf 918836584605384762) (lf 1024077) (lf 1024077)) (node (lf 8523800679) (lf 1022425977802244128) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597587) (lf 3326229) (lf 15571116136) (lf 1597587)) (node (lf 3825541157) (lf 117656804573238) (lf 7010591495007622332442) (lf 3825541157)) (node (lf 927853687049044106) (lf 9298086849239174463532) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407277777063) (lf 9150548944137946316878) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112709673787531) (lf 3490127) (lf 107761535320076) (lf 112709673787531)) (node (lf 105015105872015) (lf 1144027564110495822) (lf 8191183122324250886182) (lf 105015105872015)) (node (lf 101553901350691461164236816) (lf 9298122879135705120814) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1663147) (lf 9298194964217533874272) (lf 1663147) (lf 1663147))) (node (node (lf 1237015) (lf 3391869) (lf 101164599672846) (lf 1237015)) (node (lf 31339772813337) (lf 94561624227870) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976631447) (lf 102260621656118) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367650955440) (lf 1022425976996937748) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 52231030448159) (lf 918828891043889196) (lf 7010456384819777716246) (lf 52231030448159)) (node (lf 1597507) (lf 1144027563506122782) (lf 1597507) (lf 1597507)) (node (lf 52232909873183) (lf 1008908577555562554) (lf 52232909873183) (lf 52232909873183)) (node (lf 13872496543863466164280) (lf 15235055652) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 581639) (lf 3260711) (lf 8191020978444014092300) (lf 581639)) (node (lf 1400875) (lf 139646432886791) (lf 6493992592248802672672) (lf 1400875)) (node (lf 1062963875027697860) (lf 9371972904725949218860) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66528037642341) (lf 9371981930616901648462) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7600842263877932630150) (lf 3342681) (lf 5903633721598635327502) (lf 7600842263877932630150)) (node (lf 132503030849709) (lf 123154228576346) (lf 104465416306736) (lf 132503030849709)) (node (lf 8855446076609906966728) (lf 9372026949020989390894) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175177901) (lf 9298276032309361573990) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893719) (lf 125353386082309) (lf 6051207677487115059220) (lf 5972893719)) (node (lf 11585104751532957909018) (lf 1008901980485435422) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12691900403601495359512) (lf 1144027563506122806) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056439) (lf 1022425977131155478) (lf 2056439) (lf 2056439))) (node (node (lf 10625756950164884619280) (lf 810743599364210734) (lf 87970996813846) (lf 10625756950164884619280)) (node (lf 8412634141899923931268) (lf 1026943867054456862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139652943757518) (lf 9372080998813587701818) (lf 139652943757518) (lf 139652943757518)) (node (lf 2056315) (lf 1022425978875985968) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1253511) (lf 3424565) (lf 8559982881516640485388) (lf 1253511)) (node (lf 26941055082509) (lf 927853682350473292) (lf 104464342564896) (lf 26941055082509)) (node (lf 122609573945547) (lf 963865983540707374) (lf 122609573945547) (lf 122609573945547)) (node (lf 136904835899593) (lf 9150611998930776129622) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456911) (lf 3408231) (lf 7010456380421731205134) (lf 11879456911)) (node (lf 12550840499) (lf 1035951068523839584) (lf 8191246185913173721150) (lf 12550840499)) (node (lf 14161584277) (lf 8412634130898297126964) (lf 14161584277) (lf 14161584277)) (node (lf 8523735119) (lf 1022421578413490188) (lf 8523735119) (lf 8523735119))) (node (node (lf 14564139161) (lf 112159246352414) (lf 8191075026037589147668) (lf 14564139161)) (node (lf 2072757) (lf 112155286749214) (lf 2072757) (lf 2072757)) (node (lf 16711884953) (lf 1135030259721961526) (lf 16711884953) (lf 16711884953)) (node (lf 8389566517) (lf 1022425977399590938) (lf 8389566517) (lf 8389566517))) (node (node (lf 88255274378863047984037892) (lf 1035923580733145134) (lf 7674701301061115166742) (lf 88255274378863047984037892)) (node (lf 8486466157489772093574) (lf 1144050653250650142) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709958062288) (lf 1008918473160212556) (lf 123709958062288) (lf 123709958062288)) (node (lf 115457101795695841518534718) (lf 16845832248) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548883) (lf 3195149) (lf 1022435876628267088) (lf 548883)) (node (lf 127005338427555) (lf 1116991671687872519) (lf 7674566195271317061658) (lf 127005338427555)) (node (lf 14564335817) (lf 837764094731173932) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229092) (lf 9371981929517390020684) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624254603) (lf 3195205) (lf 7231871351402665394188) (lf 13624254603)) (node (lf 34637904994343) (lf 113258623877198) (lf 107763145932836) (lf 34637904994343)) (node (lf 62127843434573) (lf 918829987535618094) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941731) (lf 1135033558256894042) (lf 1941731) (lf 1941731))) (node (node (lf 14161207443) (lf 3473779) (lf 90169483231246) (lf 14161207443)) (node (lf 12148056213) (lf 1135033558995271782) (lf 127557845188696) (lf 12148056213)) (node (lf 103367511432038939215151174) (lf 9371954894725486215220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312604388730732592) (lf 1022435872199081998) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 270357) (lf 138547391594526) (lf 7305793440084505690132) (lf 270357)) (node (lf 139650796044462) (lf 112156226453534) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825498701915) (lf 8855355991966666555450) (lf 69825498701915) (lf 69825498701915)) (node (lf 7986798647) (lf 1130525562998865952) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 106501) (lf 3277079) (lf 5682236762817187397644) (lf 106501)) (node (lf 7046897705) (lf 123154362794038) (lf 7674701303260138422298) (lf 7046897705)) (node (lf 5167996941) (lf 9298122878036193493036) (lf 5167996941) (lf 5167996941)) (node (lf 131407143297191) (lf 1026933971449757774) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918813498284261508) (lf 3260753) (lf 118756651761676) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 1008923973335646294) (lf 7674701309857208188966) (lf 8781442908838841073806)) (node (lf 123709085573321) (lf 1116988373153300526) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389533805) (lf 9298276029010826690656) (lf 8389533805) (lf 8389533805))) (node (node (lf 84023517546404981246148614) (lf 3539325) (lf 8560145012202737745934) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 94564040146974) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804653068439) (lf 1135009369000722486) (lf 135804653068439) (lf 135804653068439)) (node (lf 958515) (lf 1044959918052671508) (lf 958515) (lf 958515))) (node (node (lf 34636696870927) (lf 94567060422700) (lf 7969687076654419230742) (lf 34636696870927)) (node (lf 13624729795) (lf 1035945568885194782) (lf 13624729795) (lf 13624729795)) (node (lf 69825364418591) (lf 1116994970223067194) (lf 69825364418591) (lf 69825364418591)) (node (lf 136905775456441) (lf 1130507971215212582) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1630343) (lf 3457325) (lf 6051207673089068548108) (lf 1630343)) (node (lf 3959775243) (lf 963872583764852794) (lf 91270202834976) (lf 3959775243)) (node (lf 1062962225558880396) (lf 9372062976718496792620) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789404901) (lf 9372081009808703979598) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1140973581) (lf 3490139) (lf 7010438366023221690382) (lf 1140973581)) (node (lf 132503030849681) (lf 126452763508826) (lf 118759067680816) (lf 132503030849681)) (node (lf 8855446076609906933904) (lf 918833285130797108) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16980484301) (lf 9372081028500401651824) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825475609) (lf 94566925828126) (lf 82473304375316) (lf 3825475609)) (node (lf 12819325107) (lf 1135002771930857502) (lf 12819325107) (lf 12819325107)) (node (lf 14564384969) (lf 1035945568885194806) (lf 14564384969) (lf 14564384969)) (node (lf 2056419) (lf 1130525562327777302) (lf 2056419) (lf 2056419))) (node (node (lf 2617548835) (lf 918829990421299246) (lf 90170020102166) (lf 2617548835)) (node (lf 56630687948871) (lf 1144037459110920222) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510338081) (lf 8486430127586663841868) (lf 6510338081) (lf 6510338081)) (node (lf 1007675) (lf 1130525564072607792) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253509) (lf 3424567) (lf 6493974566855176880140) (lf 1253509)) (node (lf 97318390292621) (lf 112159246467148) (lf 7969930276531855818784) (lf 97318390292621)) (node (lf 114912858267791) (lf 1035923578652377134) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579048063176) (lf 9150666042126304673878) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14026940557) (lf 3260777) (lf 8191048001141289992206) (lf 14026940557)) (node (lf 12550824083) (lf 1135030260326170720) (lf 8191327250706466537534) (lf 12550824083)) (node (lf 16443285653) (lf 9371864822732938641460) (lf 16443285653) (lf 16443285653)) (node (lf 17114734831) (lf 1022439170599796748) (lf 17114734831) (lf 17114734831))) (node (node (lf 6107160603) (lf 117656804573214) (lf 7231862348601457147924) (lf 6107160603)) (node (lf 1564735) (lf 123151745204254) (lf 1564735) (lf 1564735)) (node (lf 6376087579) (lf 1117018059967332406) (lf 6376087579) (lf 6376087579)) (node (lf 2040053) (lf 1130522264061280282) (lf 2040053) (lf 2040053))) (node (node (lf 125905692598437) (lf 1135002772669693998) (lf 104463671476246) (lf 125905692598437)) (node (lf 5436416071) (lf 8264925065921484406828) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976446263456) (lf 1117004865827717196) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443678942) (lf 1130525565012131902) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 16846028880) (lf 1597573)) (node (lf 1035923583082487942) (lf 1144013270459334708) (lf 87971265249306) (lf 1035923583082487942)) (node (lf 5302231115) (lf 918828888023990316) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 9298276018015710412876) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3342661) (lf 8560081960708442816524) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 1026933973664432206) (lf 6789194543922755797030) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 9298077843139431333934) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958115) (lf 1135043453861691482) (lf 1958115) (lf 1958115))) (node (node (lf 1220629) (lf 3375481) (lf 91268994875406) (lf 1220629)) (node (lf 34638441930775) (lf 1135039056553410672) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 8855473082258443518004) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057856721) (lf 16845488142) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18144022454287) (lf 139647037456414) (lf 114359142055956) (lf 18144022454287)) (node (lf 12819308721) (lf 1117004865827602462) (lf 12819308721) (lf 12819308721)) (node (lf 53332690001951) (lf 927843783860142138) (lf 53332690001951) (lf 53332690001951)) (node (lf 16712130775) (lf 1022408385884373028) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1155205) (lf 3490079) (lf 6493893502061884063756) (lf 1155205)) (node (lf 15637749927) (lf 131950321729590) (lf 104463939911706) (lf 15637749927)) (node (lf 5167947789) (lf 1080958476085837868) (lf 5167947789) (lf 5167947789)) (node (lf 8781695141208057757862) (lf 1135020364117262414) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 43433863667727) (lf 3424599) (lf 5682263785514463297550) (lf 43433863667727)) (node (lf 1450033) (lf 1035945571099918422) (lf 108862791794726) (lf 1450033)) (node (lf 132505178595473) (lf 9298167915131978907694) (lf 132505178595473) (lf 132505178595473)) (node (lf 7315693645) (lf 9150666049822886068324) (lf 7315693645) (lf 7315693645))) (node (node (lf 963853893275631750) (lf 3441023) (lf 108861181181966) (lf 963853893275631750)) (node (lf 16711622837) (lf 1144008871808172062) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571222) (lf 112156226453558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811059) (lf 1130488178931875862) (lf 811059) (lf 811059))) (node (node (lf 52228882882575) (lf 1080958477495304236) (lf 6051252714582900473878) (lf 52228882882575)) (node (lf 11953832472922519257092) (lf 1144031961552699422) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140202833862871) (lf 9298167921729048674362) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905641107641) (lf 1022431475763118118) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 598023) (lf 3440943) (lf 82472767504396) (lf 598023)) (node (lf 11611234443) (lf 1026922978682372154) (lf 96767761055776) (lf 11611234443)) (node (lf 44535523106831) (lf 7527082325669036064814) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803303) (lf 1135024762163773526) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214731789) (lf 3318163) (lf 8191029986742780477454) (lf 2214731789)) (node (lf 132503030833297) (lf 136348368306266) (lf 8191210153817619808312) (lf 132503030833297)) (node (lf 5839151171) (lf 1144013269854765108) (lf 5839151171) (lf 5839151171)) (node (lf 1957999) (lf 693631315072991244) (lf 1957999) (lf 1957999))) (node (node (lf 10805780631) (lf 95666571690014) (lf 7010456383720266088468) (lf 10805780631)) (node (lf 12550758555) (lf 918833285130780702) (lf 12550758555) (lf 12550758555)) (node (lf 136904298930391) (lf 123151745499190) (lf 136904298930391) (lf 136904298930391)) (node (lf 1859763) (lf 1022405086678351898) (lf 1859763) (lf 1859763))) (node (node (lf 11476983971) (lf 963865986695086126) (lf 91269531746326) (lf 11476983971)) (node (lf 127007486189767) (lf 1144039658134208542) (lf 127007486189767) (lf 127007486189767)) (node (lf 6510288977) (lf 9371873843126332932172) (lf 6510288977) (lf 6510288977)) (node (lf 2072701) (lf 16845766704) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384593) (lf 3227961) (lf 7674566187574735667212) (lf 1384593)) (node (lf 11879686309) (lf 1026932874287022156) (lf 118757993938976) (lf 11879686309)) (node (lf 122609439695047) (lf 7527109347266800336942) (lf 122609439695047) (lf 122609439695047)) (node (lf 9150666052579047833768) (lf 9372081014206750490710) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7674638256168252850316) (lf 3457387) (lf 6789122473134578204686) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 1035953267547095140) (lf 114362363281476) (lf 31339638464533)) (node (lf 1098997070428668052) (lf 8855401024664405458996) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16040911055) (lf 16845471756) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403070090) (lf 123154362794014) (lf 7231871355800711905300) (lf 10403070090)) (node (lf 34638576082975) (lf 138546787041310) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389402715) (lf 1144040757645852726) (lf 8389402715) (lf 8389402715)) (node (lf 2007269) (lf 15234973722) (lf 2007269) (lf 2007269))) (node (node (lf 8412526037914533249156) (lf 837768495663366196) (lf 114359276273686) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 810742494550982700) (lf 5973286981) (lf 5973286981)) (node (lf 1876195) (lf 8486511192379956658252) (lf 1876195) (lf 1876195)) (node (lf 9408965512754617893054) (lf 1022425980218163268) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204363) (lf 3195157) (lf 16846094424) (lf 1204363)) (node (lf 3288670247) (lf 112159246352438) (lf 7010510430214329516058) (lf 3288670247)) (node (lf 13758980291) (lf 8855355984270085161004) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798918) (lf 8265105228598277226574) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3020005387) (lf 3293511) (lf 7674701295563557027852) (lf 3020005387)) (node (lf 97318524510351) (lf 1117005965339246599) (lf 96768163708966) (lf 97318524510351)) (node (lf 62128917192721) (lf 9298086850338686091310) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859787) (lf 8855464099248444571744) (lf 1859787) (lf 1859787))) (node (node (lf 10268876947) (lf 3473785) (lf 8560081961807954444302) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 1144050653720461432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 9298276004821570879540) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587536) (lf 1022407285298987028) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 34636831121431) (lf 94567060127788) (lf 5903651740395191353366) (lf 34636831121431)) (node (lf 1515681) (lf 113255738097694) (lf 1515681) (lf 1515681)) (node (lf 52232909938767) (lf 9298086856935755857978) (lf 52232909938767) (lf 52232909938767)) (node (lf 1144050661371723990) (lf 1022421580024102948) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1105927) (lf 3227941) (lf 5903624713299868942348) (lf 1105927)) (node (lf 12416589993) (lf 138547391594550) (lf 118757591285786) (lf 12416589993)) (node (lf 130306155323589) (lf 8855446056262632734764) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500755045) (lf 8855446074954330406990) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 113811198713999) (lf 3211609) (lf 8191020979543525720078) (lf 113811198713999)) (node (lf 11216124826914660876304) (lf 1135024762768031830) (lf 127554489745446) (lf 11216124826914660876304)) (node (lf 123709085556881) (lf 9371972905825460846638) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315497005) (lf 9372063007504822370404) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 9059942405) (lf 122055320911886) (lf 1253401)) (node (lf 16711622809) (lf 918829986595848222) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 1135019264605519926) (lf 1777753) (lf 1777753)) (node (lf 2056437) (lf 1022408384944848918) (lf 2056437) (lf 2056437))) (node (node (lf 86441664369572064459407374) (lf 1135001673023848492) (lf 7674566193072293806102) (lf 86441664369572064459407374)) (node (lf 15369543875) (lf 131948912263198) (lf 15369543875) (lf 15369543875)) (node (lf 123160269340878) (lf 9150666026733141884986) (lf 123160269340878) (lf 123160269340878)) (node (lf 1121531563521802424) (lf 1044959919260631078) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 598041) (lf 3178801) (lf 6789095450437302304780) (lf 598041)) (node (lf 12550758563) (lf 1116994971229945914) (lf 7674701306558673305632) (lf 12550758563)) (node (lf 100949364644900102929465414) (lf 9371756733043346669614) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136904835915945) (lf 8855446079352376918102) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5436088337) (lf 3424613) (lf 6051225688587089690638) (lf 5436088337)) (node (lf 1466419) (lf 139646903238746) (lf 114361557975096) (lf 1466419)) (node (lf 14430134467) (lf 9371783757939645825076) (lf 14430134467) (lf 14430134467)) (node (lf 7584210991) (lf 1130491476795719692) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416393365) (lf 9060139038) (lf 6493974571253223391252) (lf 12416393365)) (node (lf 2072763) (lf 1080962874132037662) (lf 2072763) (lf 2072763)) (node (lf 15101272265) (lf 139646433181750) (lf 15101272265) (lf 15101272265)) (node (lf 8389599349) (lf 1022413882771505178) (lf 8389599349) (lf 8389599349))) (node (node (lf 55528357437477) (lf 1008901982968873006) (lf 7674674279463350894614) (lf 55528357437477)) (node (lf 127008023109831) (lf 1144040757645852702) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025179345) (lf 8855401037858544992332) (lf 123710025179345) (lf 123710025179345)) (node (lf 14093884496544902529118) (lf 1022439173552586808) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1646761) (lf 3391803) (lf 6125057699778824273932) (lf 1646761)) (node (lf 130304007577741) (lf 1117004866700378188) (lf 7010510435711887654948) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 8264979110216524578862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909411) (lf 1135030259721961562) (lf 909411) (lf 909411))) (node (node (lf 1812127763) (lf 3375473) (lf 8560009904213916385294) (lf 1812127763)) (node (lf 11363716797751741415444) (lf 1117018059967332359) (lf 8191327255104513048646) (lf 11363716797751741415444)) (node (lf 48934106587207) (lf 1080962874132348980) (lf 48934106587207) (lf 48934106587207)) (node (lf 16040714415) (lf 1130488178395004942) (lf 16040714415) (lf 16040714415))) (node (node (lf 102264984453258) (lf 126452897726494) (lf 96766955749396) (lf 102264984453258)) (node (lf 69823216672815) (lf 1008908577555300382) (lf 69823216672815) (lf 69823216672815)) (node (lf 1024091) (lf 1144050653250650166) (lf 1024091) (lf 1024091)) (node (lf 8523817079) (lf 1022413883174158368) (lf 8523817079) (lf 8523817079))) (node (node (lf 56628003282983) (lf 963869285229969460) (lf 127553416003606) (lf 56628003282983)) (node (lf 7047159881) (lf 8855247897879028072492) (lf 7047159881) (lf 7047159881)) (node (lf 1876069) (lf 9371954907919625748556) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 16845930564) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5c22b8a98a8cf1cfc3a389e50f7a1efca288e0728ce51a4a3587470e7e1efc2b0857f1cf151ae2ed9016a8d319ac33694638ac251a42bb946315c951a65668e79098216046f454678e7e1d1c4f294658ace1efa566cacd15960202a2bc5a10b4a3882572cae315ca02029afd42b10d1295e998886c93cb515c3dc901f0cae19ac12194511c0e1a9434c8391073e0e7419f8ff51f2a1c947eb85d928c64d7c4f28fc3055a0a3c4f149e58fa60cfc58387d526a6514c52b837913c9518e26084c51bea15ec73c54618a96202603088091185516ea2d8806a8bf0fec0a885dd0a96129ca2ec8c128b7245445642d785ae0202a2cd0170d4600f401b844b1ffe3bdc2198a74a8af1a64a2ac39d0e41514e352869926f2020402482b4907f245441f4b07960a2c1c04054518e8e1a6439f86610e42513e1ce87bca89b03a4040534f927250aca0e4ea182ce02020bdc2cd074905e60bd801f02f13a262ab85369c0f3a2470385791d41381e7448b0316024d3c2be8e06a8971694714534f8e8e1a8c34c873f097a1c9438f844d048219ac07680810ad607249a7544985b60b6404054478de60ac2a22c349287e15ca27dc22503c913ce279874309f5510e1d883ab09e1510617782ed27a14f5e3e986fd27ad50fe443888d11a150f63e987990dea1fc2a1dc7cf06ea4fb2a0fc791283d4e863e893a0916f247445b543991b2229aa1bd2f90c024a4aa1ac0f5010150ce4468886a8630b0c156542f85860ac2a16c8712857241c47553a78d164e9c44153a58f9e0dd49d254298f9e0b941b98344a84f24c443e87e18f961f8439a8344a84b133449254238f0e1b843ef542181ce0312a0fc129064550761e7861ea83702440bb5419830a063c8ab54178956120aa0ac41d088d504e2068080a82320240304877922a21daa07c23d0ced5036462887b91ae21eaa05c4d50a214fde2a693f6a8131f541c687f49003200442554078d8a1c7aa02c6db0fbd500e379872491ef23dc34554018dde1fba9ffc6f30559249e3cd87ee8ff31fe449353fd900224943ec53fb84b61aa29fcc3c5088d4f969f288b6a7ef136429b53f58e8a1d6427a53f38a7e13d23f2c7cb0fc94fc603c807d03994fbe37787f4a7db1e2c3f1538f80c24e3c19953eb821605da9f4c10b0279340610192b099db1dd427a485d89b61374015453b8a7633b4367885c8a7715f468045358a761d2c29a53e78dd21f2c3c5837f0fc14f9648e8936a7c71094211802aa7c323cc9efc7cb0f0e1b843f053dd8bea188a9edc5f90dee0f7c3ce8638a7b310749e053d7871a1fc29eac2370462183a478c5f90bfa084a467c80111e21a2a3fec7fd119d4f4e49488c8a7a3108420f802aa79f009c0bb53cd8eea153427a53cb8c7a18829e4d3af126d4f1e2fd85fd00554f163c485ab0fbd4f0e493892912014eb698b88fe90a71acc9d6870910a624cc47f53c18da64df29dfc6db277b1f2c3f053bb8d961aa29dcc5f70ee61b2430753b7a4ce4ed68c6818d21494ece15c870a91e74e7449848558bea1a2c47987f910aa239c49a829b0c4611743f3485da762347a3fdc5f510fe220c3fc87fb10aa239c47b829b10ba188a9d8c57f1a01217622d868a8fff1ffc42e485790ae4ebe48e88e8a75b092415c8296a63f4c7c34553ab91d6241c45c53a98fce4e6414b53a7920e23da9a2c17126894e961728344a7470934172834c8fbf1f2c3ef53a18eea1f6a9cfc4d5083615ca9cec93312494e6e4838858a73321644838938826f032c064801f00ea04da9cbc2110df208529cac037021204929c9c331272301849c7c879101323f4404538d87560f8a9c5c03b046207440fb40ad806e09ec05641098212041c3ad53898bc61c9228ac5150a361d6a9c3c03902be02029c2c62d080e4dc29c1c04f075e10741f053819f0e0fbc7c4447788ee0ebc1f05313a6264dfc1f383e508d60eac223537f8802100c223531388ee4c4a9bec7d504aa1aa29bdc6f7083a1aa29b8c04d26e14de6026823501014dde0828124a6eb08ac1965373820a057c0925371842a00a41f2536f880611ac267536d809e101c040536ba4f61c1493953698bf21f4c3cc875aa6cf0a049b1536586a605d29b1c03701594d76026935ca6c308c402681d104294d7e026823526bb085400a8080a6b7013411982169133248444c53598fa61e4c9aa5357897202020dfc34d037e21fc4948834a6ab1bf41c587f0a6a70cf419f8080a6a31f2c3c583810fcd4d3e2f887bf0f7603bc19e833f269b1044040534b921a247444053498f960dec99f93330fcd4d1e37f8488899b24cc43e44c7898e01e4266532d8d7e4cb29a2c7cb06f21ba412687e526660d22993c5f30ed21ae499353438bee18329a0c82d122a205a99fc7cb06f605b41258348a67b05cc1a6533b825206f299cc1f1266f17dc1e28614a66b1d9c35e87d8a65f1f2c99a53258f964cbc4008925264a21fc3fc8935266b1f8c3f2872b0cf61f62992c3470e5e4c92999c935266324a443f532f8f9621f449883470e6a1f8a996c0a304d94cae1718344a65315e4746532783c6181a992c3490cfa1f62991c40d0ced4c86409892111514c7e49488f2a63b1d7c35d87d8a6370b941a553198f9a05cc1a45317926624c298ac7fd12754c4e1d783e88ce3164c20b83cf08bd19be337807f0ce1) (ReplayFast.packedGroup 6 0x1984306456b918215aa4f2c337062124862a88532918300e401e87510e7e13e243bc90711c1204e2b084f6900f0104490881301751f1e370861e8e9f24544038060894b1294a2d80608ad715ac39f87471c0e513c3368699200e1c944f28877146a4eac32b863b0bfe1f1c3a9874f0d4a1c043d090171f2a037c46087b905b602042ae815b02c23ccc0188fc3201a0fbca3782d5059a07ec7d7935b03b551be3b286b50be60c440ee86050fb2407e46f891d12553f0e799803101be0f9401483ab1ffe0fd41668faf9eaa010c7f3814f04263f0c18c82212725230680b873f0e8e4eac7ca80df0f42407c1fd81510bba129445689151182152a2b5c45313ca513c43b9007146a1a643928e070fa61d1c39f82db28924d4c3df855d0ad63eba77dd46f1e223bfc29681951df551be0ce81971e6e14b47b953aba8d64eac3df4f3b9f1e3d64781852d03523ceaa34c8bd1053248441454598ad602029d5c16328d128d634c86570c7617cc3518049009e120c51a87b9275651bca2c54799252242c39d546fa02e403422b8f16a8b31d44025804f0e8e14e4546901f0a0e40329d5c04b1ea928d635180490d32013c241804b0fa61d1c39f87bf146a3d549d583191fcd4eae0268fc2946b14fc5248a2b146a288c37085a528b2155c51384d5079e4eaaa2cc577145d401ea278e0728b21d1c39f90070f7e1c749a9901f1fae1d443a386a50d32012c024804d009e3d5478b8fc3055e403429c82910a0e276240fc923103d516607780f328dd51462bd8dfea00f401c26284b70aa21f4c7d750078f721c743369006a897143422e8a8ca00f401c040816502c23e540c78f32a00f1a6402486a5009a0abc0258fe71fae3d5478b8fc306320a444e54fe181f604b27d7c5bd204a1f4c7d78fcf9f9e162c2c6858f1c553f3e7e78e430b3e398a7e7c5a10b4a387a7d7c7d31f5e3a047dece2d0b5639427d7c7d31a5e39642c98e389a5f16542cc8e1c90ef513c32b866d0c76279470386991f5e1c9469787470e7e1efc34c86a50f8e1f4ca2c945128fa51e43a886a30faa512c43b82af042a00a4010802529020f8c0bf85c3200e3d3e0ad813490ef0a243a3873f0f7e51f43e987010f4203a41538081027e15740b2815b0b82521c7f08fcf1e9e3e3c7de822b01ba0c6415e833110ee2182a25c7470e7e1efc34c86a50f8e1f4ca2c945128fa520ca2580e9010215740b29485290f521c2e78f94a90f1f4c7588e7f0b423982a42d48508e64092a42c0e90191520ea3e85f3199a32c465b8cc10b1e1b843c387e71272241c47585510ace329c040941d096e327aa25c7470e7e1efc34c86a50f8e1f4ca2c9451042e3f0c78b82911fad401e803853d28955206a3e84b7010215742e0947f87ca1222803c7d30ea21d1c2e183e31e223d3c7b9853d200e06a45da8bdd079e2e92a3ec56b28f7131404054518be601240268add164a2c3c15785610dc21e1c4f78a4115e2080c2c794510c4151e63a3873f0f7e3fd4a2cc36f28f651640408165074951661b780f3074934be34c8faf0e4a381ca3c947b06de1a9434c8d2f056203a49a94d2f8fa61f5469794591b8e0dfc644545986ea0dc46664d2f8fa61f5469794591b0151ee3e987d5164a298c1ba8a40a8f30e447fa487f925221fc1a24cd585c60b9466a5477923a21baa3ac76928e72474a38c90d0e75519e48a88c0a8a72484409544b8fa64ea474d8e4f0b3e39da9d4d3a92896395a9d4c5a10b5638da7d7d44f13ca381c3a3873f27521efc19f8faea69f1e1c3708539269e14daa28d3c90fcd4d3e2c483c90fce4f2430f4faf8cda195c3a3873f0f7e519c38e863b0be61f1c3a886a30d323ebc167945301024db41b782a300962c3c29c84830dc21e1ca28934f15813ebe32b87470e7e1efca3387d5072e51249ad8a63161e27bc52083791f5d51b6a158882a8cf1f4c592833f28914ea6a27871d0cae19b431d89e50be6381c3e986a30d3214fc9d48e9b164a3b2c2b08eb128ce16242a885671cee16f404084d501ce0b3c2418ccd07921b949d5c78d0a1e4eac30f54678fa63a6c3518699204a16342c58e4f1cee11fc242855d01ce4db29d4d44f0e3a195c336863b13ca17cc70386a30d324ea42b5855728a251b4a3887890f8e1a8c34c87d50092013c5318b0f28ce120c370934f8fce4d3c5515471a8d60204076946f9f2a064477b480f9246203aa36cac1289151462c494510b4216945608e290102039c24254518b122b7472b80810b56039c2428e36a753513c38e866d1c0e1a8c34c93a91cfe2b74a3685890b32165471b8e57090a15740738080a753513c32b8e0728a23a9ca38855d1cc216843c386e10faa36dc15b87c705aa0b346208cb704960de4a3793a8a8e32bc4a24546f8406359aa28d44f0cae1f542c786990d461f1c4f285f30c761c74a28946d9c0e40943e985c10aba5122a35c16528d303c4040546786ea0de41668c72a8c70dd4a2cc37918e551462c78049009e298c58784830dc21e1c5208aa306ea1f9c49c890711d650742a88ac0a89f1a64390873f0e8e513a7d7c2031f5d381e3a386990e7e19ac38f840f0f752a66079808093cb1d1c39f89e50f7e519c54c81651f292a66a33873f0e8e27943de866b0cda1efca288e071f2a518c35186990e4a405ca2c80f101024db4024900d0906)) (q (ReplayFast.packedGroup 6 0x1c400a8063007600dca4e821123920e24a44836f0f92188c4f18a05136625e457b824905c2080c99a86e90f1624b44958925120e2474499885910de24c414d94a10645188e01e860d00e20054031806f007600dca4e821123920e24a44878b002604d4008806d01860dbc3e486b50eca188c55a89c712b22824374820322063a24483892d0fb13a2612485f3006e00f442c88eb052e18841338601211d2ad63c5801100da018c061836f00760b840f191052206413c4f386e91d121e5c55a812921920e4c14891ca9d131d9435a85f30f921dbc8848933121224c439d87e709a616242d7859d156a3a24573504f85c21e2c1b78039006e00ec3708203220e1e5c4eb8129209e451c1ca818d236d441e3b286b50be61f243b7910912662424498873b0fce134c2c485af220d44262f988db10ca181417c863b064a1ef2883c59d13ae3a244ef5105807200dc01d895512fa080c8b6907f200f0e540c692448c471d9435a878b002201b403180c306de47243e4803b1332266c4a789b50dd2080c88187d905c217cc496892b120e2474475886f0c46188418f83c90c76180417b9006a1771d94799c6b512871f243ec41ff807600dca4e83892912004c0378063026a004403680c300e2005410887c9007200b400b803d00e628c44a189f5139226744ae8a330d6a1d94374824903c61e1c88181ff293e1bc451083e3016e441c864910921760e541c8814107da3ccc9c99104a94306dc3f3549f86de525c49989310fce16a45145489802601bc0318135002201b40618071002a084401d89f1142a2c14522899513862c440f18203220547262fc9488a20747248818395033a4912a4ec2d504aa0a1aa4dc79322ed5266094891d10de0c82a4bc5f311b6212c3028269292b18ec15b8720909f241c42754938ac213caa48c037007a12f422850e9830e3d5a4ffca0912b227dc009801100c6005c03985b70b7228040bf83e513fe27f40b980b7079e43a2a47c6f10966121aa45c58514594cae126932aa913195c3ca8a34a89f113c4e75427a73a07f415b8296a7fb41f40c39216a73f1624037806d00e201cc2db85b9159a2ac454b8173273d4e9e37884b30e494e7632b86ed0e414a8e3ec939d284d229648388a499ab16843ef487f8d6a17cc3b387c9006e00f4532887f13e209341718345082a21f449988db0c0610ac2278a8693cb4ff443e490b8f924f843ec487f94ca27c412682e3068a1b949d34869807a183458085f310fe18ec32b8b0d10d21d043ab86a10d2e23845088769289e52041669359137e2c8c35c81e30f0e1b8430288db126621f447294890c4207f415648e1807200ec4f2486990fe195c586863b007a1834580806f00da00e401d8cd512161bcca4089bf059a4d643928b23291e4a8c37087870f961ae42f987690c0a236c46f88e112662474483887d11ca213443494890c4207f4156824704b62984171948aa91f01bc03680390076078c951ca110ee20cdc188874d0f7e3e662f281cc9217335443f8657161a18ec01e860d160217cc01c8063002a00ec038856b13da084c37292a3147e1e3c1018f990c42239447389331252236c485948f0ee20cdc18882e7072a29841b8927ea91f195c5868a3f0f1e18ec01e860d160217cc01c80370026005401d8a110ed20b84302873b0d72134c4df82d5050e1dbc27b82550f5a5236178875aa9170d2c136818705f94a8e43f865725462c32940c7cf049a0dc41a24cd590fe195c586863b007a183458085f3289e1bcca4089bf0d720b349ac8b230f0e1b849408a110ed2078c30288db11c224cc483887d11ca21a431081fd29120e94156832504b60be466a8a60a9130e1c51f8a61290f092c9d25281a6b22c8c1ad8a61131e4a049a4548585f2520e470890710d1520601b803b058e0944143544fa89e01c4031887f0cae005410989ed161a00ec51f947184064a1aa37c26928b7237c48e884ca89f21fc32b8b0d13da4a8e372863b007a183458085f3007200eca278a110ee20cdc1888a3f06ca0d6c16f878f040626fc530862104921f3c1b892a2a89f21fc32b8b0d0dca18ec01e860d160217cc01b803b03c626fc16a8287048e095453087cf05c628fc3c7820306e24d2e31092a3a8da0d12940c5a915b549f634e8724a3234e6c441518f923a134ca3850f3a6961cea43fc87f00763e9c43f803d0c1a2c047fe8601204d40ce10e8fbe9e673ccc01b803b2066035c8794f33806e00ec79951778dde1fc2803c039007a45dc8c7861923213f0e499887d06893ebe01b803b0e421a741434f3381a2033c835487f8ede21fa22dc2490d72078c22d4e07807600f493e92a90c024a8a51ac6ed0c6921fe2b5887f16461e4c37787bd0e420e5c3f8487f90fe2a84378871f096612ac5418aef0aea2b6a43fc87f0b3216ac5778abf11d31e5c2ab87ba90ff21fc460c6f3059a1c8243fc6e713da230451f878b05aa21fa460c03d0c1a2c04031801500e226fc4608b0d0f2a1bb41088634918301c403180150c2e084c039801708a60f8c3c386b913da0924008806d018e1b9c3e5803b147e0dfc101845b0ff6078c9d28a1110ab0d6c530445b8f0e1b9c3e5837f0406440c940845b10a918362fb860c90ff00dc01d836514220a1c3e5824704aa29841bc87e705c621fc49a48a391d22474451460d8eda) (q (ReplayFast.packedGroup 6 0x3841f784a4a93f107422654978186024ca4ac0950d51524e95f87052571522e8a08197248552261018641257d51fe96992cf0f464b0aa38c3e50bf60ec43ad5465a09a45140c3919e89bf137c270802aa8b31a8434f809b278d513e013801f084d4c563708620914f4c54453446981d211a49cc53e18e821d243dd5399812a03129a5c049009a0aba956c7cd0f9e36c2951c6e90b6202dc9a8939905354a663b686610f75491635c81e304d1472e8e5859d0b1e2f0a8e5ce7f0b522f328dbc04f0a6945d637287870fcd451e2fe86a103ee0a1a883c76f28c9441689882912569423e3cb876f211b15443df4fc380461094a3f481389b213da3e2c76f10251f0e3e1873d0f89299e2b4945893cb1bc420e84849353063c0c890469263437481881872171243600c801b02ed23ae37884ab0e4921f63b785650f7521a637884b70e49018e42c80628c0f05c456f406380e601c4036806f00c6230432b88eb26b221a401e860d121a1af43038a55140a28c457b8b0504961d9c1ba89e48c0f01b4038806f1182195c039935d059a1bcc39288eb0c764d6453382ad048e24c47e1887d13ea0dd4303487d8eca17cc35e87c903c60b8c4d4949706ea24cc519887d12121e1c1a5873b0ae228a27e1c7650be61af43e48a45142a2c44170878f03c6525c499887d12124c6c39d857115bd299e3b286bd1182195c31d82cd0de61c949ac87c906de299c498c7650be61af44fb8a5914ca25847e18a1903c61b842598605149a236c2d8893312624d427e1c7650be61af44fb8a5914ca258452981e30b3a1814a118f33a62e236a303c6bd0f921d943038a67849626a450a8a0913cb1b8482749a98496078c1718fc3292d181e01d860713ed2436039807100da01bc03188c10cae23ac9ac948110d2266c4da89a113861d9c4ce837527c200f43068f33136523ae16686f304b60e1c9ae82ac80c7018c42cc77111c21d6442c487f86f20dc4522486f933a26641b889a088b717d422d4859807200f427c445b8dca1e3c4d441ff936a26744cc89a10bea1b943c78203049a4d2a031c56b10d207fc01e860d08b6526c03189c7140a27dc50a86b50c471d9412687d880c715ac22d949b10d207fc01e860d0ece018c35e862313c6295458282490fb30de4846462390d215ac0ff845b00c6526c0f187d910b227344f883750c45216643788588fb315ac43481ff08b6018c4e4856b29361f6442cc03b0c0f078c9464063a93607fc3e4803d0c1a018c4f18a5513662c1416a8faf06f21ba49ce863b26562bdc44185f50f0e241c4758621040628c2031c767293607fc01b8063002a00ec03886b50c0e08448e48859133227344f889e705aa0a1c1ba86e1048e413a42cc1ff10b221be1b8837f14c921660ff803700764412303c9c9293607fc30387d994320de452246078d6a1d9ca4d81ff006e00ec43f89e50dd20b541438247209e07fc50c445b90d215ac0ff87c9007a1834031801500e20dbc3ec82112392116c4e38a0513ee28242f986b5049a0b941a282030f1e1b9444187fb120e181c4fe445b80c601c400a856b10d207fc3ec821123920dbc3e4803d0c1a21bc35e845b13c6295457b8249265617d4101878f0dca220c3fd8907152e181e42c88eb0de20a5ca4a862088b721a42b581ff0fb221bc170876700c601c400a821123920dbc3e48039007a17cc22d89cd13ce092c1a2878f11022474486908e88b715ac43481ff0fb221bc0f185f3002a004435e876700c601c410891c906de1f240368037002e00ec01e80730492441c995887d1266236c42594970c0e09b434d86ef0de210dc06383e3089e29e4533845b150d441e0f191c9007651c452c486f80c601c400a821123920dbc0ff87c9007a183443789e314aa26cc57b932b05aa17d4101878f0dca220c7d789070c7623ac310486f806e00ec01e886f13320b5414386a70b0e513a437c36f03fe00dc01d886f220b21fc4f282d5050e091c55a86e90d6a1d9c82791029353080c310486f80c601c400a8211239207fc3c99401156a1ad4170836f0f92440c126932b110224744379105136a253c101878f0dca1feca0f89a90b7626aa882c037007600f416a82870d4e113c2c2858714e1440e2c28a52a11b1ba4827c7c925453a260a59392956b00e401e94929003200443e49e58ece1f2401e860d133226844d9932b0d6a279228bc7430a2e1efa3ecc5870fb2522a43fc03d0c1a2c144e182d51f5e4e7431d887f162107fe0ff877105ce23820ffc06300e2005410891c9007600dca4e803d0c1a07fca4d8ab500c601c400a8211006e00ec01e8e89209e1e2c88189c7140a2824374824906fe17cc10192ad24fe423430082670c42215e42b8296a207018c0388015042200e401b803b2206278c57b837f040649fc846917504ce0bdc94c839d2541440e0f182e10ece1e2c0318071002a084401d862322060be418a9286a20717cc3e48039007a21ac4468913211f1cec269876f09f1413e01d89f1142a2c1458881e3040649fc1be89949d1300e401b8999138626d41bf8203211a064c8ba4ab5807600dca4e8a3113ea27244ce86b503c6092455a82691392018c0388015042200ec311828f250d2ad63e48851111a24bc99a47d9a9222872311c03b251907fe0318071002a08448e4803d0c1a1e840ff803d0c1a) (ReplayFast.packedGroup 6 0xd4c0bc554985061aa2aa3c157026955161c587f683e307c4aa1c6cd0c29550637f86a8aa7f0b9c3ad553d86aa05e2a9dc093019554e612f826110b954de0469362aa6b058c040553387be11faa5fc651297d54c63cc86f50fdd54be99987e2a7cb4f9428852dda5ba141c8f2552d8a7e1e92a95c8f3128554a60ea81f2aa4f1b54354552587560f82a8ec943284a0d1aa8dcd5b2a365472a91c0b7224d242645d8908aa431bd43cc8405082618caa8fc6f50f3218e431982370cf154766ad857f1af252e42be8d3caa371dd42bf8d78aa3313642785517832a47baa8ac3c709e1544e1c5943caa2308dc108550f82120c0c092550d876e222c030550ba28e120aa84c9230f4a541e46c8916aa0b235c31d87a4aa0749dc9368507238d53ee3cb855b00fe01f403c876f09b221f49b6840d29f50f0e36583c326855406a3c8934a9ff024406154fd8ed652a420987bea9f713dc29c8103026953e63fc8918a9ef042ca7ac159026953ce0e59352a9e3090c33954ef8ec218fc3d354ed848619da476c41b09aa239c47693d3287222ec2b984650352144aa75c2b10566096410a486390c6202aa74c15f0249221e1bd88872949539e0f19108a9cb024406554bf8d9652faa71c5f7078a13dca70c1090249537e40588630579537625485eca67b4cf498854db878a13c2401c829100553663cb807b0aba1f0ca2f87bea9af0f1426c854d0eee13c2a6ac4a929a710749fcc6cb27f1534604880c4a99f12a420e847ea99b1e4c3f754cb8ac21f0aa64c2cb05920202a63c6fd124d53161c594c38dfa1fd2a60c6cb0eee52fe1e293428ce31e6c9aa448d891a19c2a5ec0e9019152ee37d8926a9731b3c3ed54b781e60732a5ac5190ad952ce37d85b90fdd52c6367844ca95f1dcc36487daa95b44040cf90daa95708ac9c954a98ed61ef2169c2410ce50b4616982d10101529e0868134a93b042c09a42bf9016218c15f54978ed61f6aa3ec24128bf1db433954458a821e92a0ec24d06994fb628391fea747090433b539f833a49e29cac79326cb1bec3f7534f81ce0322240c69b09014cf697187a326194cae1d583e4a6374c7c47351098ed244220ffc86f03fd4c563e5934e8ff71bac3fd44a5808e1292989c7cf273d4a8e3e79444837f1f3c0df51478092525a7e1c5f7228d3cee00c8fc29df73bec79d5175898651f2429c2b910a53f860ae939492670df4951492981be517a491c78d28392476027931292371f3c99e46718dc619c248ac5f52629244e3e591748a2f1d2c28b49118f9e4caa487c0431fc11f1e2fa87c6920f1b1ca4e44fb806613ea09bc04b026d24161b893a291fb1f2c9f648f981164d921a4c7cf0691180e2f986028c3f17d430f41e78066079a0f2c03303c90ede01a83b6814b00bc052412f808604ba096c043025904c602181308257010c095411b8062046a05cc041017102f602080bc8177010405d4207808a081a104c045041108160228204877300d41dc420b808a082a477c7cf26350f4e02383d287ab011c1ea43d1808e0f423f1c7cb0fc518862fa862091bb24a446e48e5926623e246cc93311c922ce49988b2912723f4449484791fa211a420c8fd108122be47e88ee903323f440c489d91fa22ba448c8fd1139223648a8890908b2454422482d922a20b2410c915104121ce446887290d722344354851911a214241cc88d107122ee46c88ba906f236441b48f7920e23da46fc9071209235e48e891a90cf24744334897923a237a445c88b112d231e44588c69163222c45848a191162282444c8d71111218e46b88629093235c424484391ae210a447c923111d1cee489873a9213244439d48fb921e1cea47cc9090e751a2e47d868a91eb23e4345480d91ea1a2a030c80d00c1202e4058060900b2014030480390060182443c887111a24f43f353cb8db217d49e554a58b520dec0b983470e721f2c1a486890e6a1a0c3f388c9926a24a44648572868b1f3c1a2434d8f9e0d321a3c7cf068d0d2e3e7834aa63b1f2498e47e78f961f9a2b9c7cd0ae518162f98604a73301249cc4f4f80963d3aa4dc7d3293545de3e9917691c31dc447054218092508251ac5f91469279625589e491d71b1447554918d8a52422b5c7d10ad54fbe3e993eea8031f4ca0054098dfa5022493c7d3124d4e5e0269396815b03b405653d58bee4f529c6c04f27194fa602593e8a78b1b9c9e24477809e11da9b9c03926e54e1611b9384a6ef00e49bb54a381164d9a9aac7d326a908460268210842701341094215809a085210cc04d04310f9602783e487d3013c1f443e3809e0f8a1f0c04f07c10f9e02783e68fe71f4c3f947f18fa61fc23fac7d30fe91fbe3e987ee8fef1f4c3fb4217809a085a0fac03b03e90d663ea8358816300dc05840af806e02ba0edc5fd03b50ece2fd83b2824b00e409240c78092031a065c049019518e62fc86388273012c09c413d809604f209dc04b0275032602480c88187012406140c580920312059c037016504d602581348c1f17dc30746138bee184a31bc5f90c6d18d62fc86348c6717e431941f3807607ca0fdc03b03f507de01d81f683f300ec0fc43c7807a0f1a99ac7c9266918462fb86108c2b17dc30a47db8fa21f6a234c04908d14ab63e492ac8c1b1b0430654818d8e5202478c04d11e152861c48178894b)))) (q (q (ReplayFast.packedGroup 6 0x25341ec80808a5314a4298875a80a3011c89b852d227e3c5478b85312c6213f489e829d008a445c1ef862d0c5e54c48a080510f4653d4893405180a2014c02b8b210a922a7ca3385b1107a071ab66d63102794dc603e807b26e15b2e11a8214abbf040c0aa81388c5f18b431887ba853b011488b8047226e3c5c78a85c90bba174c89d913f080611acaef852d08ee0f9c01380290c5a18bc09c807b00ea08449b784c90d8a1c8414e96b4ad9305540ac90c305ee449ab63c1d103e55b163ba94b8ad8703b49b156c182ba0492a88c6392a2218cab5fc615047a4d0ab5ec16126ed591e3b09646ad771e4cb3f56b981d61132b5bc0e529fd5ad638d87150d515aceb5985b10b322d1ab59cb410b3a3272b58c4d50ae55abe1c493eead5b1c9c1d187c2ad574d4c040866d0f855aa609a8534ad4f1e2c9de563fac7e245ab52c6ed0cae1c7ab51c5f90f3a5672b50c6ef2cfd567626c959cad3f54ac3ef4729a8921c9e394868d0e4d5a7636284bd0e3d248e2fa8922ad37055c09c56998b721fd2b4bc79b0fe55a561ef959b2d0a14f431c8f4f046e5a4e0128210ad230e24a1e55098dba17d43209508ad1f056409d568d91b22492b45c92d11be1c1ab44c07502695a1e1c4957ead0b0f7c3ce853299ab1e2466a56838ff2250ab40c6470f494dee2fc937aacff0e243f8567d876a180ab3dc76f297159e6a19893d27794cde3bb9336acef59143d25675a77a1a0c1a256738f4e235c48156718d861f6ab37c6ef124d59b60f188fb10ee1812b35c8cf109559a62db9530accf23dc47d56658b7254c2b31c5b92729598611e81faacbf13c4279874b09ba53a43df565d8e96136c3dd965b881a0f1a396c173025246d2288c72f0e561cb43ae9477116e0c8428883250a7e1efab2cc6db0d621264383565784960d12b1cc6db0efe191cb1c93bcacab12a4a0a53398da64ce262cd0bb18b14cee1c0933aaca7161c63b4c598b0a1abc4a1857f0b0e1d743af876718b232a46478caf19560f142b084f10e961dc2b20d641127159461e286cb0c2a0c3c27c564f91ba2402b26d5d1126d592e32386052c8a1e9ab24c4d90ad9591e323860298bb1d7c3b38c5cac8b237448c56438c7a180ab20c8df0e1158fe98b87deac7b1d9c4a153ada75a1f7ab1dc3c509f158e69d68706ac6f4ca4752410f821e3d3ab1ac66d00c60202087c10d021e58ce3d987ad0eb556e6012801f0266571a3dbc3e507c24e0cadc47b182b21edc3d881392c63043c086875aac5f02240719363015e1f840619591883a1bfcac8425984b2083c37c82acaaf703ec08d44518ce655ec33c444988a21a4c224562d8c32081ab15c6cd0c1d58a60ac82350681589e304843f078d589634a86a70899588e012802102f9588620884d10e231c5c38886a8ac3f203c44780a5077209942ff81faabd7103436295eaac3b1b0433a48a18ef21852419c8a11065121e1d483b689031204243561b8dea1fdab0cc5dd2619585e33b961580f615b2b09c0f509a1584603a856cac1f03bc267560dabee1342b05c12b001a0812b04c40707cd581e39e96058e9613d2b01c68d0d361132ac8c6d32b2158060b2856c9cd718f473555ff8e0a4c42afec07f00ee133aafdc7b90ced201e0438806abf3042c7a74815810a205405d55f78876110c35455f5844e00cc0218145282157ce12184130f7219e2274c4e309d21d6aaf8c56f035a2db2af7c11101160d540be55eda85623eaaf5c609078d57a6088875aabcf0c2409255e584620842af1c521027157863dc8340902b205405255df88d614b41f055dd811602ba40ac80f1029576e3cd87f08fc3022407180c48e6f4c5c26687e08e631cc439b95d9a77a575e9998344abab4f8cadc5413807a504aae9d41100c220bc450812f001e0f42ae8c8d70f4d573e4728916a03f407c301525581a6034492a55cd810e02eaae5c0df01aa43d28b7c031006a00cc8b755c987f6404aae3c4df0a6d57163a687590a6d4cae200932aab87235c49b41e5839e079213cc27903e924ce1018932ab8303ac05955bf82ae04eaadec0e5019156ee40f882aab731bdc35455b7811605daadac0e3016556ce37487e6ab6306a487c55af85c255aaad6c35905de04f2ad5c229282156a61c6825b27ae1d341ac55a784b60d62ad2c77f0fc5568e0858138ab430b84190559f84920a62acec77b0eb5566e37b879d07be18caaccc4130cf1565e0f187690c0923f61c088fcab2b1a241a6559386ee093448d559184a21aa2ac7c7932b1b15843dd558b86aa1d6aac4c203283d561e9f186a890e721cc39d47ff816e105c14d87ff0d15529e2a8876f09b21e5c84785370eb60cfca5355858aae55daac1c4a9083a54ce37b9532ab031de49a1557f8f261fca680c37d1a0155f6044802aaa8b1bf4aa2557b8f2a18e2abcc7950ee155de3cb8770aaeb1b9c9a855738f261dc63b883370f7d55c60aa8134aadf4f2422d556d8f1e080c22d942da85a0c7aab5c5f50f1e51caab4c3731b8553ee03994faa6731ddc99c4299816e1bac14c5567832a06648f4556585ca507aab1c3ab09ed55864848510aabf04a43c8940a88c7106c05b86eb08c555761728346aab7056c09d555986fa0dcc6425557883a16faaaac07700f60732aa9c4f509e61ddc1e3555189b213d2aa7c07509a155360b68346aa97) (q (ReplayFast.packedGroup 6 0x17342b785b2af07073c1025781abee02babbfc03507ea5042bbec01b002605842078080aef710140405779810e5c8abbbc0e52e715dd60d79722aee7100c23783e0aee311ec3f0576f88521282bb6c441015d5dae23980e901892096412887b06655da6097976790660f52bb2d34102555d8e0b297188c4f189c10986f30ced224e4498544abc3059caf057618c5a0852bafc40308d60f82baec40707c95d6e07580aeaeb303ac9b157578dfa50f4b6582acaeab1e6c2dd9714aea7090c0405751828a08bc095974f86625d3643d8830ae971a4c2445749880a0f82ba3c431076d5d1604480e3015d5d0e1d4850d07a15d0611e936cae7f128445688a9111a514c1db800b0175265e0818138932b265c4ca8080ae7b1bec3fa573b881e17942b657398026006c040573783aa0bc2b9ac01100320202b99c3ef08aa12821d6c3ad078d5cc6207846b0a320f82b97c1250ede0422b96c7970f2a0f92b95c04707525432b94c30b29d15c9e1859372ae4b023404786a8ae3f1474b8f540d8a96503419956c7852a02e2118c2312d8d5c8e22b80baae4306a4ae643d3875218641e9571f82b6568ab8ec0e326c55c6e26c853cae3300dc0758080ae2f0fb41d483d111370edc447889aae2b1bec3fb54bb8ebe250a152c5bb29750a7e14f82a50d515c4e283812cae23099c052570f80f601f43168676808b0114b86c80b2e1721ec196420990920822ad5c033028e010c1ff95aaae1311e49cc423b848608ec307570788f65342b82c4d90aa21dbc27b40039122504400183d0ae07133c26486c5089d4d3607a934cae03141c7a845d3a036174c810503381224f1a3d8cfbf0f613c360688f0c9ff71c147c44ff9828203ec0954e0d8c7a38327e8cfd11ff60fd48094fa59ff240cc7d256ff81c602240614e6fa8221e8c43c83329cd703840698f0c9ccf17dc2fc8e6f1cd6399a7fcc22904463e5a7e8c3fd07f23fe2775c0d701be3baa7dfc01900ca02ba54fc30d153d3ea67d48fd1043e3efa7d4c22d04463ea2b6ac4052da95bf6417812cadf71c74a7856f991ee220c1a556f7830a3dc2b1cc6ad2c713cae0a181491e9601447954f4d8d2e1a7c245847f1e9a3d1c22a85031c3a15bc79a5469825a51a42a256f59a2618fc68b56f3819e5042b78c8c30a955bbe9bb8067115d01460aa8050addb514c05c4a9f8bee17f454f4e9f9d3e3a743238ea49d3f18fc3208e9e90cb133443256eb803e02bab74cf611eb60bdc78d4f858c023e12b73c14302595b9602380431e8d5b8e00f8124adc31d243aa85f90bf614e429b846b07c55b7e81396dda03a1e8c7f256db8bb6176480756d98bee17f411e81f6adaf01b403b80ef01ea3f0ab6ac5f90bf614641f256d3a03a40542ee8f92ada310241e356cf86323ce2457c039115d5b26030888b077158a620480ef08821342af1c93526620d1aa33c5f70bf201ac0348672a6e33e440c2818f117e3dd4797806726ed3ef67de8edd030a063c76c96bd1da53ef60c8818b03263d5cb5e8f1c917f061445f4b21842a0ab2431c86305752bfe07784c8953f08ec0fb4a0f8fba3f3c7de4a07a00a40642838f4c894b115c25248bf9eea063c0c88f2f1de622be08287b181164f1a326c5f70bf218c603e807b0ce518be208871d0a6303d4267429d8db61dfc9de40058086001486d40579012151202ac80b10f64dd2029c68d0d2a0ac2002cf171e2a011c0229137222e014c31686310a6200143dd87bd0a421ec2002cf151e2e011488b8047226e014c31885312c6200141ec913c800b22fc2ff8005008a445cb1491271e2a3c5c023913700a618c429896310c5a450430b805700aa1e8c32688af118618bc14e8138917f001402291172c52449c78a8f17008e44dc02986310a6258c431691412716443c45f913d0f46283cb64894d85ee049486148bf808a445c78a8f17008e44dc02986310a6258c41ec4531808e44dc022911700a618b48a08631000a3c5c78a87450ede1ddcb14938b224e443c298913d09d213b48998a07218514a6366934280a7011488b8047226e3c5c78a8053042a00940ec88bf0a524dc409c48bf808e44dc022911700a6085401283d9227a4d8488780050ede1ddcb1491270a62450420386748a631ddc3b78a9f0f4644cc50784ef05ee430a1ecc15b2bc5014e022911726c2443c023913700fe01ec029913d0a420f94013813880a7011488b8235224e08dc8a0807b000a14fc3d187c3141e0bdc861805182060492002c047226e3c5478b80050ef614c4b188135008a445c78a8f17008e44dc3bd80050a520764290807b02ae08540289100800b011488b8047226e00141ec815902b64dc4893913d0c5a1e8c8a0400585e6001402983d902460a7486188bf103e046a1ecc3d90ef6011488b8047226e3c5c78a894c853b014c02b815702b6440489e829d0a9518be023913700a6015c27e85210a8e44f21ecc3d9008e44dc202840100fa1dec27b84d909ba04e21ecc07d0ef6011c89b8f171e2a040c1ec9127060618ba1ecc047226e101403f807d00f21dec1ec4a9f8f46180457f48939126230a503c2f70c02281a4a6c139004e58c431883e4907b58c409a43d9808a445c02391371e2e3c541ec8215004a0764317c52902710f6689e8045222e011c89b804b1e2e3c5431686310c5e4504b1887a30272) (ReplayFast.packedGroup 6 0x1222c3cc6f50c6561de01e803b0c2961d63cd8532b0e717d4371841b11ed21ae435892eb0e35c74241586f8d96112ac36c76d302d61ae3ca8632b0d31bac47b5867809a013c31c58618d4e0a1a423d86113c508161028847105d619636c86410f021882c31d4d1056161863668610b0bf19043c087a6b0bb1b2c3084c8398f231ecacd8c8291eb0dbcb0d48bb8f1a17d420d859f079e22ec47a56eb80ea5baaa46c02700525232c2dc029077a605ac2bc6dd30ad6166045817cb0af123c383564fac9e1c1ac2ac2350555614e3429472b0a305c45e2584f8dea1e6431a584d8df66102468c7cf11962344a3994330d0e0d32476c3cf11da248ab8ac5b92e29610620e9840b093008cc2445e9881617a2c25c4a9293d6126013817e946b1e7451a426b81461afc13558478d7e23dac22c41b0ae5610e1019506b08312a42424eb99d9a3ae431f8ec29d8f191c763583f97ba2ddc1018b4eb07b10f422286a8b0770e34ad3564b8d5a592ac1cd725015d60de07680b2b05f1a3434d8446a2a7454c0c7982eb06b1b7c38458338f2a18d29e7c023279d60c603088b1094160be8a981892409454e8a9818522bd0f7602783dd005560b60779792a5ff0f3c97f582b91b223fac14c2ad05561bfca68550b8d3a1a84353950ab04f190475a40998132022c2265825abd205dac11ce4b1d2a167c7395821814659aac0fc2ad28420ad2c0ec2ed2fde0d62c0dd6bf0cee4d0aa83c7810db2190431095070f4d606637183cf11da4f72307c6cd04ee183c30a840d274522ee45d8512b02f1854b5f81f2b02b50ac9ee5813811602c2c08c2d5301f1b1c392580d849a0b94c05c203063e0a5cc04d39b10e1601e31d8708b00b449cb4790daa1e70b940b984d521e65572a63c5b7298d600e35a87650c096006015804f2f754d5e25f9356afff1ab4323887711be572c2188706affb250ca12942890af080c42b97dcadf31f3cb7c56418db61ab414e86472c815fee3c987f0a85b080ca1697f98c7e116aa13d42723915fde12886c70d514a8e2d481730fca1f8c34186810e664a8abfac40707c15fce4a188f311f95fc63b486472fb15fbe010802502ed5fb6346873d0fe159ae15c82492cd609aab39d6730e115fae35c87690c8e5f64b229596afd30dfcbec97e7ab860a72bf2c24905724cd49228851125d5f8ea9593bca8f7130ca3d57e18f1e080ca1697dcafbf58f4a128910afbb18f422d57db85c65532b2bc2e32cad5f6619487850f4d1ffe37587fea81b054ca06560d81de5832b1ac66b2c6957562fc95d4aba7010cae954e38eee538a98ac5f526295f3635797d8af930fc4be457b384825eca449c3f711255cae1f6972a8007011c001565d89c65972a84c78d2a1123b62d388eca8e3013ca3856798f1659e2be5c1532f9517461fd85d0af7b0ffcbde561183525842bbac0d52ee95f163bf978ca67716bc99d55b980de56e2b28c1032ae11de63bc9650ac2f104cb0b47318cfe1cc2443c5a9110d536603e94d89f871a3c7e148538dbe214abddc6f52fb55a9e36d96a6aef30ffcbdd4a578096295abb0c0d52ef15c4606c9710ae470354b9143d387f20f4a313c2370c4d5c4e0a397129e57054479547b1806e1ec2b16c2232c5957ee12195faae77167447e54ef8f0253bab76c4072f89182e11e860aac4f1044b13446d880e11b2b6bc1652e75095e2108256abc3090caf0421d846e5d820f2c21d03c9591e34796d6ab971ab4b2349238dc6248a13cc23904f1495606a9254aaeb0384ae554bf8eda52fa48ac5b12ae9243e3c38914920b050448747c78f0e1f1a42fc7cf12090af606982bd2dda217a071c0e32f995c76044971c800b0104002561b8f32586a0f8c77903e1549620095248ad71a442b5538d88024e32b3cc3752cf24e92bedc7992a215eae17597aaafb354acb5344638b4e118abebc793280119f633d867d2bb13a8611f8ea0afab090433c57d381de02cabe8c7770c255f3e201846b07cd5f3604487e10dfe030abe5c7a306615f2602385072ba7574c0018001105e04babe3c043028e1d3aac0c1f32b0207d2154c25d05525252be2c62d07c55f0e074847329a15f063498484af7f1bfc241460b8c1607da2e8c5d108b21282bdec22f02a61d3abddc1530f46152abdcc0ed2f255ede07394feaf6b4c8425057b38e3a584c99b8678af630bdc67d551faa3e19ba9a6c24126995ebe04c80970d515eb607984d088db189423683e2aedb03bcbb657ab85d200aaaf2c1d12bc95ea6378841d15331b143544a5782ae2a62191c2e50646295c1a2489391260edabd3c79b22ed54fe3ea953eaf4b0ba417593e2af470a7c0739146af431d0c3a587be8a2f14d43cb85170a655e7e2fd85f90eaa1d24299979d88060f8a715ce2b176e2e9c2cf8bc49c575e7471585a71cb15e762d685a31c715e6e27984f10ef64ddabb2c6c327415846b9080ff2ec90ace03c961085570acc34e82aaa6774cec41c893d26a15e6632b87c2af175e2c223493b8b5e24eab21c6ad2c855e5e07294d0927723f499d88371275511e1669446af2b03acbc9c08b26c55e4636282410e3a504c223578f8d5e58f2bc6c75f2d3d095e054825701355e2e369936308915e263a587430f751526a0888c30a91209617b8825023557a608995e8af0f1e8c2a357858cde4cde36593368b67))) (q (ReplayFast.packedGroup 6 0x56e603395b8908716d442153a58f124e92c3fc6c530fd565e35c9596abf7104cafd558f8ede563a022c033008964c603b8678a90b1ae4acb81e3290964be3628720b25b1ae431f95972c8a53ba75dc63f1d7564ae6538cc1079e327a4d4c9a922ce064c83c5929a50251b4c5e58cd85ca633494059278d1a249a5a8c37316a161e63cc9878b24b23ac2df5923897a1c92c90c6c50e3e5e44392591b8c76646ac8fc12923dd64760eb8218b2371bbcb4e4d138c8218fc689591986e22d2a364c6c930ed645e3278610b22b0dccbec591390024cb2aa6c2e506e65532c88c6d90e0d643e1b88c5ea5030b9494055cf8be6573c99f566f8b6e59bac86c24d068963fe3ce98feb2170eac1e35595a6624f4caca45298eee14a2c84c6f10905641636d8706b2031b9cc2358fb8af23a4ab3ec579196158e631d967caa5b1ddca6083c50c7654b427855878de2561a14ec29d126e235cb1c85d7267d51a60a39468b1f3125c22f47318ef613c427a83c10e61636627a84f90abe0f1aacad5950ae5622634d844eafb31d84172832903c6595cc6c8880ad031d8cbec55e382da2efaaaec34302f154ceae5933f076a14fc278533f8ec25a02951c4930932373261dc40b09f1231620484f08e63048c0404687876a13e21a3c12309e90bee2a685b50bcd079e1a395e30d0e0dd446281e71876163caae943a83cf0dd41728785068e1cc446b947710ce54bc19487632fb20bec17c8321063e1ea4111854103ce20c448297db0b3a64020f3c1cf03cd340e9c68538918b0d1caf185c90d0e521ca19893d239650ea1a3c687118a578c1a38d0d0fba0d946209487286624f4c44943a99e7529499992a2984f16bc72b4347abc623143438cf318760d1c0b98b3506ca2d821a3c687118a578c6138cf318760b941ba8347286624f4a1d93df267d30ee6818365187533ce61395e30d0e0dd412594872cf250cc370893d287633cc99fc589254616845ee8843176933cea439433127a50ec2c4824b2cf21b8413295e30f0a0b94a978687196263ec7478bc3059a12cc99f93a71cae1a4ca994c278f0a578c462868719e60dd461386e7277a557649a93312aba63e4c824cf386ea578c343824b290e59e4a1986e7127a38dc9518ba4984f33cc1b28c268d0350cc49e88850ffa13542d087e70d0215cac7cc36531f163be25e98eeb20f14dc3ce938cb20b05c46815903a71a13daaf1c7850ebe19f2462c76311894fce3208922908713642a6968483cf2124421820729de079a343c36906ce1a1c3b195e28d0f0d9c1b4837505ca1e1439888d710ce1a1c26987752bc60ca49f982faabc70b941ba96c52eca640c5fe8bff02e2578c14e5903849659e436d8ceb0afa33fa9f9c7a9022e4fca462c78506ea0b94343873111ae51dc433952f06525f6417d82f90f520c8418f822301f605041ff8501039e151446288bd109220a4103812d0dc262b2c80d433127a50eac7fc3df0a79501e3789406b1fb1b0c46058fb98763a4cc79c24b31e563e61ba955d290e05c461d58f78dce16943f358e182e205b459753a58dce16ac3f3467d85ca0dd433e8943274a6382c7ac251055d63ce36d9678b1e301dc03a8340b1df1b14c5858ed897a1c9a31bc6ed0c6d63aea15845ab1d312f42f658e7859a0e3a430c6db0dce2e8a15dc8610575560e2da9582877b137c9e883bd0055567e15c959eb1cb1e7429b58e38c821f1aad0c3292b41638633e97e2a74b249434184cd2749214e320820310a5637e0b6951cb1bb05c45dc55238652548ac6dc6c70e41629e37698a6af9b1b6cbe658d990ce0be2c6bc68d31ad50be37e942eb1af580c2278409099d1ffe1be85f50ffd635603a82dcb1a7058c0e658d1807a00dc22758a9b1520a72c67c24b2cf16336101888128ee0c7ac65d1770e7a59c2c64c8eb0af62e42a03c4ab280d6056c0a88b8b18f217ca36845ab18b2304c61c2ab046e53aa499c2491265629e36098a6b183104426447ff84061ffab3bc6472cee572ac23c417308d62fe11b8216b17b080cc3258bb8c82187ac5cc77f280962de2fc866f204d62d635682b92b2e62cea2d9244aeb7022cbad548383c6565ca4182fc90cb0b8c12581e30696219417e58b1859a500aaecc6e1269154be1bc86e9049a576299fc37b267e16bca9758afaf5e05d2c56c16d06f6578c9de42f58c0a0bd43d358ab8d4e0ac2b36c77f0f9617cc323966cb0a70d2cac9c4cd11b523460b987cf2b26234444098530ae562a649a93312cad629e3278720b14b1bac20b88ceb0d3106cc3458a38fe21fcc37d85be87bb0b3415543bd87ba0ef41d958a18c7e565a3ecc24b0d7a1f62c4fc5a117553a763238e9c80ab08ac02a589d86ee5f7ac4dc0e5018962660519098b12f1e6c3ad589584965ff2c49c3050eb562461ef879d0dee5442929d25323b2067488c588f8dd25f8ac46c5af1ca14f7610193dc8d0f1f2c34358718dd24ef2b3ac4ab30e2620239dc6db0d5e5f8a398c8810e611a1e343873b28e650cc398c9372ce91a1e3438730b113472c7584e43b112390c2d885a91c59390e74085a71c85622e36d97c4b1132f3c5dc85a517414fee37993fa814b021406780a4afef1bccbfb5887880e14d2c42c7d30dfa4feac41d277227a06748fd58818d8a12aca4f587f895661f620e844a9007200c096587b8126) (q (ReplayFast.packedGroup 6 0x4e1c3e24ea38d2e17e42fe8243042a1a8462fc39105592fd61c8869717ea1a842fc85fd048608541ce82ac988717dc2fc84112df52fd6d1187b90bf217f412182150bee0e4419b833f2db2310c62f841129e23a8c5fa8f971fe52fd62fb8cbf13e22fd47d34f978bee17e420894f10e3a3aa61478fd49d4717e42fe8243042a3f02621c5f70bf23aa47518cb91ad2343c1018fad1f2e0dc40f18db906ba310a62fda230f720e7cb694bf598be27cc0f196ab2c8e2fd2d11c5f90bee19bc12199e7342968860bc96e8b43f21441365a1dab2e564cb2b5a1bae6a4d8ad0cc413189d43a68749a17831a060c78d4c4f848266ba623c5f70bf2313c62359f58bee17f4cfa5a158d2e1a3c1ce8724a8ab1a5c3479454b42717dc2fc8243081a19d2a28d4511d616846a4089c2b41f3b747bf82671ef553e6a7c87a6b41b08dc1095a0b9eb63d7c1338ed8a1d343a478e5a0980f201dccd74f9d9f8a3e741338ee4b40f089c1158f9a913322641e84f259f3e3f6417b8f24b40b1a5c3478720b4071d243a087beb40311041e342d78bee17f401d823905ae07d27d8cf970c023ec2627cc4f0c7e312a7c2cf851ef567fe3c68620a8a367fc2bb9450b3ff3a042c08df288a3104c22859fd8afe2f12723c6d90dba391a481c903112e1d543a0876532a7654c30159fb8bee17e4420c07900ee19ca0f2c32f10820792cccc5f90bf6666275fc5f91d7d609e27584469d7f3afc323863d1d913afe2fb85f9304e3afacfcc7051fa967de2fb85fd04ee67d611c81f49177135445d4ffb9f223fec7bf59f38eaa1d04cf8c40b09e967be31f98b6b3db1efc20982d2a067042c81959eb882619cacf4c40f099d62d612498b4b3cf1044cd753cd89b24f32690cd211a2a18fc68c59e58b6e1fcacf1d9df33c3485c0c5907cb3bf06140c89068b3bb46348bf82932185676eced916b03224122cedc18f33b55136207944caba3574449559db832641f2948d2cd2522099c85557c18d1a5f02925c039006e00ec8b99089031a492a983c5db0bb24c1acecc5510f75675e24688a312456756335866d01015d2e346974ab3a712a424059d1a276673e22e92fcb39b4c249818457227d672e033806b2fae15b43cd84d9337d505e378804f00921074a0b59c9a15648f40c39196b2971b9cca559c78dea1e64c3359c5871616e4a6159c38cae61aaba0c03b2e816706ce085950b4239eace0ce5f0b1e394acdfc04b009e14f254eca9d153600aaa2fd45f0f8566e62548448b36f0b0c14358d18da65952c04c29f228d5dee281850723f94cb605780b30d8e5c928c8c04f2ef53b36353869531a13ade1c192f29d23507cc04829a837f0b940df4e11883a12a42414dbf8dca464268dc6e9209d1a063c48680989b346c62699b706d23b3268dce91337236fc68d857f1d99346e70883671a353846b628e1104963a440b882e30696220c427932d295e078c75b59b986be66e2cdec37b02da4c92ab2c3732ac966ee0cb912c8d0756fc1d2434d8b4213543409595069a24d434187e6b3733b34cdbc57f1d21611626a9844b36b100c1f2417b871605ea73ec7890b5e1f9a6fdcdfb1cf966ce0948322b3631e1c3f358958d7a6252757c78f319937ee757857d1bf53abe2bf96c51d5d0d261268348b35f17e42fb8674abaf1354468504fa09e66bc39795d6b35f4ef4395904eb35b1abc4a159ab8c7218d41d797f4a3230dc4940820323220a5aa18c251286166a611e81f484bf0bb412f8358b34f5c9405659a5877e13e2cd1c1e31f3d50c637e9430b343022c015599f8ef600ec01c8310b33b18fc4915805816e04a4c0254458f065112ccdc6ed2a21666620383e2b32f05b41a5599586b605e2cc9c6a7088d66469648601251138e62cd8e38a9f353e4a5d598f8702318abf3c77f2fcd66365bb81e732f15f9ebf3933eb3174c5c9f359898de211fab26c6472c99661e98485e524f1661625e85f0b30736c40f38d5cb30337040f38d78ab07079c69f4c9f993e329cac18cc0b2ff14fc24585f0b2fb079c5bb597b8da6111aae1c77f3172570c99f597986b62e1a1a4c377069161a612698689083210443c5815b02a144a39ac16d2fc61cd4a8e59778c7a2f6acbac6db0fc965ce31e8922aac31f3c17281290f2255820dfc129037d23b63c688ecb2e303d426559118c7a6442cb7c78b0cf965b61c59176ad2b1bdcb4a596b8dfa1fc2cb4c1452e19659e37385a50fbd65965a782b9166959363bf964d31713af6320863d1d79658e2b099618ede1efacafc07d00f619cc3e1595d82f236f2cadc6fb08fd656623f9957880a0f92caac4710d51654e1da84f0b2a302440bf594f8ac255caca6c777078a1124b5f9356aea71044ba94dbd82de49026d5d13f033a47f26c6cdbd1b1a15f46d54dbdad8a36f2a02c7892809652e3bf87de9b7b36f42bf8daab29313642a88536b28f570c66a560b914a1192422c82d108a582aca2c0850171650e13d97b8b28304ec09a87972c6164fe0ae9376b27b0bbc1ac593b9046046ac9cc0b10166604cc1b95c1003e01d40929152b26f10742558446b26b007c03a8124a12318fc1019090aa83096caa059238d8a648ac99d3b9046218d2679c37b19e5628635c98a0b16f17dcc5b53fb8faa4feac2dc6cb30b5607612f981c8ba303542e857cb845e5f2abbac0872ee9) (ReplayFast.packedGroup 6 0x371e08193c69aff15fc2bc857d1bf935de2c185851be1355672885851cad348e1b38e3680ab0c5c02a4d158092591a66fc5f90bf666d262fc5fd0bf600dccd048f184660a844784c518bee17f4cd483652db1312e12187b933cd311e04480ac981718fc31e8c4c958b3cfc0ca81971df1290e31d87bc893b012402682b4854f2b147f2849d054e0c542fc85fd1486311a524c709148f4f0ccd64a43854e0dbc5628ebb204e1a5c35085f70bf2348415682cd182619ba426c31d1e8512762fb8d73109a0da460586b9148e127415b836706be317c66b8d312b2e092ca37484d893a29145248ac50eae1d0462599f705b6213466b831114861d243a087bd0f7e0584cea4a43948e127462583a1148a2924521871d189e104cb6985f11ad1290e45f8f90909b314463a849d1b02312c16a8c0b04920adc2fc8d770bee35cc56287490e82078c922884d112e600cc50863b1485314624e82cd189712745628c1318a1291e2fc8d770bee35cc56287490e8218ec31f8a438f7a35fa24ec2a706de17e42fe849d04323aa463a449d958a0a9c1b787490d2e1a843478741055a34843de872118a10a9e2fb82a71ae62b143a4874119be1ef431d849d06d20d9c1af8c0b19ae6874698449d854e312c66f8ac50e921d043de8a490d2e1a3c6c0849d0e4a290c6a084c1220e58d2521c7490e822b143de866d0f7e291452486970d1e1c948ba8d690c7617e46bb908f220e3554b1a99d710d2351a24ec5f7054e312c66f87490e822b143de87bf08261e842fc8a43148e35ec339821b1a2a348c24e99631ad112767ea8fe51f26405406e814f093a4e4a691c5f91aee1b642fb8d730d6a18ec245968b217534561ca8ff299bf17e41538d770bee35cc6bf863f316e3fcc1ca82a71afe312c34b868f0e0268143928d2133ce086c11e8cdf0bee35cc3b085f91aee18fc5218a47158a3f547f28fa71f823e4c80e80dd029e317c6c086b5217624b443b860307ee01140f182be98bf17dc62f8d7299bf17e41538d770f0217dc6b987610c7e14fc7d387a512321fe485d8d8118bf0da41b38c0b03c6335a628c5f91aee17dc6b999ef1afd0a9e1538c4b87263fca609c7490bee17e43a099ed0f7927ce2fc85fd046608521a2cc4b1f010a9e350869713e63c144f98f2513e6317c1a28c51070e0e5466f86a10d2e27cc9a58eb5158a1d5c3a0836d2e3a0c44b2882a718262cdc0c29a0e982705b46099a0f032a060c76a4cdf93e60e1c62f83450bee0d9466f8d1516c60b9435a876531bd314634b86a10bee17e40ee9361055a0e1c75d8c5106ca337c68a8b633006564caa64c51958a1d2434b85f70d1e17f43a099a90f7a1c84c5b434598be27cc75a85f91d96348c3c7835b06ca371c62882e504960d14441942b1d825c747cd8be902da3d8cd058ed9072a0c3c8744f9b9d6a27cc2fc8ecb0f1e317c691835b1b8e0b941b28c5104960d14441942b1f363b062fb8ec10bf23b2c34b86a10d1e0abc0fe8d210e424f2c7674f9b9d6a317c69189f306ca1a8434b934b158a1d5c2fb85fd0e82591c18899a91f353cfe79c81a91e013c161578d211d76409a62fc9f31e7e317c78283872d9f2e240b78db29e7f27cc792cebb1e7d317e17986a10d2e27cc9a58ac50bf217f47928051054e0abc10a8d2100f64ddc75d8f74854f591c7b182a718bd591e01c85fd0bf60244082802aa8ab0d4cca84f2585e63c94b6c8f9b93e63aec7cd4f25958a3c94aa596e89e0b0bcc35089f31d6a2b14347834306da3c147cd96d91a4266dca2a8ff73441515656280512dde317c7fbc16d30a13e6e56287490e8268143de98b69e7f1a5c35082ad1a423fc2782c9f31d772b143a4868f0e8218ec46087bd1d7527ce4f98eb5199a3b262bf8cb29d6b1a3c3a087da9a4317e42fe8d19846e0852661cf3f1ea218647a34c5f9eba3cd418c8f6098975b3c7be49f38bf217f414482191f82317c4f985f70bf217f41018eb519860d4c1ad835d072a34640fc8c4b03c63e6c7bd8f5b0522060c782971d1dc1317e4f9828918be080c1c98cc298bf17e42fe8c4693e727cc2fc85fd0512086462f8fc0999722bc0329792998717e42fb8eb50bfa0d6c1ae8d19189607e4cd149f393e60b942fc85f7321a220ca19942b125e116c75a8cc306d20d9c2fb85f91d6a312cd0e8d18998742ec7654c4784323f024f9c5f90bfa0a2410c8fc10e921d04562863b0f7a3aec34786970e420b5462399f50e3e0a243ab85f70bf227cc1018ccb1d6a2c44b6e97d9081e3484a2481230621317e6c6820319152b1656290271fee317c1c8839d158a51546618ea99f823aa47f94cc38bee17e46618cc70c7a32fa665cec91afe080c6654c5f8d2e1a841ce8c5e9f6f3edc8004ebfac8e3e1a75dcebf0bee17e46268ebb1d895726ae483ff07fa403aae4d5c920353ede80986191f6d591e7be86191f212c4e58990269fef17e42fe96ca9f433fdc3008fa096273f0430c900a93e72924589820313e52fd68138ffd0c023e9a562c5f934461ee42fb8ac529e210445fa839f0be13e5e1d185f09d47643c66f4ac5958a310cd0a4ac5b44619ac5fa87b90bf217f412182150d2e1a3c39293a733323a8c7cb85f90096292458989f32dc2080c5628fb91e7e141c7d94f97b44617dc2fd866b17ea1a5cc9183c70d1e1c9426282430eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x3ff434b869f0bee17e42fd80eb0132020c9c68401265612141e385b52daa34840e640838006020c2e88ffc989f1b84b4f45d18d3e026434b80b50906313c34787410ba217843ed883f907e38b42bf8e408ba3313c2e84d21807a1d5403d806719371cc4281483f8b0a15e471b45d18d3e026434b80b50906046c34787410fb64f842e8881b873e5b7a2e8ce4d0afe38d208dc0eb007a1d2434b85f70d1e17e420680bd023605740e6938929e2658c33745038eaa1d041e084f502ba5ce40924119823237542bf8dc8823315f42c38e3681071a7c7fe80990d2e02d42418c4f01d6326c04184eb02ba04642818429015e007c78281248a071d543a485330d3e1a5c05a84830a0640048018d2126421742281c4fb201e140c2b78e1c89f706c406a9761103622c42e6973282331d543a485330d3e1a5c05a84831eda3d9c7b485030b9a179c70f40839ffa326c04c8c4f01d601042fb85fb017a102c1e384291a463d9c7b48f1b01aa17341f784a1115a22a4458883f28a6020cb9181bb072a3d8a041c031010600249b180ad04ca0a047af8f5b044a13ec08c80609a4706c40c48f291e4e03542e683ef2f6a5d8264dcf71193606247964c9b9ee2401404c901107de03543a487550d3e1a5c05a8483189e13ac29990190bae348440d88b1094210a464d4d2181aa5c84aef8f4c9937404480c85d70bce3cfa627c099189e405262fc0992029313e2fc8453271a115c8054a078d2e17dc34785f90cde313c39244a386ca049204cc5f70bf61024d004003816a3ff434b869f0bf2026425180031a42022cbb68485271a281c3a48d2112061d542fc8ffd0d2e1a7c05a808b2eda12149c6853d01d602bcbca83691a46326c62f87ef054d326e3a489030eaa14f4bca8369200a650c1ca8fcd016a1a5c35085f91fda0ac4149992b0afe326a62fc7890fba17e47fe938d1022059429f87490eaa14f434f86970bee4ea42d08c5f1c5e2a442b08765324238d4b3b8e329a471a5c34f80b5090a38742bf8e289a433cc40c98ef498bf0a9c3a487550bf24e3429e8a0f9f9e34bc5074a079e4a404422b90049023281c40885030a0a3d1a408d0030a1a3d2a2f4c1572b45000e2518099016a3ff434b869f1f1a3c7440884851f12035422c85f9271a3e1c78e88111f123e340c985cd1dba650c62f89031e7214342f485f9271a4e047c38f1d0eaa1d0427a854d0ac2000a481c04b1205317e3a487551fe62a5429e89038216317a408c5f70bf610241e384411021128e04c8ffd0eaa17dc2fd8741094610241e384f508821ec478e881183263b723d8c5df0e9f03cc326c1650399128e04c8ffd09463e4a317c5e109e9128e3aa85f70bf61d04cf983c709ea1a7c34785e102ca11340aac0eb0399046e07887490e82090462793ab00ce07341d19962800717e471185f71c4203ec0a085fb078e10a471380030c7e208c4178f91023604bcd0983291f01000e7c485f70bf2227400184a3043619d47fd40bd8eaa1d0427a40999ffa240c05e81550bee17ec3178099078d18be27580b50d2e1a7c20084830e921a5c3aa81792cfe171c2a3d6510a71055605e810509d6010405a86970d3e17dc2fc85fb2032404424285d707f603549c6900508ae02641e387b1081a3bbc810802f086a128445697272f7a3f7a04cc1050d1e02640bb40bd89d601042fb85f90bf610241e38429088202f49c6815520323bbc7c69005005e0214067815d07e24ddcb93830f1fbe3e8c0a982270e9e2044b8883a11f99055621480410e921d543268dfd02aa3e2c76e8f8709fa14e40178085019e0fc4028830f2e4e3dec7c0822702a61d3c0308811118e5c442a38f7f0f4618bc7c8464d8bc63e4a0aac0410bee17f46fe8f8b1dba3e1c04280cf07e25c9c7c081530c9a01ec0aa812303ee3ce47bd9a030a0e57d4cd788c32f0e3e42326cdfd2e4e3e040a983f1005e4ddcad1830f1e723dec28382272bea1d3c46188110a8e5c443d087a31efe5ecc7c840bd8bee17ec20483c7088213ac22984a9095a12ac690846b1a462fbc3a487411f163b747c3802f010a033cb938f81017a05543268f391f221f0428387a31ccd02f6b938f8102a60fc402085f90bfa4ddcad1830f1e723dec28382270e9e574c40b8319017a3df414482189a4704143a487552ae214e2690cf8d17df05740e649039206243445749039ffa13ac2fb868f0bf217ec7cd8409078e2fbcc2584bd271a1624bcf848b0e921a5c2fb868f0bf21d043ed87ef054e4ea42bf8d211c6638c471786ad0db218f448187069a4311748054bef89d617e45f7938d1a4611746fe8f8697df10242fb85fb078e16242758041016a00f43a486970d3e1d54350868f0bf21224256804f265613f429b815500a2020410d81cd1f163b742e5802f019e5c9c1878f8102a6015c1ff8f91269a34847bf8287341e0abc7be829117dd348e2c481052f3e3fcc2e58d232d823e2a7f9ce1f1c5a168c5d04d238b0a15e46914f9b8b121a7c7fe80b50d2e17dc34785f90bf61214226938d078e01f49bb8f251e093cfe6e5857d1c593c9622c845d20013c167828dc90b0e348a782c68f0afa15fc9d08dd49df31d243aa8ecb8096013c29c4ec195a22ba42bb8b0e9d770124abe4ea9ab565bc215ec29305793a7e0b08e51881e15b26fec15d296d37c62fb85f91d3d) (ReplayFast.packedGroup 6 0x22c4300861917a10fae20883ea9163066406182a31fd9081e103819503421f842398f70840f00fc0448049006e4f1c07c88f100b201740668003040e031c229847308de24a47dd8fb307521434458812c92531d543ab8127022a03e401f8059019a24a4b73812b10220c64bbe823f1fbe14347ed492980ba20bc448818500063dc4ba18f66840f17f401f85f704f202240248037278e1d543ab8127022a23c402d8289054624a4418818510923d747ad82072f0524a607c803f11e2012402c80cd2dce04ac27e8cdf12520c7418c8fe91fb25c4c11f815f289a3faa494c0f91f5a3ecc18b97131f563ee411f977c840f17f42fb8279006e016c066831d06323e7c7ec81cf047e310c0af820701023fc420186191fd10816102812a916320bc44883d0807f03747ea40038006063c7fe803f09d63cc2454c3ef282120261f994108c9317dc2fe8fa904f23e92322d3411ff102f607394d0807f000c0c8803f1de902661219412807f000c7fe8099007e037c06e8c9b188e3f2201fc7550e8213d405e8ffd0132000c34b869f1012345448188af009e3be47df8483085200fc7898c5f11522a3201fc04f12063764ae496db1252251401f88b1118e129c80790011e92141c2a2403f807e17dc324863f0c8a251c0304649807e17dc2fc8af91292192403049458bee17e4323864115f124a602789031bb25724b6d89291162231c2a5900f1e1e400c22b84a092531a7c34b804f0906013401f89031bb2572434785f932861c8c7d48061128a252c4a48dd51f6d20267fe8099017a202454f892900a2000c79595c92db607047fe803d26e206142fc8f6d1eb63cd401982290086015c27e850726563d9a494c30b1011206e0258dc6901302f47fe809900061a5c34788090e021c8c13d9837085206144944809800606146f880031b2e1d2405e87410f823ff404c95c92db63dd47b68f691ec2206c1178c4d0e0a0c3c7af8f5b015a00cc0448efd00822024bbc4df18006365c05e8ffd01325724b6d85f70bfa01446f8828103f124a67b68f69103624a26f8c00303823ff401e93711be206147b68f5b1d523cd26f8c18510352a563b49482817b17dc2fd8ffd081a0f1c21480bd00060264b6d85f9152a05446f8804f271a4cac457845309fa387c0c28f689c3f0fec250945d0a8937c60018a950bee17ec7fe840d078e10a405e80991c3e40046f88069115e06147b34e1f952a17dc2fd8ffd081a0f1c21480bd00060264b6d81c10e921d5470f8e211be23da448188af0a723d2428385f1155d38861f8804702a201a410d823d115e3d6c019805709fa141caef8f349c3f06140014df18bee17e4cd786730f421c044944a958bee17ec7fe840d078e02f400180992db6070454a88af030a3db254ad00f0092013ca3394171e1e400c22b85f1152937660a881431e9537563828f0708ae3f1a6cbc151029e3f7264dc0df1e19317e80d9701201121367d5884d1fb1091610c824490373db47ba87a31ec113ee2bf8dd8823703fc0d59468810703fca34400380063e4c7fe8df10bee17ec04193f109f6365c1e3408381063c542f38c9b0d2e1a7c02480e51baa5d1408d80892e3a648406182c327c2317c70f881b1899387ecfc90269bab1a3c3a0869f0eaa17dc2fd844d1baa63626f8cffd0eaa020c3a084f501323c546eacd151dea062c7bb4d978d3e1a3c07996b88107020c6aac5e50e9d242e237938c810713ac04186970d3e1a3c2fc844d158a17842a6932b08fe242a562c0eb0c992aae6f88dfa92171f8478a48a9a026115c80446238d72188a403c4530b32390a27dcc9b03990fae2fb85f90e3a0b4a041c7550bee17ec3a099f1078d000e05a8ffd0d2e1a7c2fb85f90006020c7ab83eb01323e2406a81891e3a13ac7c585d707f62aac214880709063e1c22b84fb09423e3445494532ec25dd40b6816f158a365c7168e2f1c620144aef83630b6e0a9c71b86b50eca242a403c0d5016a1a5c34f85f9271a4cac2298485094214b44548ac5100d2aae04c8f89016a1a5c34f85f70bf60f1c03c84010166120c7c3836915550fae7ab818b1db9020e0018ffd01060faa697c6970fe1348681399f9202917463a486970a070e543f843eb816a00f42fc85d1271a140c03583eb0812102ccf9945901f2040c69785c90d1e1a7c22687410fb634840c58ed51dd23bb40d4850728d134be3aa87490a721a3c34f844d0e821f6c690818b1afe3b547748eed0a0e3552690cf671ed22aae22b8118944f1a5c347871e8a07326c34f85f70d1e17ec1e3844d01e63e64347869f0bee17ec1e3844d01e6326c2fc85d1271a1d5402080b5007a1d0427a850300d2086ca2c8103144e3db476c8f671e6a0fc401780cf028e141c02b85c90399289e0c58ef48a071d543a084f50d1e1a7c2fb85fb078e11340798c9b0bf217449c6803d14ae140c04096e1155601340c58ed51dd23bb4771830b0a0e3b9418c8a26955701047b68ed91ece3cd41f8802f019e051c2838aab06160c3c2bc8f611eb6089c02b4c9b807a1d542fb85fb00fa01ec033807502ca326c1e345d1816a1a5c34f85f70bf61744241840901e60f1c69781651a4134be34f8697016a174424184891a47178ca5b45d18d3e00f43a485f70d1e17e42fd804f08024caca2c83c7089a12a4256846b039a0594adc4083816a)) (q (ReplayFast.packedGroup 6 0x19e494a8039233a5b14623877f1cd62c5457d86b51c9a3b8c5054e6b80764a5401c919d2d8a3b44769877b18be39aa768cc470db61dfc3578e4d1da23b8e3bd8ed29da3311c3ee894b92965f12735c06f00e20d049724e4d8ebe0bdca7c4c47807200ec03880731c9a39ac58f8c4716323b847688a87266e2c1433c87611dc65b145918ee70ef628548ce929505ee574485d4ee796322c7c01d933700e201cc33c8ee1007200dc01e8ed30ee613cc22485df09522b7c47893109da701bc01c803d00e63b4a768ce4d188e2c640388e6b00e63b443648679163e3b8477382f3163e01bc0388a4506820ca49724ee79da239341b38a149dc739347358b1f0f0a2912768ce4d1da22c8a770c06f00da00ec01e807100e618ec32397d1160d3b6626884992615311e7268c470eea2c8c76c8ed1150d3b66a488adf1dab15dc5794c479c9a39ac6238a8700de00e401e807309e613e4a4896489da713ccb2484f8988f3934d088e6b163e01bc0388ed3164629141b38a1506820ca46234ed39c9a3b462bd8ade9d7700ec01e87770d821852754c037007600f484190870862177c8424e6b9c9a2b7c7358ea9150d371e6e3844e9d53393455a8af32cf615dc5914e6b9c9a2b7c55a8e678aea2bca732c5f328e9242626a89092abd39060378039007a01cc39e8e409c9b388c9aa4e418e961e6c2b684f69c6b06c40d491c29c6343f40d690c69c5b00e401e877b333e389e3ac84f89c4700e401e8e218e7a1d2c27c4df1a41256c48de4ddd94a652cc5264dd98eda550a6eac6d3050d371e20e84ce9b2f05c48344d758b264bfa6a8ca550d92298268aca310d9228fa661c6b50d7a26ca64dca2914020ca456b4c5f947e28441948b1a988f00dc01d86c9160a078c621c0a321012eb655885a115952a9653585a114d92a362f988cf109649124a4c949158e16645474a8b93fa169450049f394e2163c536494b942a280c2c78a009293163c2d28a92928f2c1c2d58a96928b62ccacb4903955216ac54748f191e216842cf8aa491e32b0c2d28a8a8ee700e401e854d09e51b263b986c891631d7c98e99ad14da5244569489f809a0124353869b05692136426896f0b5625a2426c5af0b622a32424c8490b5216c4548484992d216944b947c18802642a1d1c02f00825bca1a2c07700f65b8c9b142c1a6ca54c41f3420b81aa5dfa104c4e509da1d6a050c6db0d6a5f12006c003076a1d543a088b1001a02842f284f0814322c4066864d0fed017600d8124801b0034458868f0d3e000c1da80cd00ba007c22380ae80bb016c1d08e6b1e0e03547e4405b806e17f42fd8eba801b3bd406c82c1120621240998cdf001a3f1c7a080d91f96141c01f8f7f019a2fbc06c80cf1e0e03340018f23030e02847af971708a65342006c849120604cc66f8ef5019e00fc0668003076a17dc2fc83eb041600344f983a31e723c047c58f911efa3afc7c3831d0a0e3e0c73282a31f0a53fc54f90e8801b082c77a80cf007e003447883a31e010036105884907d6240c0998cdf007e016402e805b00060d141d18f8b1efa3afc7c383a90a0e0f54bb4889f001a08221a2c20b007e0e8c79c420b9092240c01f834513e61d241f587410f8204cc66f99f72dbe17dc2fc8d6f1aea35441058c5e868b27cc1a2884d1ea60c647e0484d93e60e6c42641338e921d5409985389093212477a49038582033432688b1807e3e4a160cef501b2033c06d803f00060ed434f868f0bf21fdc16088490bca337c2ef8f391e023dfc7c38f8d07d623c428684371d7e113c6ee484981b64052160d0150e921d542f285df1e020b0429e48338d3e1a3c22747f780060ed43aa874109e1100e28280ff035a51a2099c4032dc100fe02e80cd0006035c068803f02663bac76883eb11e23bcc77182c11dd20ea430c87f71daa212476c80ff032a22c41ea88332dcd22c61608ee900060ed434f850d0a0e3bbc77684730bbe103cb81484980060b0477483a91a2a5f0c7698eef03421434bb389048fef035c099803f1dd60fac77980d11da223c477182c11dd21864424804920661fda424c0030bee17e401d8af70c023b823fbc13301ae00fc0688ed111e23b8c77583eb1de60b047748619000667dc770860107263b642fb85f91dce06645e843d39db206047694133807e04cc6238c9a8267034478a8133058311bc0e74133807e04cc0018049115e1d54be18903006e23c41f585fd0bee09e43a485f90a7a22fc0c78f191e5a3c7c7908f270c0218642868e648417000c1da8fa10c323ec2103c78b05ca0d320e7c5f90bf65e72099c0890266508401f4133840e00dc044803f07d604cc7a88f751036060479741338bfa00fc2fb827907d60224229847308de22c406681cf033604ca0e7c8f100061d2434b86a10eae17e47ae8f5b1ece0f4c0e789470c32227c3fb83591ec6363442482a706f258b2099c5fd007e17dc13c83eb0112081c229847308de22c43ab874911e2016c0668003076a1a5c35085f9128a251c3fb8359054e030c14481331f6218047d083d31f3e186444f8d8d10920dd4105413388de11cc024803701124f1c3a487550bee2eec2d0858f175a2f1c29981330952513416095b4928f0a8c0614945800617dc2fc8f3d19861804494c56f1d0522c601f88f1019a000c2fb85f91f763e8c7b890052042) (q (ReplayFast.packedGroup 6 0x251c10e97d11759087662386db0c761c1c384848b056e08724a3c31b002a00f434a825b30da295210ec31b188e005401e821d30da2eb210ec5890636311c3ee806f00da005403880730d1a1a4c1568215043a194423f89471561230618d8ab5118225d44be90bb15dd25f656396c50afa29c24bad0bb12ea5b142bc858314d925d62bc8ada923f296c58a835b266a282a460c31b156a311c460878b063600f401c9705124a4c5c4b8891f12ea1b6c47287de92eb311c492931715722bac2ca88fd130525c6623897111cb2394556858f155125c662388fd284625f248fc8c106361dbc3ca8657123e14fc3dd491f806e00f40398017063600e4b8286f333860f84c3f891f063600f401c9705155a2aa42ba8a6a923f0c6c37999c30792311c3c58925262e24ac45b88e50a1e135447e897091cb16542d08ac691830c6c01e80392e0a249498b8c47006e28949e28a2111ca28dcc3f8a1d11821b8451987950cae247c51685751451247e3b7958c91cb1b6c460ccd5145122c635e89428d6f28141ad8a548c9705f40b8921c86371adc32588b11e0a1ddc4728b0103c61dec18d80a300de00dc01d80710682317c84048b18b0e0c6a42ac2b1272e0aaa325c8e50c9622c442a8a110ec62394458864b10aa28444608adb122e2afc26a8c47123e1dfc3e5806f00e228fc62f83412d020b8448c8fe328f1215642a8c4691632304325831b0ebe15ec458891f188e192c3bf8039007a24ac46b87a50f4e14fc19284f70eb2667c64d491f9182245c18d86b70d7e311c325877f007600f431d97d1123e1d7c2bd8ee7059a1c9c2598a8f11661b9cb4f491f91ca0c6c2be8ada922f00e401e84d90a9a13da481cb010c8e2c5235bc6b7290226b447286b7290226fc2bd831a8d6f239418d803b007a1adc3bb86150d9a26fc47bc57b13591ade32586b7135a0d746238a5103ce28a235bc07100e619e4472831b11ee1adc2bd8b0091ef15ec58a46b786362394623864b118200e401e8eed0c8e1b6c35b87610efe00dcae1933f2cee168448f88df0e0e15ec2198abf0a9a42b2472c64b188e00e40098011007a01c403986c92eca19e4279853f11ee0da41af89b7135a26cc0be88e491ef311c325831b0d7e00f401c877509f2134cbb286c906ce0d7c2be8acb15a62804528876105c659b2472c6472b8615bc921464b863615f456b431b9182311c01c8037007600f40388073063629fc99b88e515f90c6e4608c47007600f418d864b14ea1b24be88ebb150618ec53e875f0db623c63bf8039007a13cc3b9853f14d61e94ca38a6c8c971f74037806d007200dc0168017007600f40388073266e13cc22494910ee6122c2ef84a90cf22bec55883e1128e42c4cc3931123364be4981814901ae192cb95431b9182311c01c8037007600f403880730bfe0c6c472c4f3089252443b985df095219e44599437262122ce3ee88f112050c6e3b085f3188e1dfc783853f0a9a0c6c48b8925267e1ea453e832529025d944d28a83266a38b44fd431b94d6311c3e59317116629b455284d528161f8c472831b1439230601c803d00e201cc4608d970bfe3c0447b89750c7619e4a4089a509e61d84623877f0a7e1e9448f8a1d10ee079cacb8a4b06b627ea4bac8c111ee29c44ba8585150525d678088f71182287462381e714960d6c4fd83291b2e1d844f998fd2c9a29f247bcf011b2e17fc47b8a930c7625d4c7e8ee69e1b0ca417082f892eb25d447b858115b52a4e6cb85ff11822a4c036807100e6520433c84d1006e00f485992fb08664c2a549c8f71e02365c62389ad1452079c528835b1402565cb22968090ab28fc0f3885492eb2b1c47bcd970d6e3c043b08c470efe17cc46087cb0022005c20c85751e0e14fc4ba8949084e2a4cae186e7329615ec5758939126e2bbc37986c311ee235c3e882470f4a1aa431f85f915cd25d603780731b2e3c042ba8f070ada136429f86b70ec2311c3bf85ff00e23c343d2891f122e21dc98b86050af62bbc3ba897515ce17e4acd879d0cf228b4a4081e71362294c0f1953f140525d662394230b5225d2786c63b0c7e566c5734f07807200f42794f058ef61dd45084f01918237ec53f8ed90b022c6a76cc7751da539ae0f190889b2f365c7358ae29b2f365c735c7771da5365e73588c114ea3b64a4089b3006e004c008858116022b2c1af80a314aa05f46cb4ed994ea01b403880730cf23b6457d4ef98b1e62e2735c8c1188e01bc036803b007a01c4039863b2fa229d45718afd1cd62bec26884991462079c52a835b140a0d0419492de9cd700f401d97d115c6230453a858131fa2c02460d6c500764cdc735863b1da23be4580864711822c5277cce6b1da218ec01d93371df22b8c32388c115d53be67358ed10c7615dc460803b266e3b9a460c6c511813bce768803b266e00dc01e987f0aee3b9a775c64115ed3b9e569864715953b46b628ed09cd7311cb628e6b29023b4401b803d30fe5b1401d93371dce330c7758a930dce2524be24eeb80764cdcb628037007a61fc773875f0efe00e477587a51ddb14fc2794eeb806e00f4c3f8917262e15dc4a4994b151d3b9e3bf8039007a2bbc58089bf15421d842cc994b127224dc43b88d72b2e1e94a228a110a7e2afc3bd88129cd75b147358ed19bf62c6c2bb8ad69cd700ec0388073266e) (ReplayFast.packedGroup 6 0xf40f18a8d25123e9c20a96b5089522ce31982490dd227ec525924510970de439b884a90df0d9c428c63306c609243f2c6e9005a0d6c51f967914c10d8e0168363137e1b1c3f2806316351f96016803700761a2c4838a608d171dfc319802d2a5e0b8c1b28a1086c70da41b186c30c661ba44cd835f13420de412682e3122254bc441877f0f0e4e6c4dc942713690d8e31986e906d60d8c325c9a1049a59e44ce4633805a08744f68367043a271c01689ed0d92278c32581e30c65192e10e802d13da08744ed8013002200ec1af864b139918ce1b489988c4700ec01e985c805b188c016857b0b022b1a311c02d0c4616145384623805a188c36d870100de01b401c8037007600f40388073266e112424584cf0c662394b828ed30eba1a2c7688ef30c8e2b92345c6af148e1c1a319c06d00e6188c380802d007a00dc22484cf08a600ec99b803909e614fc03780710c661dbc2b6867909fa1a2c98892fb26de5c5c982468b80764cdc016862300de01b403880731da23bccae18ae48c6700f401b8449091600b431186af00723b4cb82868b320a18ec319468b8c4623fc98b9405155a15dc5544633807a00e4016806d0c461c0401b80730892133c20e844f0d1a00ec99b8e230fca1a2c31e88510c664dbc843819322e11f96311870100da1a2c31e860110a218cc9b787e490a32b9c2bb8ace8fcb00f497c468b95c615dc565402d8c461c0401c8037005a005c01d803d00e201cc2c3868b122e13cc55a87e510a24cdc2248679091612a42ef998707c24c4494990b123364be40a493030452035cb954851807200f4279853f0b0e1a2c48b87e5156a188c36d803b14fe1d7c47895c30c765f4453a468b8eee1dbc3ae8623007200f427987730a7e1a2ccd647e5806e00f455299b911651a2e311892b124a235c98b868b0efe4cfc5d698b88d17188c36d8abb19aa2b5a217c57b15a510ae35d85f303c610bc993842b086e687c345442f8d76236c47188cf10a210bc13646238b0e188a3ecc57d13b5188e10e80370076188c3ec894b0fca273c4fd89a512920de443749499d7629d435a821d139e00dc01d97df10df241c52547e58fca52444a447e58fca524443f837910de440a43fc21d10fd21be01b803b120d1f96437867b0d6a2a3c01b803d30fe0874037806d007601c40398ebb2922278c54b8ae50b321f9449a933114d6241c52a486f90de524450189b78aee2802437c76710de54ac536486f8fae1dfc43749b18dda670a4a5c7d9007200ec01e8a7d14164cdc57d86b51362252c3bf8789189a5c1455c49b1843a27a41bf8a3692971d9c10e988f13d121be512806313e51f66311803b007a1f6451288a110dd25264d68577136121be10e835b06ca25d4661899910de093468d47d98c460d944db4623843a00ec4a4862313d229f499b8afb0eca1f641ad8a5a90ff16144ef46239d7608741ad862313c627344e4876532dd188e75d86bd0fba1ba412486232922440c43f904e8c4729d43118a4a92931af410e89490f16252c4f48a0b06fe1ba43b397e2929701c410e801504221f5c01c8037007600f44a591c90c1a018c36289cf13f629d453c837f03c6080c83f927f200e45b24a5c21d007600f454989f312964cd417083291256249443388d7262e0be4b4093e703c618ecbe889e293e729fca488ed09293287451b894b0d7a08744a4949114fe273c78386e90a9a2a94be249498d7a08744a48a7f139e1ba44f997c492934cd44929317006e00f4c3f8ed114422524ca5494b8d7a1f7410e89c7141a27ec374949112952a4e3af876714192a3e75d8a04943b28dc3eb80630d8a2872516c6c1145929b610e8037007a61c49de89cf0dce61fc4e94a6b86f22442528c03b007a1b043088a2d0c76116c5854a2d807600f4c8b4a258d8a1b1c4d2497d843a005454d8ab931222c224bac36506b626824b8c2e11cc9251ec6789f4923f177c22448f79272237cc8248c1807600f436586148f8b1b6c38446b78d86525a18dc03b007a376210ec31b00de01b4038807311821adc10e86c9159a5b1453a8575156a2b8a35bc03b1462345499b8a1d0af628a233fc1fd239119f601e8b010c1a2c5210ec06f007a0c6c01c97050ede2304623806d007601c4039821d157e2c04be8860d0c2a18ec3288b150d1a1a5435586cd26ba1b6c4df98f314c20e1c15682b70e1223fc98b8cd515b50876623878b1182087433f89b306ba0d9452a8a050ece19f233fc31b0ede00f401d93370c2a1b3447b89a4843b0c6c01e80392e0a2304623821d123e24d433f943b156a239233fcc4712ea1b9c36b867f04ca1e2c01e831b00725c143e5803b0d6e0bcc99a82e10ece251c495947309a61f144b8897d0ca25f424bec31b14aa2bec54b8387059a670c32b82b108de1c9a4bacc470f1600f418d80392e0a1f7c5d68c470f164ef41c0803d063618344c146b7863600f435b860d14b60d6c505491f8636311c01e93310ff2521c99a891f0c1a1ada10ec8c1043a311c36d86bd06361dbc037806d007600f40388073319e1adcbe893370ca2185431d935d0d1a1a544ba87070e120adc1568387149627dc24c88e1066e294c3a6996292eb00f418d80392e0a23fc98b8ab512e1087662386db0d7a09943c5803d063600e4b82803b05e64cd43b3892d2d3e19f4be688df06de)))) (q (q (ReplayFast.packedGroup 6 0x2c1c543842b1621181e3ec806f00e2181c1ae83410cfd1f962a092e08cff19fc71196a08cff3aec016806f00da00dc01d807100e62c7c52289c3160e19fc19481e318862a1a33fc02d10de2b7a303c6070fb20a5c3f288b30ffa19fa459c21d13d6297457e928128da29423fec02d043a01bc036807100e60ca43c28ebb13c62954565928106e22214c6687fd15ee2c1ca988979262615dc57147e59d7628c2303c2970fca0a5c303836c90df0a5c0168b2329223b52303c03700761b1c16a886f050d0d2e49284cd0c0e0d2a437c297005a2c8c2c38ecd150d2146016821d13e218ec31f984f13cd1f961b686ef0bfe08740368037002a005c01d803d00e201cc363981105aa3ebc14386750d4e1e64a88953108d60f84b3797028fb30a5c01b803b14221f644cd86c705aa0a1c2c38ecd13f51f66038806f005a28543f28341052e28445498a0d13ea087400a8211138e004c13287d910a227dc1c4943d2f4e282409c820310de2814360987690df01c403985ff0c7e19d48ea8e07062e4aca428c785052e28443e4821d138e00e401e928105ca220454785f3231e13e23f2c02d142a01c410e801504221bbc4e38297142201b400897d72d76018c8e486c5018627ec4ff8581140510ae3e482490dca10aa3ecc75d0e7a0a5c016821d142a28444e3899b2d421af412489f512b25ff44fb429786ce0a5a364c21d002a01c4108984e8d1709346df467d8c963baa14bc67d052e08740368039006e004c008801500e20d7c1b4868b0ed61e4c3ec836f07220e4c1ca80c302ea1efc3de821105e218ec3648959138e280c42889f68d9301bc00981350022087403680c3052e1f5c01c803700761b244b08d5114a626840e181e3126251940d492008d9301c410e80150422004403680c3052e1b240378039006e01cc3f289e315ca25e4428c1c302da24c4902829124051f9617187cf0a7e19f43e8821d0be61da4d0e81ff133a253c2fc953126d214542c484d32ac226aa3ecc67d0f261dac3f8868d0fb51cde10e824d04962662345c2971db119f60168adf2d8a2a1c7338297956a5d943648297043a278c016807100de01b40398b07006e2becb628a752742388c36894b305ba26cc54b84cb0572028c2479094852f087414b867d2d8a273a33ec21d0fb10a5ebb282970be6313435686df15ae1f34b6293a114fe1b4420c982113710a5e01697652d8a0a5c58c83670c8e0da450a98b513850a5e1b4807100e61b24bb28679043a01b416e867d14fa269432382b9052d19f633e857d135919f61af821d00da00e40088015002e00f403980a30eea4e8448b84f31c460d9c34694b30fde031c1f085892a223aa40f189fe8c97191c31f8b088c671b0c3778720882b087400a801700e659941b1c6f50f3254c42db83e12a210a5e01c8037212e064c8be426383c6644cb2b402d805a0da401686330dd2098c1af864a84c718cc13183630cfa1a2c016841503c60a5a345ca0b0572266a33ec26300da087403882dd007200dc8bf844b8326426220ac06d043a01c416e86c9007200dc01d8afb1366281415c928922fe426417b92c3073e063492b436386ce00b6319802d06c60d6c530824d0fc90d8e0168a11005a01b4131821d00e2105416e8633147e1e2c2258362882b19f420a803b251119f60168263162a18cc01c803d057226fc1ae867d14c110560168263162a18cc01c803d082a0ae44df835d06ca2984508867d8d16112c58d87892e0a2afa216c1872449105631986e9005a1054508835b147e29841269678882b00b4319842d137e10541268362882b00b41318b150cfa10b44df831b16021ab401c803d0e6e105447f87c50c02464c17b839d25b51cde0168263162a19f421689bf06362c0435686330dd200ec01e999106ba1c2453088ff06f21cda216c67d005a098c58a86330dd21f2c10e806d006e00f4038826504921acc0f182dd16024b2484c8fd30eda212c4608901150610b498f467d805a098c58a86330dd200e401d803d16361dfc33e917f10de21444df82490fca28443b182f703c659cc580863b2fa11f963f2863290a300b44288b1a8cfb00b41318b150c6622cc580867d2c8122ce0368263043a01c416e802d162a18cc01d803d0d9a07c430a861114221d7431d97e9147d21be0168263162a1acc4df885186ba1a2c530484b807600f4c3b86130d56601a20ac02d0c66662c51f436386ba2982131c02d06c6098c4288a11082a078c33fcebb160119f61bf8a3e882b00e401b803b22e6064c844426384c60d8c319802d007200dc1b3829704ce41241af841503c60bdc6a8909d06f20e4485244158c661ba44a389f6852f0d7c01b803b211200e48b980130022061c0be921c84c718cc1b182490e0200b44378263052e19f45808a2d082a2c32225c2e32a5d10560168b1b0efe28443748a3f18be0dfc170980a852f00b4131886f14220d8c01d81e325120e8492542638c661ba41b1824910de1b24016835f04c628146a883792cae0b8c441952f27361dfc3c3829715fa19fc57b42638f9618cc3748363049221bc1af8037007600f435c8263116610540f18a8d211210b494744158c66092437489f7109609aa131c21d002a00441b182650f9618cc374824910de1b0c1af82630fa200dc01e987f082a27dc5008a8b2689105635c80370076) (q (ReplayFast.packedGroup 6 0xe241b7831b002201b410e817f018e10ac14b8073156a133c21789ed13a6277c4aa89cd0ece1abc24991f72a3a06a489d442f85f20e2418d828b0cfe0a5c1a58a8312ca233c525434b80da01cc0bf842b156a133c1a5436385f20e2418d867f052e087451f89c912ba233c50c431b88560c6c1b18a36863710ac18d842f15f60be431d86c90c9631341458a7d006e00f4bfd84618d1a62221b1c21d085627a417c831b0c761b2458482030f1e0a5c58a842f15f61ad43e480150022004c0bf8017153a19fc1b7838914b609343fd8910863710ac21780150022004c0bf8017153a08744f482f90cfe01bc038807306360d8c10983e30ce62c242308c4d0a222ae42db8ad3146e0d044c185a704060ca49534511807200dc1e790a903264652230c42b05f205fc18d8363161201c421780730ce6005c1f180150022004c54e821d13d201b4063860d1572260c1e780b722690c6e215817f00da01cc267831a885f0a2c2158a7d00764cda18dc03d006e0a2c215844914f90a3601d803d00e201cc18d86cd0cee1842145c29702fe0a2c2c38aa0851701b4039842b02fe10a4265821d006e00ec038828b13d2123c14682dd25222662146c21d08560a2c4f4848f0dba0a5c4f686bb082e01b4039817f0852132c17c867f002a00ec038828d0b121444230892d114a237c22f8707079218ec21798790426279c30c92828a2300f497b44618d7658f2217c21d007600f431d8601108d0a3610e842b051627a4247806d00e605fc21484cb05f2005ca9883e3051a673c984428d843a0044036817f018e44ea145c28b08560a5c2178b14851701b4039842b02fe10a42658011043a031c14b803b091e0a2c146910b016e263a146c039232e19fc17b92df006e0e7c855818d24e50a2e358867f0f921d9c4a1848f0d621bac20b806d00e610ac0bf842909960be4008821d018e0054038892d124a229446f870b0e0e18ec14684611e160f24c5298790516084c888428d891e1ac410e801500e20a3414898a504223ed217cc17f08560a5c016806d00e62c8c17c8af3099e1f941a5c037007a112217cc02d08562c6433f82f91256235c14b802d16461d9c0168039007a2ad43b984f3163e2b0c29f8ee10f061e9217cc02d08562c6414b8b232f1e19fa0bfc02d043a05fc4f882f914ca093414b8b230cfe0b8c2158b190d5e0d2cb1e42f9805a10ac0bf8b190cfe1f642888af30c460be23f2c581150d188e14b802d16461abc10e89f10dbe4cd4bf2892d160a237c3858709093218ec3118a868fb300b410e89f105720be2288c02d02fe00dc01e851133722a1a288c42b02fe00b410e806d006e01c41ae82dd3132270a17cc35d138505fe10e817f05f227ac14b821d10de27b20bfc2f90fb205fc37d867f052e01bc036801300220ae43f2887f14c2263c58d96632ff62bbc288817502da07341c881c3240d21fe35788b30df621fcbfd48b38d5e1bec3f28a5d313a26223f2d6bb06ba26e217cc7d902fe1f9417c8297043a27b415c835d137d0be63f2867f02fe08740378013116625541c4835d2eaa266409c89d7266a24ac433867f0ec61e8410e806f006e01c41a089c905c20ca409482f904ce414a459c7d90022087403680c30fca05fc15c838906ba253c3d0867f043a01bc00a807104220d044ce832906fa22ca467c6af31391f9633f8763052e08743f289ed14c2263c1718377054a2afc56d87830b46575a3f2c7d90d5e19fc3b187a1043a01bc0388341119e0b843f289cd12aa0dccc6f47e58d5e233c194821d002a1d8c3d0806f00e6610c3fe8a590f326244a598a4f0ada1f9452948cf843a272450c989d12b91ff61b897de8fb31ff421587d9189a08744f4817f08a619fc037806d0022005403880c31306084451b834105c20ca43c288b30712296c48898cd110252644be48b3a2460a4495047fd885608744f4898306fa28da3ecc42b2cc62bac14b88b3162905fe215821d02fe1f643fe89e9071228dc52d868b16121e64a598aeb116715dc56947fd82fe19fc3ec87fd10de1abc43fc36f2fbe1e4c22983890b0a3772437d66310fd1ff60bf86af0fb20dbc33f8767043a1ff4437838912aa27244e682e131bd21be357836f0ece5f7c36f821d002a01c41c4821114320ca43c298432ce6363431d984e8ffb0dbc10e89eb2fbe0e2452e47d98df65a643ec87931c811f6637d97152eaa01bc03997fb0ada3c1a396c1a3036a46e20bfc6fb052e05fc28897fb18bd144614b898f043a27b433f836f071228fc62f8a6105c21e4c9ca824d054a162456d8abf09aa246c3c8812911a21444440417f852e10ac58a8297131e08744f6806f00261f642dd8abf027205fc51f837d323d05fe14b8adb131e004c0088389147e29840bf872c8fb30a5c10e89ed0dbe1bec3fa836f071228fc53087d92a622c323ecc78f301919fe33f8a03052e26dc508467f8cfe08744e3802d142a01b4008801500e252cc06389fd06c625641098a09016e27d410191168cff10ac505821d138e00b450a801500e201cc3cc8793042628245068677291227d2306c793296601cc00b836307c601bc00985b70aae5aa21b1c21d002a005c03983628c0f595c0f184cd221110ae303829700c61b1c362868d007a18343ec802d043a01bc036801500e201cc10891c906da5aec4f88b231386) (ReplayFast.packedGroup 6 0x2124288804f009267344b44525809e012457a8ae1154e1634ce645118092012c89f939f23f9132625494cf0902038cb01442fac5e120a215c10b2d1253fa141c2710506105623e84790d510aee06e819f051e0aec147821f10890c463bd831087b31474aad415982b204d409d852f2c610f46008935286c711a406480c5099e132404986f315310d2e22988071c8616345e2433180225d4a18dd3f10ad9004e0098e970afa385a009c587002502ee40c88910176002c1e842df82960bdc1964297aeda13ca146c46f01890a2e0a385cb00ad09a608588f8848713643cb8920843b1f5417396a283ff01e403b867683e31e0c36e83cf0c82187c451845e818f00443a587bb2f42090ca9a40738b5616c45d440718ede13d2037c4170dba117a036c3312e9a04c2031c4dd02ed00f63cb876f33b100ee3598249057209a201ccbcf16de0dd45bf40378ed618ec31e87bb0f2a3632016c25b0559005e00880811d4209043de4015862e3fe2009c57f1bdd004601680130072004400b8a648023031c01c82df333e0e741c88071043a0054108806d00c617fc0098037007601cca1e867500220b944e68a5d12ea363431f820321224a14133929c802300442bf8a28807300e4145832500c6004401690bb1256249446b84cd007a01bca7781f103fe105452241ff8072018c00890bb124a1334037892b11ae0a2c1928071043a0054108876525021e1442887a683e308744f39281146501be036821d13d64a0451d403d818e01b4771403980c6004485d80c7002628640368a5d0f0a08744e6802d14ca0a2c1928071002a084400880630eca17cc3e4877b007200f4496892b2856235ca3997f909a63634c27863b0f5614fc27b406d90b2031a031c013018e1dec10e806d006e005401d803d00e2018c4e68a551142230430981f10d82084450c8a4b13420b7452d82b900de29743288d8d0146080c845406f8026087403189cd007a031c52a81f1134200ec45086c114b60ae436f877b0c2618ec3558a1900221d7c3c29673064a38b2031c0c706ca0a5c063803b007a0a3403788a1136628c494088832866237c49781ff15fa018c57d86df05720c6a0ffd4bb002101be14b8011018e1dec03789b3118226744d281ff13724a04a12931c83ff031c4ce82e5007600f43bd86130c76004c00887c9043a19440ff406f851a031c42c806e8637031c470874d066e1dec5218708851738b4063406f80220a5c10e801500e2084418d890100de0d2c1b89281286624bc4a1875f05162bf21a5ca310d8228da037c0c70ef600b4037806d00e201cc38086df05721c24425863b160e2bf4c27867c8637004499887f92502250c3af8a3a85f316e41f04297818e1dec10e803d13c623040f889cf0e6e08744e48297124a1334a148954852f004410e802d13e2031c98e858113d6653c4ef428d8022031c01d803d0d562284661428b807600f4063877b0c2618ec45086c100221cbc3af990d189a220c328942b146e116c584401785ca2912009c35b018d0046063835b052e005c541821d13da29841268a3f2502220c4278013137e09ac14b8013137e08744f68a61147e4a04441942b005a2c8c15c8b151d762c0400887990f262c34bfc8b1a80230a5c0098011137d004e1b280c680230a5c530806f002604d44c78011043a01b40618017150627b40168b23006e0ae458a9177072a05d4051816d20b2084e825819d205d05fe124826b10024a0200bc297005a2c8c063877b118205fc58a86c500c601cc03882130cea50f41c9801684270a5c0168b23018e084c10e89ed0d922c341ad8a610d1628fa031c29700c5084e15b8017806e00f414b80c70ef623040bf8b1530fe1b140168b230dde087401c8015002e01c4039992f00c61c9433a8799333654c41f085252e6213da0bfc297043a27b4063817f05720d944df417f852e2c04380807100e605fc33c8297043a27b436f802d1646031c00a807106b629841088a3f049a0dc4c278857161905fe38080c7043a01b4038817f06ca0b720bfc297018e28fc0168b230f262c04380821d0026004400a807100e605fc33986f52a220d6cab98a6107b21fbc28c898f02ea2afc094816d234505fe14b8a3f00e2087400a821113da00b4591984f161a18f4101929c818f0a2c17c867f052e087401c803b06360d8ca1e828d042605fc06389ed139e279c357834b13d61e048ce8e4d2529084e01d803d0c265fb430840c7851a0054038821d05f20d8ca1e8213085e031a146c2f906c650f42158015007a01c403986730cee0a34bfd868d30d910be97a8295257d05fe17c8363287a0c6c145842b0cfa05fc1a58b0b0c7a2bf20bfca790c7a29d2063c363002201b410e817f018e44bc00a8071043a0be41b1943d04260044036817f018e19fc01c803b222a4434860828f05ee447c1ce912486c70a2c008806d043a05fc063842b052e01bc01d807100e610bc1a0851106c62a845418b1b131e317c05b9337120619e489243638a2201c403782f9085e0d041b18389002201b410e817f018e19fc3068a4d14ba548c4b0460d86361abc28883630ffa19fa288c07100de0be421783410cfe0d8c1708013026a0e241b7831b002201b410e817f018e0a5c4f689eb18ba25544e686af0652547489381a923c910be33f836305c20be40378013026a))) (q (ReplayFast.packedGroup 6 0x52bc6ed8b93128e324a538c76b1a821e4ca7394af1a7529ae231835f0076297435b83691bf236246ff86b305c6595c9ac84cd192229c415c8df70d1634e2231c03b14ba1adc1b4846305c6595c2668a6b1bf21acc53893df1bed29c6179876b0f2a1bdca738a611be929aeb2b84cd05c60bcc35b83690ed629ac6f6858f142a4ca43ca86f714c2380c536c6b929cd29863ca8a6094d71b6cc678a6c88c7118c35b8a6b0f1629b669e8d370b1e65d2535c6b7277e29961af8d8e88c71adc6fc86db1a721e2c3f38de70b522e4201dca5d0076372c2318d390f1663dc6f344638d6e37e4359876b06be37fc6c4879305c6595c26694e7295e37d201dc6b714ba1dac23182e30496595c44184cd109e29946e886b314d6375c9ac8793191a539c15c803b1b9a07749dc86511b9e36fc6994a6b8d6e374436d98cf1a65299652e86b708c6299435b8a6b0af237b2535ca6b0af237ca535c4930dba4d6442d8a678af2323a530c6513265216e35996571106237c9d9446394c2299c1af8d9526b231dc35b8d8f09262decacf885b2872118c6c34a678d6e2996373859932ea1f9c3c58d3c94c30d7c6c14a5d86d230641b48579182d296e3c9949b07221efa178c02700520bc2403c8070b1e16745cf4a59ae6a5ce40be4a5794ae052c0a7918b072a459a52bd2d723060e540a4925a91c3089c47091eb23e645348e191f107260fb417b91db066603749c84a0f941e38aa52acd2505c23362529ccdb05c2349a4d6c1cb039226b44eb85690bca1ca24d6c1cb039226b44eb84c32d59294626284c307a21f0c38e83a49497292c61a4a4f85ca55940b9959510d929363ad84f1076a000a525c57f0afa3114b628c1a948f18f4acb4a458dca4f72521cd7b1a8212646b447a986521e143d44a3fb03e024415a4a3b80fa553a167c4b7059e02fc51bc64b0e490b1605f82c531e928ce61d84f494633a8c1ba837f18a928b636186ef0e3d28a6b929780908b00bc06c9410840b17640a8889280135ffc49c4007843e211440b80b9000e002410249b5936a6152098c19f062e04c2512c3792b6528863c587970aa2423c26c803d064a18ec19081272629287612d8387056128663ca86510eda1ef243ec7950cba21f250ac6e1336128460a9970c941b2794b7f988094171b0c3924a098572246a502c41109a1280e315936094030ae4c1a49ff824a00940f949fd8d961f5435493c104c2616c01549fb8f2e155c94c49f783d219f427849f58ede15844f9c7930f7d27c619c938693db03bc26549eb8812132a4f4c92327924f124f3c5af02524f942d7935093c70cfc19e899b139217c24f0c1ab028a0c5c095974d26e9277e0828174903735fc48b8e7e8023004440d49db802251324ebc01133a9274e0089190939f0044ca6472980221ca2398c0110e6127360089586877b00441de49c980224d5a4e3c0113001270e008947a937f004452b49b980225e924dbc0112f5526d60088ea0936700449a649ad80225aaa45fc011117d26ae0089538934b0044aea49a18022571a26fc01109bd267600894c893370044a79499980223f0a168c01105a1263e0088a66931300448ba4983802251024bec011289125e600893e292ef00449e8485d802221724bac011278d2596008937892c300449b6402b802200aa040c011010125763ea81788d0f1d54343800292b31f4cc4b49558eaa1d2c3a887432d99253e008840f2869252ea5681b50346471a095c145025525260a3850708ae387a0dfc373037d22ee37188ba919f1b7c4674773820a1dca39bc0470e6d251e1be95888637059418d42638496098a1a6c789069925163e6986891531ae454a48a38de222a2352c6a5114501be247806e92431f54aa0420b8082082a48dc24b1289245e2bc8d76900f1f74403491382ae0732483c69b335523b637188ec9207168caaf490186e23aba146c0e9051923fe3cd99e491e30e2ca1848e5819e65123f2c38b0fc9238e3bd953e8c23136430848e1808647f2468c7cf21e5233e359966a808b089402248c1af5e05da459c69b31ad22a620e967491471a54a8548578db2215a450c78f285922463ce969490ff1b74c7c486f8f966402432c769290921663b0967690a31da4432484b8ec2592a424c1472f91211e01a972a8ff71d0cb2e47e584a250ba3ecc01108260904a3547ab820a506a3b9c15d26ee0d6c0ba473781be22a2384c1b7028203ec28680bb2df91b26364926724f206ec88046c98d924bcc0d1913e8d93069c0d291308cfb00441e284dd10ba4f44054844e8a231b3c9bd429d8092013c2888481053a17021a4c16d06910a7633e829d0d92160c53746c98af219f614e8ac90afa29ca297d8b91e66572a14ec511009e012420e84830dee192c22383b52f7e505c33e84810b120a744bb8aed13c22ba41c18913127221dc033806500d201ac26c93f90c222b94ae58dfa853b14440278049083a120c37b97bf282e19f4364852f1d821e1c26c93f90c22019c032806900d61c242bb8ad513ba2b3414e8ad88e1327bc5818b17163a0a761c1829c8d931444024804f0c964e8233fc4d90aa201c233ecaf50af22b82325c68d0d26120a311c1a3036a46fa30cc73d0e8614e2308c04f009615443cb85388c1b068c0cf90d68a5f25cc2bb89928a4b175c938451180ce01940e685c30a4a) (q (ReplayFast.packedGroup 6 0x4d643ee835f02f25b1454c83670d6e0da43b5863b295e59840878aa906de0e4c01b8aa504160bc42ea86b90832078c5478607243231fc15c8db48bab301c0948c2a85e335840948e5a84172d745bf8b31343a2f1a01bc20b119e1e4c3dc910706ce1f442fc972f1532043c554839507260dbcb6288cf26b20d7c0bc803684170d9cb6288cf0f261ee4a578a99021e2aa41ca839306de441c9ac835f02f21adc420820b0186007c09280378b0600da160d269086e41da105c7d10ed60d7c1b38a99119e1e4c3dc94fd041651c417883e484175b14a5786b71082281454c810f0b7e192ca4b410f919e2afca6640fd919e1e4c1af81792d8a2a641b386b706d21dac3d087d101fa1fcca66939511c20e4c1c88395295e1a5c26394a929fa441c3df9661021e5cbc31882c123ca17541058aa48bab295c8b788252341082e2ea91c681fb233c3c98a9906ce0d7c1b4876b0fa22aa42df839307220e54a5794a9220e18c409d80fd2e5e1a3c3ed40fda3ca59848e78a572cc245bc0bc87a101fa11ec23591c7229e089c17b833310f206048d490c5041646b252bc14b029e451207ec1790f4203f4412c2272346467c8d491432356037417b804707da4e3a07ec2270f42295c8a280fd1049295e0c0914e91c3233c3c98a9906ce0da43b587a10fa21fcca66836f07220e54a578697295253f488387bf2cc218c408782c12e5e47348b791e314ae2382563c1711705233e5638a9914ca17041af81792d8a1adc9799241072a2a9493c8ad723fa06544678ad295af04ecaad8a3b072d233e54c8a650b822b1c979839524f20e44971835f02f2490455296c5119e0d9c1b4819515ae0c6495e8231295e4a4c56c943b126a4cc4a438579165d2b5e0ca857516d92b1e54c8a650b820d7c0bc836706d22b1c19e833f027652bc0fd91fd24824a4c0d58ad715b20dd40b88b6c95b32d545c081e314f92b5e0d58ad39fee2e22563d4af153229942e0835f0f422b1c3e1955b15a647f49888a650b8205e49719241035603fcba84ad395321f0caad8ad4958f0dbc54c8a650b820d7c1b383690fa22b1cb3085f90f2a441c09d972f23362b4c56ad1fd062e4b8a569ca650b8205e494991fd25c649040d582f716a52a2e914915905ee486a01bc3670d6e00dc545915318ae0ae46754a8b86ce2a2a566cc910afa32a2564c02502492b1e56387b906ce18c435b876b15922b34567d7a109ed2b3654d8565295e55543394acb8f161e1c3c48d4e95930d9c3188ac702ba3ad409284dd020e1dac3e8963309e12b1e3dc86310d6e1dac1d28ac70e961eb42784ac7848252bca7e86728f7318c43b587b909e21ee43d7833f06ce18c43e887552e5e13ca20ccce519f610646854a8f85c62a3a54dc76b0ac2597a318d6c5295e596c01387fb06ce0ed4001835f0d6e1dac3e882f1153658cc3ca8631024a581a561c37106f23502467c36706be1adc1b488ce957f1a34a4b4abb830e060c8b1454b87f6152a55cc0e701012ad618c9610956345ac556d15d03064122554c5c10b7e1becbfd4aa7a33649040c09278954b2a84c6e8b7e954305b40b78da694cb29c45328bcf1cc6168c7404a9d953a411c0c49064953b062c0c99158919f00dc5fc88cf19b12a6e1da965b0006523254cc79706ce1adc3e88611007a423ca7d833f07a267ecb97867e952f039407383a4952b107437b8482919f233c6754a93a0925f4c8cb4a8f85c234a2546c04d046e0202467ccef0db6633c667441988321f346838d0f0be64d6405188cf18b5201e2e4880695170da401b8bf8896b12d42578080950f1a4c3468049009e1222532ca65311a2ee2532c5a9313d05fe15c817e872f586498442b58d2a1a341578397056900e601c837b14c92a0e03c807f05b929fe3cb994894fb2ca40b78c0e94f3489491e8705248529ce1b98d4094cb29946b44a7194e216742cb85911cb129c65388bc50b162eda538c5950b1e2ea2536c1b314d706e48da4a6586e636e2530c797310e1eea2eac5d523ed127634a868d0939297652e8c5307062d4a52ec37f07022ce24a3c9471b7235a41b88cb8928f251c63f837f1a51251e1bc837518d524262318d3107062d9247dcc8b167a0e04630485b86ea2d42231c37906e20ddc5bc431f846207ec16482ac806f00dc49a831f06d24cc4b2b97db16550c7e18f82e106be349218fc369063e0d7c606431f806e0c7c231893910ee0d7c6c68a4710af52bc6c544638d6e299218fd4af063e0d7c6c5431f8f2a00dc98b876b14d900ee3c5831e806f0bcc35b836914ba00ec231835f14d6215c3ca86f714c2216c6ca8d8f1b164d9415285f30ed216245bd8d871b0a1f3426a8a551a4a1e4448488fb0a7e21dc01b959690b70da417986f714c21e5435b876b05c6595c2668a6d1c0638249ac93650b120a94b2b8885106e220445b84cd05c61dac35994e714e237a46498b931bb604a448186df10b605cc2ee81bc90af118c52e885705c6251a42bc35f0d6e36546c78d8d26b231dc15c8249295e349442b8d8a928f118c52e86b70ed6595c26689471c1e382c3c986b329ce52bc700494794ba595c440947708c600ec35b8a731c2a4d641528c95172a377c4a38d3c94e72974b2b888128ee1334231803b0d6629e45398a7094f329d431e9a1c94eb52bc7044a738ed64d643c982a529ce) (ReplayFast.packedGroup 6 0x1802569c97715a60eca48bc2610055206e48b881b0b0e15fc6f34b8b8fa660924bac7570eaa25d2247cb8b1bba123c5d04ea98632001a020c04300813a8e014821498b7316c2244ea1a0be06348aa4e9d80fe5852748c14f108d0f4e8748edd342e0f4a726ce4d17a126e64dc8e409ccf399c1044e7f8d9a606a737c7d30bf21e649b48e67860e3902731c199033e46ca3dcd6d50f71396e05480ab2f152c1e583972e9c771ddc2fb84eb1cb61852649cdf70b0a324a13fc26f04fe1aa26fad2a31c764a8c2478df49cb7058408495e70411388ebc580ae9c0321747114d1b8c8e190470046018c02063c0c2915a8c0318040c492148293052468d4dcfa4ca373c8e243e7880a0f9a138c2712a9139360e18c929c8f13a42244e4182c2538271ccae717a238d683d818b242938c6369844c9c5b092cb7c41d383a607e2713c6db1c8d388e3bb99a50055383e3bb962a9c0f00840498b209bf30bbc0154d978d266182689c4e31b2e0f1a688c7011a26191c6884af395e637ea1d9c02b10ba0eca6fbcebd1d8e3aca11ac413281d03f611a80fc9aff067c0ce91288083011c02048d1819a35fc4684df18a320acc9b74d1b9a3645140a291609bbb2e2c5c84dd9882619e4a8f807b1ba5375e1da8003075a549a6e6c031006600bc8204bf7862e0bdc5fb4c5b881e316a211c481080a108a5e9c09109092f1e87f8bc723892f466e68bd30c822f426e9c4052969371e20e8482978f06d49324b279b8e2f1a48dcb5316e62d945938b710c7a246a343c7410d0d37466e892d523ce0c649574dd19ba2477c18a91d29ba30c5c18e92a49b9f0c5c18e924c9b8f2f542bb8bba95d72e446e38bb895d32bac5744dcd8c8e65da6e5c7451c4d371e2bd8bcc9b7f15d42c08bc29b6b1a54cc94975822a25d26cbc5fb29192a0e54184190ad935fe23984ce9af708c4294938a9aef01dc0ff86790f321bd431c8777176d188e869862323cd108e37d84850902108c1f24c9581ba32526a8c6af0c8e314a61ac6fd29d52ba66f88ae921ba06d48cf46018c0245925d5cc35192921666fd8bab0f0637ec42c8bc6998706540cf81a1246505260a48cc29a9f08941159248986b038461a4601a2be1c148b443f9806618041fc96c89a7b1f041d587b68467013411980809a2b345491181b5234534ee89092250352477268ac1af035247624a5c94b2262499c0ce91ee988734546214d3381b6033c89d4b29845e2ca2698d1af033e48c25c0c7011702324e6498dfa9937037c64d4d1b829605240a091ba9573012455c4d159a2a065c0ca90b49a2b45140d490b895d72ba457581a3033e431242dc85b18e90cbe18c832e9a1f343c98583f325f9343e1fe83ef2609234646890f5019e41ba5c5c49909262e2a672cce521f5341e90b91010352471a672c62324bd335689d819d23ed330e0a781432291327628697169937034489d4c95a4aa55d488d4c938c823a725c0caf30c8e4a8a591cb81164642d2468c0d701a240da387c79111a11c36209856c8cf71c3c33d870c94931abc3af8a48991b06249124acb95961f9a62fc40d07561f0432883e298bb32dc15c8c4098b7371c2684c53a1761d9480f4c47817e03da622c145229d310e85b9151033a450a61dc25d292a0aba61ac0d321f530ae02784010101306e2ed930a983306748d6404180824342603c0d301b240c25fcc0fb025d2edea9283e107630ec427c4bada3fe06748a04b81833a068c8a54b5d833e43625aac19d034647b25a8c5fd0d1e1d5cac083109013011c4044b2987fe39ba591c19f21792c7e07784d093c303fc4f04b1b8d8a64da58cc76d26852c5e202852102b615b258ac0352a192c36586901696231d443a3815702ca14da586c5cd20492c2e2c88e3896131f4c2e04b07860e0822184c77b06121d6a582cb05160e08b410f92a8960f2c1494b822325812c16110822f04564a72580d2ab043e4b0a57ec52712a900560a08317002a0cb6ba6832c93cf1e244f34afb8a82240a57bcaf716ce0dfc59f4af78706663a57ac60719d52bce62684990926374a577c79d0a712bb63239a1c95d7469c904819d21cd2ba657481af033206ac8634ae99be2065c0ca90ce800f0a4400345d595ce17540ca819b21ad2b9e57385d51c612b9e86e919f036e484a0f2d06d207e4134838906b02820c6411082f703c92b9671e8d99193a24046a1470987de11543844ae395c610d421890a695c74bdc21b90aa95bf448422b92ca95b7673422c8455226d2b66113822b25112ad68c290c322ba453c8bc8145156910b6216909895af0cdccb14ad3877600aa344c2030b5a0f3c3444abf8252474254dc18922d529462dc973c9313294426184c513120f4416c83a4840f05cc103433182c603cc1984a998ef6624a547d56f27cd21c626c854f09ed1bae08295b68d1302dc375941f1d2221c4344960a93b701244ed4a5783a607ca470c7450eb213c2467c3a92e8d209634c86a309051ee634f86970905025e048809705611dae082815d26ee0d6cc2c4631ac625a6a303d51b065231322eac1971c69106603d98d4869b438c902819d23450bc60b8834c821f455c904818d20c103f60ec8214806f0d9cb628037295e158454d86310ff61f0c038839f29d217c401396d0806f2a644678793006e52a41c88aa90fe500de07e88cf0f26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2211cccd524e5005e11c80170bbe0c0c3dc87eb09d613b46ee87d31ccd205692e91c70632493a3dcc0170606177c2f085b9047215843dc87e1014d1ee6aef8701287a0f6c574943d08a353045e8842fa486061493d43db882619dc11e978487a750f461a43b38e0a4bda181c0170bc20ba64e383db030a45720ebc1d704210b7636982750d510a8e0a0814b23c9094e75d8a791d8e060476a41e59d3e029e2758448802f08e42df86fb0fa610bc3f580171c02029c0b08e9f09d613b46e989b91bba58bc22440a7802e380415982390b7e107437d87d30e02029c2078df10ada056c760962908861a1c6e5825309ba0452053c0171d3a0acc217870103ca029c1b282dc814f005c18d8239014e16fa13ec7d32c5e5bfc1518ee283cb10bc11c85bf2d8a0e241c587b8814f1c04a698ef2802f10bc3f582390b7e107437d87d30e02079400b846b08e637f425680a7088609f409082571c7613ac2b385650ede0c0c12987bd00d201342284253ac1a5c94a9b8253076509f63e985672e5e095e7c981851eed029e27585670aca1dbc62d88330d2a1b2cb9783030212082470387bd05d20ecc546806908a1005e27585670aca1dbc20e86fb0fa611246ee8e5b1b6a534cb8e972f0606042410484830f7a0ba4027938504fa005c15780a683cb159411c85bf0df61f4c3808a9b095a07941b282572a6e1a1cb0642578ace073455841e5847216fc54d84ad08e610bc3f5841d0df6114c3e983892ab6159c0e685650ede1e84b62870107220e4c1b687bd0da6095c54683d30d5209d440a81e487a7519c4ba41e584ca0f4c1388edd03c9205606e88d083cb10a440a81e492630bdc82d4815831e2ab20f2c931102a079206ec0dd180d2a6e21787eb0ede08e42df8ebd2ab63b6419b87bd26b2107437d845307263b04b7f848317564e1455a89c7831e0f6e54d921684fb01dc32f827d26c5029e4b08673014e0f6c4e34ec19d7a2ac65588ec127f93b661c493592d8a1ee620e86fb0fa60db43698e312dfe09d43dc86a89d7b0e54217c2390b7e107437d87d30e0250f4c5187490f26556cb0b94c11d7a058474f84eb1ba610bc2244ebd8e02585c18d82a117a23af2768d82f1c421fc2760cab1030206348344ebda33a49ec0c092429cdf4b94969930b260a4bec8ff814501c2211a731c143029e4792726d1ff23ba1c148fb4c958e0a4bd25d5cc951755001e96692b925be47dc003913a802b4a1c8bc92b52556475c17b8014800f034c0a280069bd7465c0c4923c9b9f0c7418c92d8983347bc8eb831523c92ae676c8ab9032e306255cd0eb032a434a549ca93235a43ac0da922e95272a4c76090d2952706bc0d491e685bb0e2c16e4a3ba27648f40d491f68fd337ac2c38deb0afa2f0a352c1610e19183e2b0881a884f0a8c9a74303ae5e0c0c104401781da005a13ec02332ad08e613e855f0bc216e421395df09ca13b42758a9302c21c0475e8dbf1cde4e8c1c982390d4a2ae457442398c1e5f44187823913fd1a965e899e108f306140c8906685433c0490b91c70356499a13ec4271d7a05842b693f12a42374c38682b32bbe13b42758a93056e1c0451d87d31b7e0e4c1ce98a30e9a1d243f485bf0d4a09f4a57836906ce1f6c541864b054211e47858dcf242e39347314dcf954a05b4768447997a2246c6e78185246a3c14915427d8e023c5423c827d0daa0db418797d09e2b2ba45754f0bb3c206140c890629527109c3808ebd14761f4c78585e11dda104c5498a0709da3c5278cc4ed1ccd3c563f58e669e17109c3808ebd14763a747718f0a9e1f4264859870521553c2e2768e9d02c21f4c733831b0fd60e9418583409e0f1d24c514f05862e46ca780cf01246e067c8da4f018332545a700c06b00ce15b2300c60122fd109e21383a11b7e676a23cc4793011109e75e84270eea52bc3ed868d1c023c043808a3b0b72157c5db951f1dd93c0621387750fb61a3475e8e01295e1c0451d8ef39bb23bb2700cd770816388428144278e023af451d84270e7a1d2c3f58a331de635de2f096009477103c2ef8a3b0ad92a4ea1e94ed074918068ce8705232d11de0cb9130884f3af4380881b0b7217842ef855f26aa3c043f6955b33b602743f08d07084e02cc0588a9300ee00841088d76884f3efc34387d30e020a1413a86a92e4a513c23b80af084e01dc01482111c025eec6bb8bd10c013c063808ef3a87a0e94a768eed94f2061475d4eeb8ef60c2c3de4ab995720b249a74dbf84f660da683cd071b7e43c40ce91b49dcf103c2684ee38e0217e42fb99eb1a413b8611e95289b7f065c0ca90da869b0d347708197032a432a575caeb1b7e2e642bb8b8e9dc343d40d491b89dbb310c0c9818f0312416276cd1bf21f606a49074ed5a2fe1c148ce4ed3a4e6465c0c0923c9da305bc24c8d869d9b1e4cc514ec794f23aec0c091969d8306ac8944ba18cbe0202549cebb14f22e840c08a929d7b158401b881a9d774dac92b4e478d0e391a352d83b0d4a0d624dcc7b9090626e41044bd391c639024bcd7ef121a05dc4bc8bd29cc7398c91a819523d93ace92f91bf0356483a009c0131bed3abe20e94b09d5305147544e078842026a483d337120e4fe26f5cb990afe2e3a009c0130afe161c3208dea920f08c44834de79c0e03126eec68f0d3e111a5d0d1530e0a) (ReplayFast.packedGroup 6 0x365e82681932289353e81881932171346e3698d97089d0ece97d83b3259133563a4874705bb0b749b14c8f883a5e2a5d6d3092bfe4b425c5c7530eae399a579d18d031248da556c6ff31565efa541d19b032642c24efd64f0c09271e3bb963a932f353c923822724a10b0622482c11c6a07b668d81ec9263079c6ac46558f82195499543db884614a41ed962e923f5d14c68971c8e171a3434a82ac8d23305c15c8c8e8583271c16041ef83de383a307c5852cf914a6294818503224192294d213031641e223cd03d1262417a068c0df01a244e2212c6af3115108eb7b8f8c87b73e3c0c28f7286d7377473386910d46111a17cc35d2a6e0d6213ec70115e637d4323847883b301340ec8ad2848b26dc1b6825f1bf108e60188e8883cb4eb438540bd8d5a1acc52540178472485c8e381ad24f1004e0f280bd002e004ca62824526ca1d2437d93952a621f4cb7f8b8b0846103c74f84a90c1d091600980172e7a0e240bc81e533c508e613e8195033647f20f6ce0d1c0907960098017272a54c4a628424802702f40f280172bbe004c0f682390dd61c04a9882f9175a53043f084508473079400b80bd2bbe004c0f687e109d61c04a9882f9175a14a448f823883cb07b405e84eb0e02005ca9882f900262eb40b0899703ca247ca6084610fea109c1c4817908a107960f680bd09d61c0400b953105f2004c5d68e9f03ca109c11cc239298a2a0a0f6c3a10027004c05e86eb048a004c17c80bd0e02005ca9883db03da1f84aef836a88a310bc1828bd086d70c142284245802e02f417c801303da2e2c0b08701015e02cc00f812506d6335420789ec83db004c05e84ed09d60be400b953102c21c04b6b8155298a157c0f6982f1be107b607580af2b82008400f97351cfe049419a866f03da0912309c08b13bd059e5568e6e802702f427582f9002e54c438095df298a004c1ed8461298211243fa96d7297a0e240bc81668027005ca6280bd2bbe13b417c953102c21c040098367295e1f6c9bb81250cde1a3400f87f501960e540b3d9df1c71004e00b80bd09da13ac17c953102c21c046e9840f2dae132c0b380772a621c043098d770025184e73f8613061e27fa009c013085d374e00b80bd05f254c40b087011bb2059c6e94dd9802e02f427684eb05f254c43808dd918b61a346f8c3950fe9376605e81611ba730d46bbd99526ed059e209961703fe059a66ac5ed1035316e209981b0cdd30d6787818b14f127ae22089ea85f3005ca6687d3017a1e4c34b82f8980703cc2f299e8817b556c05e4bad88264e8a590c1a50342436a307d62f175902f600b80bd1642183c5c58c03183705e4603c35d2f25300e30782e8975b3cec0574b21802e55fc590860f87420e7c05e860f17575e5456dc35d02f1183e3808adb002e54c430783db1755183e00b9531298a2b6c21283e72dae02f4b7f80eb02ca5774ae08369175a104c546860f000d2eb605e80eb2bba2b6c5d5d6d702312b6e00b83952afd28ee56d99d13399001e51d80068c2b07a430a440b81aa038489040078816001a5c5c2b301de17b208cc601031229e205ed9db0232005c38080bd2a620f6cb6b96030fea0e6c55a4b81806200bc8244119aab6005ca9880bd298a04642128b212e79109637d96d7084603940618023084a656208cd9db074204620b3c4cb0bd9046608c816716430e241434b07a38e49e40db910082cf046400b80bd0e021fcc1d2873d0e96059c519856d0bda132cc78835b050f05e41744119802e54c41f394c5017a1c04b6b95bd0636157c55a82352bf60e5438095310cde52bc33b82370fea1a3434e828702321fa2573c5870afa357208cc119339a2b6c2d68dd12522300a55ac60103263c3a294c40f32e1109e21394c3269d08e62948238923f17b42af99709167182433747bd81b2036c9664689804e0f1a307cadb0231175697d843321650d3e0bc8ab084270634109430595ce175413ed1b5034249020eacea10306060482140bd8fa61e4c00b94cd0ede02f413e8561272a54c438081d506020c143de9337108222ca0eac0172afe1f4c3c994cd0ede02f413e834f2d8a1a74346836d07260e4414387bd03aa182c6e5427d8d2e13a423040bd802e533434694970c1d005e00b827d020a56dc05e827d0d1213ac48f81e49537238c0bc49c7886a10c483a440ba3ee4ae418c92de85f30584583427d802e1f4c34489c705f25f0c3f085b91d3a58bc13e8f0685f31c0400b86890816271c3438a9b07b61e64adb84130fa6009caf487771bb20be455a4a9b8d12102c00b89c70e021a1c04595dd00ee07fcacc87990eee2e2a205c40b0bbe178400b89c73286216675d848f831e1802205c9c7002e1c0434380bd2aae102c207960f0df6123cc16440b8816552c00b448f8da64df40bc440b8d1202f4a6080172e3e14fca1e8ed1076a102c6bb894b17a2216460d927a84732a6c2478bd1170208e2247cbad091e4c2a4e3c689138e676a55ac4132a3d02f605e8179002d2a6e93d8b8124e5271e2f0831a817b271c2f083890b720d7c00b971f2fde02f454d4aad95b24b9254dc94b0fd102f6a1e94d1017a539403b86fd04b62c824e3c35f10351a262b0868881af034406b903a9373036c07080d5206d25d6176802a91a3580c40d47b9b2860e92344c0170f265284c51430386fa)) (q (ReplayFast.packedGroup 6 0x12ec040426f89565ea4c40869d04de603a292d30724ee175c9394397872e149493a4ebb9d763af22e6c5cb0b9e173493748c988362324c7b4ebda4f217649864ebb8b96173c93b4eb18afe3a02566cacd1b6d3a5e87e81b52385399e349869b0e49398ecbe8b86982715e42c28c129c7348cc8c581872145383eb8e80b12fa6023c2424e0d93525e4c5534ad381522b4a703cd8703ce34da6e8c58531f52b365668eb09b971e74ccd4d219a42459c83c8187242528960f38b6e858328941bd82c09b8f1bc45054c9999320a3c14990e09933439c148921e958732645618d949a4334848ac8183208d34860c6818120c934566b383291a19245e08a825f122e0d62503c6970d1e281c38f4d13acae4cccad2436381d20d8a66ac6ef301d334637998c498b74694872819d240d304e74b99831d352be6209840f0e4d2b360f38d6684fb167413e4ab98092013c2404a978de2371a512cb8306f22d2a48dc91b0b22166c719491b977e16345d148259b5a32b49408d5a8a3f580c39143398672020228cc2e505c6334228ad33314490b061c18c8484fb163c5df41c59b862f8c1bb8cc681eb2c4c57c40d1838a03442fb85f90e020e7460998b71d6a324a068c0d10eea1f4407a851b0a2a399c1608dca81eb034413e80f52d8a1dd426c854f0fb62b3434686931c1a147c23f42c18eea153c28d87d106ce0d7ca5796c51a250a7ec9387da84fb03443ba85530aa2153c07a81c5056e1c041ce83a107260da41b3835f2d8a52bc6df97d533b63834275937700a204943ce82c10036007c13e899d28422ae49ad8dd11235071e9cc829e81a3206c0e285530a9e0e4c1d0839d01a2012454b82d1133a5c74a7f99e281a3034420e81c5074203d462d851b0a3220940e3848298b7034407a841d038a0e8424084850a3e1a640e3483b89d62b8a068c81b0a9e07140688049269e154c4ce453183324bca098c5cd0bb649e2068c1c507260e8407a80d10a3604c43e987f1038f071c78c82e8838f1a6c3469943089904c62e180d1838a0e4c1d0839d01ea14c4b4b84fd12960d2c93c930925e647f497180d11cc604c4414883b0bb6071a298c52101ea28ec41f42d386be05e207ac55301ea0714ca183a11d8d03d638081c5081e584cb628553038a103c1d080f504660ba429882d306b60494cf1801f015914c61d0827b33c50b4e0e283a10e02103c29893db05d2584c1b6830f266e15441698c93085d30d60d890f8978f44141478293222d2e9e0dc81bb21b52da68c690a5030e48da216c42d22fd2c9e917909f030e461a58fcb1f16432c840d581af21b52c8687881b523692c7e89891ef035248da58bcd151c712c1e1ef8a94958b10749cc42138302084a3a7c74f1f1e3d640d88f028e9f1d3c7b981a51dfd1d3e0cb819b1e21131e0c38a78845b241405d882e84132da42cc8b78838b1c0410485f90bee071469085510cdd07161048003076a1c042078551038a2b1441997ac838b3ad400185f70bf21c047ea8f93316e08b401f8aab17a237dc2e781c50b02408c42385192015123e8558193232d082638085510412123c3a78413098e2c7c38082090aa2123caaa95990826131c26c8cd4898f52bcaaa8678891f0824380848f0aa2082458384c708261c041748b17163f206c27684eb06d61d1c3ce8ba70d9619ba58bd4af06d20d9c1a28678960f131c10484130aa21c0407796292c1e2c7c2218ebd0826154c3bb8c5a95b72c8458344c784121c04cf1848f89b2552c24783a50f3a57ea247d54b178e0e943bb95f288eb0d6c9bb4209986a2b142a88209186a3b0458b851d0a9e1c0427e84c72c52583c58f84532b3610a4a608e0f1c862c9c71d962f1926522a104cc3504123aec0c78eed0c021146b93810511f20e92104c209186a13642a785510e0203bcb078b1f08ea566ca60845115b660b2104cc350a9e154428d8e071d763bb4af7895d0412123a703c70101de583c58f84431c0e1074acd847129820b7464990289da33de40d98ff4964f2c9c5e89311260a490cb8b856f18a62f0a6bbd65133b530d67688553186a35dc55a4ed19da2154ca5b4ed5a0d2415c0d590a49b5746348ae81ab229d2c865908daa9da3154ccf18ec782f20d6c9bb99da898f1364a5796c50eea131c3e0851f1c1a13e2760ceed1c87042cadb44c7ad8a1dd42638e431dcd316e62d8a8d27b53af633795992bfa08dc9ed4e438fb603a4ba54b23831e2c8a5d3c4eb1cce1e7462d480795d211cc237971a86970d2c7218807174d22ee3e688ba97171d145c5420786ea081a750c7cd30e5314e35a8c52859f1bcc1674131828604c2500c6b3140101ce2d2807285bf089c16f4e9d8f1a6062744c1412af539fe2dc984c97f305045fc415582ba0552145c04305151cd61bd87349cdf1d84ae74e5ba0d2099c90e4e3b9f2a3de40cd90249c73446486581ab21c538d61a983a48e5b494c39690cb033e43d26e9c38306f623ea64acc9525d92f1e6e981789617390c4038b0a96bb2f1c5aa8b5c85bb5c9416e4e0fa4da5c5c9354cd5938e206a23ad745011210ecb07847508de335429e4e0d8fa23ad47334e07ad8a0da40594dfd8d321a8c2444acd8eea52bc3ed84f9075a1a343e0847e94cf2b342c18a669bf303cc2674df58892206a6f8d2c723ba0c5c9614dd981d267a26e9c7d52b15) (q (ReplayFast.packedGroup 6 0x5b141b495c085770c7415d4c458d9e612a151c2a318893ec618e92aa9f5f46140c9909c8a2f145c4b087c29f5b136466395630a693eae0688dd09f530f143bb84f69f4f133c0924f29a33606249204dd19ba23ca20b3c43302cd3e965e3947e9593085c10c807b15913e8e3e884ed1d6a226a7b0d17f1e37063c92b4bf18312437204fcbc7258e4a7c14a912080db2fc4036809e9d1f2f1c2164d5d8d2a49f2307c60f0af23d842c28e8f151e357215ec6f12f821c9204fcf1b013e099c15e90c89e3740b478d904a9f430da47cfd6c51eb93e6e29c87c109e13e663169a0c87f308a41fc44f989b213e244dc51b1c810f561d483ed11360f527c6ccc72aa1304e0c8818f205511962328ccc945303bc5144a7f80a229fa366cc130d993e2e18b87a32ea13e1626c853880db05140364f0384ea0a143544edd89c20bbc08a49a18a6a013c4d04dc3889260bc48f9840998f1cf43a1853698bb03847be406d862e01b2619cc730afe31a25d0cc330afe31747554ac3a41206248b14a438e0a129a4a3cf030c5a07fa2aec1511db912665618947148612646e18371198d156e2ae855b0101197632e8ba0848b0db412289169f0708f40f94f7f89b2640cc3a4f7d87f6015a7bdd6f518993dd68c2922d030e42727b8c15d29c11ea60ae972e8d7360f4279426d83c61ae413646738a821ea21f3c3e70ce53db63b187a89ed31624c5c450f8a1e36a24a2c9451b5911962328c889e7b3cf47384f63ab823d741744ea9a57a4b8c89f8ea923f93d6e7ad8c3c87871db433383c293bf1ab44ef4f618b0a15e474d45ab8b5616942d08e248b5738cc2d58e529ebf48240c590729ebb02c4c9a80b29e9b3d340c8818520bd3d36903818b20e1383e3208f4c93cb1bc4b8e89e51c1d3d6e0518df29ea739d41948d5292e313543c889708ce7510c1f444b9b1de15843b78f530be212fc25c83d1074a1f0cbd082c929b619ca226c4bd0d8a11327abc6f332453d4e3ca856110fa278ccb14eb98f1635224fbc76f0ac24cdc1e289f69d43161c6f64df78afa3852524d9db2d7a678a4a2c1e71ab5190e3bd8642926342940c9918c90ff37dc75c43d78dee0f5c32e986a8cbf083432f9832902f1684ae147038ebe1e92321c3390f7d167e2bf8cac8a1f24c47434491a66e54b40f4867c88cb31cc0f38cc887971db43dd424f8d5e1d7c3208781335a2924496892b2856237c46b98650c3e1c1cc2f87a5043e0f2c24b815300ad02e61e786e30f1a17d426a859f083633ec46688cb114a50ac45b846508be21fc491850f0a261c0c24886432f8e25147508817049e02e279ec57f1ca539e62bf8ca2841f1be4107863899f7167c79e4c59926a1fe462c4ca98b0e37ca33ec6d30cf90bd646b87630d5a191c17a8e64986739ec6548cfb186662d473c4f4db17a60ac5004f478d963d1a7a5c57f19513d263a687be9e8f0f143bb98169e830354bda95cc9e7f191cacb4f3d82e26112526c74914993cee3208a489e6b0ed46294f318dfa00b20eac1d51e613ccea82893697a7014417445158faa2f4a1bcc3790a2a244255dc59f1c7d043e0878abb20e606048224f31a2c241c40c392069e5f5e4cced49ab8eb226aa796c57f1cf5325685292c701b23252754c0d31d51337e149829525351a6e34b8cdf09111a4e349869b0e3d369e2bf8da69e533ca473d4f2b8d321a8c2424f298afe3aaa64ad2c723de44c496c8ea92569297602994028c03325496344c78c02131c78743b1b2ae4cac1d844a3803e128a3daca5d0f6a498a793cf07241206e48cf4f25819e5842791c22104564a7a06bc0d7019e4402790c2d531b53c0e203970f151926ae4d583588137098404d4a4d8e821d5c3aa8a4c83df1f040f78c2a899f01f403a84ce9d673c0c7594d319a62484493081ab23813c767908f1d23d206a48954f1d835606bc86a46659e3a3c540d590d68cc7199433180808a6314c493c4f21a1da48c40da91ae9e3f11a438d87152f453c760d78f149e37021c0d782bc94bb1ed452e4f15a25a48cc0d491ea8a3f1b1428f4f11881a2a32484c37d12113c06780819933753c0691981a321dd1ed678087b49e170b34bdb47b5998646c40d391a68f5f1ed43d7875a9e0f06b40d991bc9e0b485c88081af24cd3c0e7818199032a479a781d22f033e46b2780c199032a47aa779c317025534c6ab38d309d634bcc0cf91fc9bff2f346dcc57f17712b3689691eb033a498a529c0fb28d1146628c8a528d9b37ec5668eb10afe369c0f38d568c2b1b3430a4d898ebe5fca69ccd891bfe079c69c4039807236e45bf83811a513bb621f99549dcf0bf4435c86b12853b8e18b88489dbb051c76e4ec781de3b1cbe94edd82a646ea76cc14f02864782763d5372bed297690981ab238527c63a584f08b97172c4f848fb91f6297247bc8f732e9335e03c993094bb546cab48be291f7546c1ba88fa8583126457b41c5858207122edc5db0bae176492f48fb87022e0a2e5c5cb0b9e498242dc85b11f528c652e8a3119ad2ca60a98b289d8305148e04ebd84b60e1ca2345dba5d6176c9304e179b26560c70b4cbfa8c62e1c1c18c88997732fc6368c8103ce32ea3d3c77f2c7e1e9a731c7610f4d28167318be493e3498c2ec92ee90832104502433b8d6a5a7a19cc33b067117364f894e8872f17341cb44bb8982) (ReplayFast.packedGroup 6 0xe5412f821106be0d742688f471ba2170c2e093db1926183c5d04015802a1bbc159800706be5a841c4873d0e9a1d2c3cd879906ba097c1ac869504c21ec49f89555074256fc35c8b070e4252dc33a8067302e0efc1224b3996ea15045b54af798e2319c2a08c6a869f0d3c3c2878b17cd0d3e5ba877f16f10056159800706ba2bdc12f87b127e255541d0839f03e62ce45838b691eea10b456c801501ca19342e182b3000e11cc23d8d5d06b21d343ac85390b81005612f8ebd163e084400a8bc7069d2c1e0ae8125296e0bbc5834b39937e055c6ae993d02692c86a9d8ae8960f35741ac4af7872a1ec257acc5b15ea43dc0d491ba95eb065c0ca90cc949b0acc55847b1b3c60ace15980070faa1ec4c9f86868f633ef4526451b86a6001a274c0f326dd134626885830b0a2bda268d451070632442c38cb685672c1c1d09555000e0d4c1ab82b32d6e5e5c23e82ad09a250f4bf7821489a32c1c1d0800705665e5c072864d2f860e7cc9f835f09a2123c27487b101b6038484c42b396422c1cc9f800706a60d7c159851b15ea581c46887f095eb001c1af83530a364fc4c9f8fd48a374fc47d5960085672c84583839f07424fc4c9f800706aa0d5c1af87d51f5e0acc28d848f1372170cc9f84d109d2123c3d8c45309a23ebc6fd81531a2a161c70f84fd0b81146ebd68df9083a3bb427942b3a7e264fc32687b12c02146c15980d11c8e2b8c57a4b21800e0d4c1ab835f0faa00e4bd4881a960f676c082941b000e0d4c1af805112962982212cdfb12962f2c5e68425179d2bde70d8383192d2bbe55693b7034606d46cb4aad9826353a518c1711709266695a8dcf23dd04ceb62813286f344bc5aa926485670ed40018379056524065e38b46808f011c02191aa90d3032cc9a80c8907b181c5af46b98e4e587439245d5ad2604d22aec157107911c62388df889d3175c24744d1a15e064c8cc446b804207ca233ce171c35119639287270dda19d21f2ccbb18a611921d9d553081a13ca1bcc51b09d10d3e18a8b3a850f2cec5b28b5306f22de2099c775295e545208ac55d1db23b0492c406d8d722e12003c06d0742001a083c0d1002501b6143800700da02f60788bee80db001c5eb827b1f9100e62df97a70b85001e003839f022a2f5a003c11502f201b400380bd00722ac40798395287a07fc0bc846a807304540368007017a041c07980e5072a17042e1817933922da47e781ff07be2c1c55680390389041e08a8007069d02f6003806d133204541b686c310d216fc2e197a7072a676a003c06d00ea01dc03c8999022a05e402889ff024a009c01284dd020e04cc1b696c50eea02f49b481ff042a4ee41e3846701e603941ca83d31a5e58041f2800682cf2d2c5ec89011705001e58f800709320ecc7878bd102cd12666268fa51695119e3e883a50fd63ad408440bd80da01d44cc836d2d8a04cc09284dd004a009c03b89ff00a201e408a81790b12170c2e08fa315de07fc9dc83c7017a03cc0728395042a0aac58f8007192a3ee42ea8af7093102f65778179074a0dbc1c78c47017e122c68380bc82672664bb2836c80db04540bc8fb300da3f0caaa93f10266119c2688395287a19dc235c4c708d5282e2df879b09b2340c409446b9eea3edc5b4446780da1bbc0998fc3122655547d98999022a05e47ba836d072a18cc505943d16d2630423998c3042e2c847478b4d16760ca459c413393325b141b6406d9f6604547e1955527e2244c326806d08ce13441ca85c30b8205e45b484d915de04ca233c1151332170c1b685c10d9e119c23586190fb5119e2e18eaf06d904ce47d8677098d01b608a89991f66170c7e1864d06da1f4448995550b821b0c3788dc711d61c8423984670266588452b839500da1d0c3ed406d86da1b0c38084fd02f22bbc6688217085a3dd45b48b1f1e463a3c0368a3106522cea7e1cfb3022a0d3a7d4c07d13fd26661b4881b1f86045436989991f5203cc1ca8fcc933326643698fc3022a3ea49f8864d072a3f1c7e68fd59bf216ecb0398a29f9b527cb0195db0b7d3ea608a8999069d346e42e8fa893333f0c08a8fb300ee01d44cc81251f96009426e81070b7e256427787771a353f0e1b4881b0b8604541b486d31f86170c20e8fcd022a05e45588913072a38c42398fd3963e29827e7c4c711f53f362e1811506d23ecc40d8fcb8da63f0e256949e9f6704545f78bd782f2678a1f1d37f07c5045608a836d1f663f2a35cc1711781174634386b8822b0da413a82811f862f5c3e98fcb2aaa03ac2e883950c9a244c0e6962f287a0f4c10b881b00ce05e405493f509e6076c1dd81149f970a1c7e1cfc31f933e7c1b64fc386d205540288bd702f209d47e1839129d20094bab96ff15d22982697c79b1a5e25627e3d7a732493f0e5eb8155074a0e2cb7f817902aa2f7e0288b6297af2f7c5eb8fb306d93f067cf82e897bf2f5c1b68f9f050d2f5e1b486cc96c7341c53041fb94ae4eec0fd411590ba00ac27a874502292bbe1ef8aee85832dec0f38b66817b0b045e880bd11ee2d8c5bc8bdf17ce2f5c59b832932593eee2388ec69f732f44160cc4d2a362f8c0f38b82807300e416084989a3707dc68d4fb78c0e546c66e837316bd29866ff85378af216145e140c78f2e14d46638537009e29840634fb589b25c6c4e985369f67)))) (q (q (ReplayFast.packedGroup 6 0x14f4b8b88470022040c22e814f01125ca47844257839e5bda02dc687117e003407a8003076a08cc41988af0fee377420780ef02c2020474f869f0bee1a3c2fc85fb0cde2c6c75a83e304ae048402d80f5039e061441f84231ece117477e425781ea00343a4875500a20d1414e853c846703d475a881a839f003423840f5801a000c1da81cf009a013c24c8687046610a44198f930c920fac54f80f48467073c12b87f70bbe0a9c0018233086e3bd412b81cf0fee003424c868f0d2e0194027869f0092177c244806b099609e439042a78d2e013c34f804909121d543a499bf001a12640258f511e264024a259020846700342fb85f9150229ec31f8a76839f3ad47c984c70d2e1fdc12b85df081e1a3c29684c509661c840e7854d0ac60b5c11986970e921fbc1538003076a17dc2fc902316262fd4a2b8e828a5b000c1da869f0d1e17e42fd852d2caa0f8c29684bf00060ed441984290bbe103c2fb85f90d0e158c45789c904360fac54f896520462c4c7bb8bf5125114b62ef869f081e000c2a68487086e3bd44f697450d35121e0068487316d131e7c98257001a17e42fb866f0d1e1fdcd0c93a7039e679c10d86973246312c3a485df0fde0a9c3aa80030bf61d042a698d907d610dc26385872751131e77788af2ded0fae01f800320163a447f242578fee17e42fd82570a9a655a12bc25700060ed46ee86970d1e0fac7c88f8908621c7c243c00d0bf217dc0f68e031816382a1f5c03f04ae000c0a185c90d2e1a3c38f8003076a3f446ee800d0bee17e4813901503da003400185f70bf210c41f58e031c1622b4605888d090e402212bc00d0fee1a5c2fb868f0bf2686412b43eb8862129a1b0c4b30b8d09e602685f70bfa09e407a4333801a1264027804d00961d243aa85f70bf266fc7008811157a2abc5598ab70c7e174c75f42bf801a682212bc7250cdd050e218901480bb019c02e40f580060ed42fb85f917ea03d209cc78d189d003626387f7001a0594a5b852c801b1fdc34381610aa2095c7de812102721a1c3fb82571f7a0c2c0a185f90bf6131c2a899572dca0034001852d06660fb418782f3076a1a7c347844f0f421d242fb8eeb07d6210438082bf132e681c0c88ee486673e1c0c88ee8857f000c01a880b10f60ccc7e28f9d057d095e3fb868704ae5af466583610c2514b62638003076a1a3ca4b8ddd1035131e2b087f688e319d42388155098d11c623885f70bf214b43378675000e555400183b506ca0e7c5a8452d8cea11c400384c702aa0e8434b87570d1e0e7c1888c510e41131e2388003076a1a7c3478007089e2c0224cc06b00d266ba0a1c1431f02051479c41438286053c7a144839556161443f4471800e0bcc33a80ad0d321a8c3e9839507420e7c4ae8f791fea3f5c7f389e11eaa244c58485c301ca03cc2968482815b001c33a80ad0ef611c4468879b0aba1264183959c89330e54a1e80070b760d9c3bd8fab141511c60568675072a5e9c46840ad8cea0e841ca800706b60d9c05688d1287a126407293f12aaa2fbc23889010cee5c740bc84c71ba1014e0298cd0893319d41ca88d1287a0e7c1d0800705e64fc4aaa831b07a6183cadf8af702aa0574a5b849912031bbc35c4499842e19dc58f8b8b12022ce464a8499183237c418e949295ef0c6c003877b2c0a628a480cdfb15ee2404a3f4af797be37eca3f8bc715ee32940948c1897bf47ec89e81b525e12f5e56c970c974342949468267258d2e2e91f91fb25e24b844f092ce96cb5d7432d896096c7577c5584b55aca22ac25a9ce6732112c1eadd8e888ceb02b4583971d0c1e001c33a83672ca22d8a583c60f33c52c1660c83171f612c061b3881a949b0df41bb8d2891a3001c3d8c35b06ce1b3228dc51b2ab2546a350c6c10d8a57acb68872684a7335c129467585d2183ecca80068a37546cc8c8b8289a3007c09e447188e60d8a159c10533b502b61b28006802b3de40c28f94800f001c1af80ad053a0054b8e86a10eae001c15984d106b10ace1a999432f2a11c4bc9429d86ba001a056c0ad06be001a0d1cf231601066678281a3033243c2056c007053a0e241ae82b3002a1f54ad4860f0cea146c05683a10832007c09282e88a37001c00a835d053a0e2415987b102aa03ac326851a8f630e94c789363003e5ca417446758dde1b1476399a70e49183eae080b3306e11c6c7883a4884b1d345c5429d800e1f5400a835d056658bc2e18fbb053a192c21285c10a5a3f4a212c0070faa0054b1782b309a10a7600387d5002a0d74159962f1ec6170c7dd829d08e210742c4844709a210940aa93f12aaa03acbb1851ba7ea0be2212c2e900a213ac292842489a30e545ef82e888e31b1437899a711d50ace003801505660d74bca42b3802a001c28d87b931e2301a122c7b929ee252a00ac015000e0d7c5304015802a014415987b117de0394108c395163d0056526800706be0e841cf8395048a4fc400a821108e22342108c2b31eea5554003825f2b52084400a93f1287a19dc58287f10f3656fc2684245800e0d74526955505660e5412f81f3073e0e8400a8f75085a2da4122825b06b20bbcaa38dab1daa061c8da8e5b17ee4872122c2b3072a0e845b48245085913465b48b1f1b563b5407295bd08e611ec0c387bd0c9a114c8da923f1dc648ea122d555000e) (q (ReplayFast.packedGroup 6 0x33fc24c8e84887f004c626951b087e2efc6d68c3719fe6454742443f93da167c21f857d183d167e2be8d8e887f1f3412588ef110215f46ef8e0312e233aa1f5c52926ee26a217dc15d02ae3e320fcc4a905f61074254843f089219d4a6a873530961aac2cf81f90b123b242bf8cab195a328c3b286db0f125a7a0fcc41d095210fc22486750b3e311471883eb29aa537426481cb018610e4010857f06b60e841ca8cb317da120c0fc8ba08ceb16e4cad9665054a4caa2cfc4a9087e11241e083b5188a1cd41f594d5191232f46588cc5169e167c66685d1871229422cfc9ef0db616a42978cc90ac2278c2f88c73211e070433a8ca689935354254841d09921214be0937f0d321a7445f982e8ab31cfc3a884f4887f156434686990d3a12a4c1783c1077617442da85890dae5bfc73f96c50e6a535421f85f10382167c5a78cb1199a329c639867582de4cea2e8c4a90992179c2ddc54d0d3d167e2cf857f18662d146598c590b751566b7f8e7f2d8a0fac20e85590cea10e22acd6ff30825b141f585590bc203ac0e493632a6e007c21c87d50ba20d6c0924559a9aa1cd4b6296ff3082162425485f1087f14fc2b085590afe10fa2acccbd198a3324ae18ccc887f32ac6568caf2b8632ca21cc43918f90faea6a84a9083a114c21f855904961cd4b628cbd19622d3c66286812cc616e473f8cc932b65bfc1e48449076a572c46d88d9099a0fac98c88f519811a061a18cb1169e331466681730db632fca5288870d021e1c64f4735883a1cd42264559887e0d0c254841d2d8a32c45a78bf302e638c40bc96ff1cfe333465f85588e6b107436286f1282e4e9cb4e80ed2f22158c0e499848ab30e3c91b443f8afe15646598b4529aa32ac3b286b50e6a32b4378841d089a5bfcc208589087d1cd636d87348ab3535465584a9083a598c73f8caf2dfe112422683b51aa232b221fc57f196666f45a244398afe32220cbc19722ce42e40d89150832f10e485f819722b110e60d2819b216d035621f84390cbd02ee06a8457017515562aa855912f9289e0bc924114173fdcb674a079aba0aba298c5312481273e4e780168f6b16845ac45d38f6a174a42dc7b510b62ec2484c5a30b5a38ca42dc5af0b422efa3dac5a90b5e394a231d2f324ce06848f7434590b6118c4848b8881af1ed41a280d6898f38ac2638e2b00e616842d48b9c890f2e7c5d489231779120e2418383090d27f635e86bb182d27de3c295a0812b025432f419fa0c2067c82549ed82de2b1a4f0c16f1461273ea7f8ada898f01cc26349cda9ee38d24dac10b293a53d4a6c4989870235224b2c5a90b4b16945d2471182de05c45c3400380061c424acc003145107ee00181fa815b000c056494980063c0a3d4c0030f51226e001889a928b000c7b849298006538228ac0030a2924860018f1e8613000c184426f800609ba13fc00304fd244e0018ec6920f000cc5748e380063c6216ec00305b9234600198389183000c54d48bf800634f2138c00304e122be0018e4090ff000c54c4847800630ea318c0030c61210600189fc82b3000c0ac428380060a0a20ac003082920fe001892086c7000c1b1483380062562408c00326591fde00199a68f6f000cca047af800627323c0c00327b11d6e00193fa8eaf000cbd74755800662123a4c0032b211d0600197f68553000c15447398006238a397c0032e491cae001972e8e3f000cace470f800658c2354c0032c5d1a7e00187b68d37000cb194697800657da347c003228d042600181088d0f000c7f0467580064f02332c0031181197e00186a88c93000c3ad460f80061f54a534423884631322fec6c52d4917ee59083588bf30ca45bb453d865e0d621fec3fd0a7917de00185b50f2e423c01e815918be14e22e9ce950b4639ca2e7c7350e561cbcc5645bb87025a9a2aec16f02da36c20a1c739028514f673b85a31d3514b65da85a11785131e70e85af173d12661bd826289134fa44a54169824605a2243c38118d1120e5b6837f1689108e4a28e9487d71e041f5440fab0a29fa100c00302be543c3d741c784021882073d34f0006039c0e343fd8b52309a1f5c6d931750f8e3ee8dd281af1ed406b8f271986469a1a2c1a71e4d0cce19983450366069c0dd90dc868b0ccc7809213035e43f2199c333068a30d490443458336069487343339e02498a197c7451e910c7eba2830502765bac09e419986de066216bc3fd14850afe2548dc285771b4c4fb42a782d61992151c9ad1311053e03f814e843f087c15d429d81563f2a145c3250545035e0cd8f06813b027406b4011828a004213cc6f90cbd095ea698906846713f4c0241d38a0a0a2a0e7c1d3063d053e03489b482871e34c0a40f581aa252202dc6cb139d00fe1b9870e80230884197400d8ede2b3a001c7f7001a00440b28003296d0036006803f144d003675a803f000600342fb85f90906409a01fc0030fee004415f864c800700fc0088003076a37742f287f6807f004400186970d1e1fdc2f2803f0e3e050c243403f801a17e42fb866f002217942098a068023004400680f508e20cca008cf9300060ed41198ddd106603bc3fb840f01ea003402d868702c23a7c4578081043600442e78256802313f401f8003076a20cc214800d0e921a7c3aa868f0bf217ec5558b1b039e061412b83e31ece) (ReplayFast.packedGroup 6 0x45fc0c9909900f61eb496885e70e124b2c2a6952483bf076c052912100164b240be92cd0b9213ac27392cf0bce1bac84c843501ea4b2ca92852b1145076e0be92cd014a102c890800b2592010c2e4845303b645fc27592cf0dd624340a383fb213200bc21a80f530624b2c10d84010bdd076e0be92cd014a002c96481271fae064c84c975b00f610f422287ad090a674c2f3869d08020eac2dd41d38d52024484c8773032645fa052c0910ee645fc7eb81d2801702948bf8fd70016074e354844a8017049c0be92cd014a45fc0a081db03a60fd401a80430b92102c2509831115a22ac10d8821111a3a241dc83b705e617fc0f0800b2512587c0fb9099004a56da0edc4532f2e448422c92d10326426403d87ac814b05f496681d3076a010c2e4815d020a64fc3bd81db25a21784bcd92cf2a321bac0bc97ef09b6051ca0d90992242102c07a92cb014a114c1f496910b8d02961fa8035094260c445688ab0436223440783b9014a17fc0ef826503ea4a220edc17d259a074c1fa85c90f56448420581b708b25cfa0e9c4290866074a0bec5c90bc6179496892cf028e14140be92c907ee2074201917f244a233ca34800f112610a421b81d3aeb642620bec17d22fe06249128899089505f622e83ab0bc6049c0be890b2ee61e749fb417d81e605740939121010e1174079815d1856086c1d5804f0bca4b3c2f192d11fae0414c9f8899213200bc06781d307fe4b4cb1397411e2211b43ab802b136e076c1ab817c91331104bad445d8bc64b442f292cf0a0a051c2e492cb07e220748bf88cf11d21eac89094690a8a11740078899117923a62f192d10b92179496792cb07e220748bf88cf024e14d4282922511b315bc5d448cf836e06b489092252d6e5e5c0608772903b14147eb8a53036e064c40e48c78fc223060c5909891472304c9f482788a2495a40ec22d213111460e08f61030a064491284512131152e3549098865759448bf422d8d52448203dc1632586055c8ee8165259e05748bf807b01d6448411692cd0bc64b440db850511b2241417b882b2512207c235422d80f617240ab91dd02ca4b3c0ae917f02c604fc075912108160fec19592cb15be141c1168d3b2eb610a407a432ba59e45fc1fd840b00624b0c8ee800510264a24235881d1046209c45188292822231c214854b2bba0cac69d8ff888d73a241799367050211aa451c3fb2586208c413889d2822231c25381a3045e152c38092d30f42251a409c0fb2bea0bdcc9d47ad8dd645fc01880eb081600140e685e1259e0fec1cf92c329460e549448ad91be20bdc5084087a24247740e692251a7603fc043839f072a4b0c6f892c71de620c4417887b10321eb42f185e1259a4b3c205972307f65f2cafa92cb25a65d0494447ada3ba48946f895f125a11e96899913b07ea233a397c3f708050d2e585834a8e0f1fbc26342058752081237cc939126e237c46b870732fe1e922fec2530b7252cc2f585e70e96581c0ae84af024a009c09941d78dee4f6c32f93d503ad17be0e581c90101090e38e85f0847f155c3cb824311d21d0c76587c3047e1c9c26184c507a108fe2ab82430f8608fc3cb88e90e863b2c19f89c30df111362d481bc848727ec3cb855704de15ac3b7996309b209fc3e085f7048509fe26c876f0f2e155c100881284df2a7c2268a9b097a15ac13787970f5a09fc2fe85c70bdd17f62fe89ac84ff1b1420e86f111d61cbc13f96c28bfb2a6c54f826f0f2e1eb425e94170b8e179a137c26f0ac21364557426f8d8a12f42fe85610bce24742b58ab304de228a559c4bd0ac2179c54f85c6955f2a6c2b5876f32c6080427a46118096341a226c4bd089a399c3088aab8f260e4c8bb4611897a15842f386c5293e2aac30885c6955715844d69984953f1e4c37791770726648a54dd8ed097a158437c4a998ac217c245dc24911751be67cb87c28c8b1bfc37c938c863b06d418e86452d8d2a063bd855302463dfa53fd1170632436a243c57f090d29de5a3868b1791290e5e58577177d22d6aca88b49463556c75d4a29825227da4bec5630abe25f20dfc0b7037d25c63878f4e91eb15fc5b648ef8aae004a46ccb07120922fe02591b6910f142c27f91fa8a034c0428091f490b71c3c09e483b86fa2afa40bc79721191ac635898568ae31b8c2fa841b0f9e1af41258e2d0ae2599a3c6c6d91e751e0e5c684fb1bc600dc1af8de11b0a34d41b98369295e5d941b38c151bb6377c5768ce08e7f07f439ac2b71e611b5eade85f08d033af4c5884690eb5032e171824b332d0256a9d8095019519d63cb876f09b219222cfc64111d91266126878d040666ca21fc85b0ba62f8a129c7750fb61b44b6294af2eca15842a6853f06be0d9c21f84990b3e094c5c78d87182e37a46f78ce31be60dec57642538a7e15342b094af2d8a1dd43ed86d106be0d9cbb2843f093205e4129859f0cea3d6c34046758a7e15342b094af2d8a1dd43ed86d106be0d9cbb2843f093205e4129859f0cea028c340d06933c606242f2883b209119d65978c0f1872292c1bd97e68b3f167c2be8b7b1b1636546c885a92b85094ebe98dbf1eba02ccae082528b3f15f42cf8cf3172e2e3440b8b928b3f1f346778de51c32382417184d50f0639ba24cc4990b3e19d42be8b948ceb33cc6fb44999d2a2efc6d68ded186e))) (q (ReplayFast.packedGroup 6 0x44cc275913c808b007403482f3008a443c0f9828100d20bcc00e8045221e07cc008804d009629fc88b822121b605140279137000a40ec017805d21862fe4417827700160364422880907da45043059132808b0bcc02240118022019400c806121860bdc8879367032640ea030c01100bb0bcc02e40118096436c02791370a1a44fc283913d09fa013453f911704420514033806b000a2504030913b07de020c43c882300221e842b685e11d1244048618c9b09d6201444787a48107013c89b913b07de01340258a7f1282436c286913f0a0e44f488b8221028a001439b9411220217845178495093e126c5118a39152e287a030c04d009629fc86d804f226e143489f8507227a13f488b80670bbe394451787a1002221d440f888f1d12430c275913307da0ea42c183b6808b019c00d894c806b58a43788afe8067594486d815d01d607342e480332eb25e5400c801f011e43c409282f300c244ec041913d006a051c1fd84e707821cc410d8335224e50343d19141151a090411e911714fe002c2058045221d020e019979521e2057407581cd2ca2436c2f0854d227e021c0d688d8806b03ac0e68447305e1dec86d85c9227a179c2789519028e1d2c28185c7006a192a030c5c90bca178c220913d227e1cbc8994033aca2436c0ae80eb039a17240548033227617942f1976d227a44fc89983f708061bac87840338152057407581cd0852594486d848b006644cc647997b083e018489e85e10a9a5d2489f913714763272030c15d01d6073424580330dd643c4c17913307ea36d478b965121b6172429f840300c213c43a583651289018613d877b0ede1cf4b2890db072a0e7c1ae9131163e0ac43f89127069e0c5c143403382ba03ac0e684291e2e594486d85c9000a13ac27783c1227a051c1fd8365327e0494067868721e203e4b9c808300c202142a2821b163e002c45e88c300ae0e64414889d0066449c09782d7221e29fc5019140806b534c2148453227a44ec1fd80eb000a44cc647997b006a0e84010840b3062086c05381f5221d021eb2890db09fa03ac89f85050a1a1bac89e913721e2179427581ad227644cc043856f08625d2415f8b8e819f3c5cb2890db09fa03ac0ae8687024a1d2c013801b003e5d6405780cf227e1324282850d227a5d2489b40cf88521b4c2e484fd01d63c5c00285e10bc644f4278913b028e141c1e083fb226e020416883e10d3e086c205845304e660c4019910e814f086c1148961228102161fd848b1a66102c81d876b21e25944030d0db01060e6c3b58b1e8017114492b806123ba002c053922503560212053c45124ae3f5c05381d32241029e005845124ae01848ee81b5010b0e54963400b88a2495c03091dd014e4b3c0a38043001602148bf815d02aa2fbca5b9099019a0394966802f22420fec1cf839525864b1c6f880cf327e0494912802701f23c940958f8b08a62b7c41792d32dda068c1d140cf85e60c3c5eb408588a2495c03091dd01f600c40059555014e4b3c1cf839525864b1c6f88f8b1de6257c9698831105620bc43d881f05be4a24096807508d6114492b839f072a01846f891dd01f64b0c9638ef3106221ec16f9289022e42640be92cd010a44840e8842c810b114492b806123ba03ec96192c71de620bc40c8085019e0c74472929f051257920e8c45124ae002c1cf8061072a37c49f880a7259e47747eb83632f8611bc96885350a0a2daa0bec45124ae0e7c03083951be24b0c8ee80fb258e3bcc418887b05be4a2441788191112029c9678f8b25a600c40a3804307f6036ca0881a303a205f48908187244a5adc144955d070905f6042972311ca4b2c1448f98825b2064228925700164fc4aaa806123ba029c9678147008652dc0e69719259a0334072909907f64484a0880852e4623940d192cb051207447cc40a7814e11441cf9256814f114492b800b27e204b4053845124ae059403083951be2257c040976301e64264966843516ce1614b628b76825b114492b800b2aa9029e228925702ca002c05394b72599029e245845124ae059400581cd01d6426421a81931722029c8bf410b89ca192205dc3070c910296ba78ef280f711cc1b1406182ae002c0e6965100b203ac216405f99ea16bc682400b801647741958189244a3c6c00591dd00b3042caa3400b904e05f49668fd70016102c3de854a801717240be800b00b24b3c2f380a522fe017c96683fb028e489407f81271fae51a469d8061086a152a030ce1f08a6231a02fd2cd244a230428392cb09fa0574912812701d65dc4890840b1a76017c2148431016601ec964405f8a0e4b2c28484fd07f6051c0ae80431e82114ca9292c900be258496983f925120184117822325864a7c1868d7a80c3010c0a383f9006a0fecbe3806128c222b444587a3094e212c1dc408780460ebc711405f80fe086c1f083a716290166052917f02ba002c912817d259a17242f092d10316426407580bb2596017c02c84fd010e04b4ba24087824e021a096c405270602242758e2280bf4b347eb8459045901660d680ff0b66234c46a882d113a2064096805f00b25c84250912108525d1205dc1ad01fe0fbc22a850d0b66234c46a882d113a02ec096912100b25dbcba240a58016323203dcc2b0caa07ba005c17d259a049c00592c9014a448420581db03be) (q (ReplayFast.packedGroup 6 0x39f449c88772b2e0d6c50940fb9482264c4e0806500324d8c4f7804d0092012c587832b12662a8ca0b8a85014640d482881a9121a417201cc03900360064bb28a6313de084c4e082d502ea264c0b680fb071e671c3778b0f1e42290431d98c681f70134024804b01f5084ebb2803913de08a4032801904ca4d8c531824d003601240258175132605b41bb83491106213c9cd8247150a505c55180b7053240bc8738267072a437c86e830f042642da123c065003209949b1804d0092028c135902f05224172114c26506d900e6033806500360064034822904a24d8c0ba82470072298c50d803706ce297c092834113f20ca47ba4247938a27044cf8037058d00e600d801902ea019412893630452019c00e806900722c9419a803706ce05b40928a1703e60d0423c80a3068900e6027824700721e8401b89b1065a264c5788b0f0f161674aec403980ce019416b8247039a0124166804d0de60abc353801b003205d41b7804f009611c41dc8305268e0eac01c83671316256c2cc8d12848f0124166804d0de60abc34a824727420ee2123c2cd0092013437982af0d2a4e9c12382d706de00dc1838aa283cb1b6c0f243dd809e013402591d7256e141c95d43c18d5a64421dcca4114c6079c58e42878092012c14343b7809e012c1d7d30d2ef64c0a1d5c04900960c144b443a9910e1402163c9a303ce26f2128c251058e1bcc9a543a780ca01ac54386cf09950e8e12985ea863f0e3418f436386c6264c1cdc9730af6259a1b1d9c707360d8c5878aa315820cac74e4363b38e15ec53d84fb134e29a41b189d10d7a22ea1cdcadd15a226bc5488a6f13fa28ac4ee87c904921ffa1c2c06500d61adca4b967b150e132a1a7c04f009a0d3a1b1c78312ce04a450f434f8c9e18da1a2d6c515110cae19589ee866b019c032806900d62652196ca3d006e2902195cb0f0406290218fc89f093a1d5218ec5b915710c36976845725d10c1e02789b1161e17d4137823f150a2b04437893927490b7e3798a0685af013402483dc85a3261ca0b8966850f0c144b742778092012c4868b1e84e7153445f422f921a08b6024861084531bbcce3804900d20b341c594ea84472d5400b4221ac0e554427985330eee1f0210fc78f14890446088897502e9082e2d885a71d35066e933923703364bca0fad96517c107be5df8bc10c8e2eea0add59b08264f6c11b879d0dee619c26c98ff02b602040f78481017e22420f7c4d931fe056cacd81ef0f3a1bdcc33841327b608dc04084b713b656646fe8777019d07be37b959b27b608dc26c98ff02b61ecc0f789db1bfa033a0f7c47f0d461eda0f6c6cb303507869d88d1f0a764e820efca490be1076e29a8cc709b2641ca8c41d399ca35fc31140f181ca03c425b86f100ee01e435c83df146d074637f8a1c8347594429a41418eea52e4a57817f279a068cb28877504a654641da81170b6e59c42da858902821df43ce866f06be074c713836906ce3e7c0ef81db03a1077e0ef81e11b663fdc7458d0510a230f20f0c52f0a1d077e6d78e9917824d2461c41db8afa07b20e9c7752ce2108c4f6836706d21dd4b3888fb1eba48dc1ca99e283a342cc0c59242834759ec3ba82532a3213643e885f6832f0f8c1a24181a4ce11dc91b417f8fa200dc056417d8bae3aca062c0e517dd025604a88470189050626c8f9a825f14542a3412d8fa21b0c3d7412b860a59440cb408786ce021a07dcc99162d021e1af800700ba05e455296c5298a299c5268087072a48da07cd5472b7e1e6c387408780ba5b140bc80070eea1f440438017019e03e418f8b6281f354c41528f7e819f25c4291955a810f001c02e81792ca2005a02ec08700ba11c2043c0391bfd0216c0e8f4680730d7c01b8dfb0072021c5e7403980720da41af96c516622dfc5b794c5172205fc5a34039810a2f3c5e5809d16fe00e45a39359014f11c4a62409d8dde5aec04cd6af011f0d6c0034039810a2f3c5b78289007218ec04782b7072650f453b408f810a2f3c5e586ef0c6664bc5754039979602145e78b6f00724a04441942b06e20d0c22d8bc9287a0e4cc53820b06ce37fa01ccbcb010a2f3c37786c705aa1c845b7863b06ba2dfc01c87ef26aa2d1c2389281273a220cc758bc8807302145e78bcb06d22f345bf879917921bbc36382d50e4218ec5b78039154a631c5a3408580ba37ec0428087944a2dfa042cdb906be2f32030c7d714c1017601b8dfe80732ee4166838b298a632401c40458d0a5ac2019c5890c1e2992008c76f0aca28cc279978901325e82007c73d13e100060009127073e44040269117001e0004893804b21b6006cb9490c30282019c035806900ca686c13d800b04ca087c0c0913121e20d4c52c400f801e440481d8067003600cc0928010806740ec00791010002449c1858011831a430a007c001073e449a000c0450002430c02590db0022013453f8bf9028a445c110832c80030184008804d009629fc88b822121b60514027913700ca006400280af00ba10a40428831112a04bc000800f10160edc019913322025db464d4085808a01340258a7f222e088486d81452e150186022804d009629fc88b822121b6013c89b8005207600bc02e806132d20364041c3a1001501860178045009a012c53f91170442436c0a28005013a5c3202ec3ed07e2) (ReplayFast.packedGroup 6 0x68c49c893710ee235c26c87752a660766a578c808347068c13f877f32ce31f20d1cc7903b2068c4218d8c8347076463c8c8507f232249e6825318fa16d436d827f0efe2cf42d487df127250acc7183c90345076664281d918fe09fc1ff89391df231f21ffc3f919121dd426c827f0c8231fc27e88772856237cc7196592e2e31dcae58c8101a2536a0eccc7f18f209fc64283f919121f4427e8d8d19061e7437b83df27b618ec63e82371df224e446f965909b21dd463b86492d26107428881d902fe61ea1fcc57f18f90fd663f83ed8af231f21f4c57d18ed09fe64383e9006e322413f8c7903f2594a13fc037191209fc6458561071e0fb46428c61167a316448a43ed850e0a542f843e9990e0fb463f427f87ea31dc13f8c7918fa598c63f96c507d10fd613f8c7918fa598c2ba8c7e84ff31f41f68c7f04fe59bc59e8c7b2b1e18ec32b88ed1b1909fe1f68c7f08a61f4c64288ef2b1e27d41fa84d90b6e09fcc3a953127190fd61f68c7f2b1e18ec63e8c7b07ea31dc59e88ed06c636321facc7d006e15ec64443ed98fa00dc1f4c57719110f8655681bb13510f7613a869687b701449fb43d185c662b21dec3db154e045c09543b9a8322b0a162c6ff05890ede1298cec875734440f043a78b92670474a858b1ce50e8e998954c8737191c504415b87be056a1ccc359074235721c2c48b262e3da42f34377b1de28321b1c5610f2a21f413b9962869f1e5c088c03d09b21dbc84782010cfd00060008110802300040084349800225f21a2c00109210d0600085ee825b000409643398002155219ac0010c850cc60008330865b000468d432b8002197218fc0010ab50c7600084b88577000415d430d800226aa183c0010cc50b5e00085cc85a3000456942c780020ce2157c00109750a8e00089168533000425a429580020a8a143c001135909de00089e284e70004420426b800219f2133c001129d0996000976284a300043ec424f8002275a02dc00100b5091e0008728845f00041de422d800227220d4c00113850506000971881f700044d940f58002504a040c001134901ae00084de80d300044ce40678002266a032c001131d01860008982809f00044bb404b80022172024c001270d00ae000802a80730004040401b80020f4200cd49b08e24fba000c049009e00e4000848101ea25a4000803904590006000817f01ea264c07a80610003006401c80f50002019c032806900d6006c4c3893f12de2654ce3831d12fe25cc4b480b912c606a41af89928037162400c803901ea00040278049130e25bc36d8789003625a44b987df0afa24e44b388771c2260bc54a94d5076a25fc4bd96430eca1da44c9836712b5006e00c87dd08a6171a00cc04f0036006402580fb0a6a08bc0bb814081f715341234039845e03ec0bf800101f600e407a88bf01a2261a07dc22f01f60e8c01c822f00020194027804b00d6177c2da86192972132a07dc0390bc6179445f4039845e03d40008987048e00e42f194af070a0d9c1b4897b1316256c4af97eb12a100e61178067003603ec07a806700d201940358039132a25bc4b985a10032006c0bb824733b62a9c7df84a90b8d091e07a8246807303d44b9822f000200e41d393a0807303d44b78039049e3b34238424f8b12671c07a897f0002261c117848b00ca01ac2dc84cb12d259ec20d81f11315091e02e857912e500e648683950071084e36e824e8073019c032801b0032084c092822f06d200e2109c365042508be07a81a91325084e032801926c6678a07dc367024903d61178019003605dc024804b042100760da91b08003091c000826f003a161c2bf8a6e800300041ca82128003091c2e48213003a013c024804b04a209942f085e304ce03ec4b7800107ba0a5407a40fb84ce091c10982650bc6178407d8383048e172400e804f0092012c00080f5a5e24bb48f792e90b0e03d2133c21301f6094416b81c10092012c4ab89d9163e05ac49d89ca84cb03ec128821305ae091c0278049291e21341338eb713aa09944ec426781f6094402782470092523c426821312de25a4132c3b72dae28ea07dc0fb003a15fc570425180ca084c03382d7048e03ec027801b00320124025806900d6000412885b50bc605dc58f895712d226544af837f0619094613982478426019c03281cc84272434109422d809e012451d4229834243e2109c22d035200720b8c7970aa21dc207dc06700ca012402580fb02e207344868d0682e303ec030801c81f703ecce3804f003600642db85b902ee084c114897f12de25a44b18973079e05c491d42298032006c0bb80490096341cce380fb0dde01a403585e30bc209dc3f583930732658435c42138032006c07d81770b7216dc377801d0fae0194025831f035259fc1c4835d0e9a17ec1ac936306c6178cb1241a98afe25ca07dd6af035203ec02493ef0dde007400d8019009605d4182839332460e6a0d4c39527dd03ee0338065039a672c45f97d7338e1c040278049009603ec182828700ba25fc4c585411aea25a4168857512e503ee00d80192d5e05d2026c6ef0cbd00e69b18ab0803b00e41af803906ba012401c8ebd13de0134025801d338e5a841c4832b14821e6c560883b13250076592804900723af44f7899307061ba44e0804f009a007407d8637069e372c31d8b031582))))) (q (q (q (ReplayFast.packedGroup 6 0x33f4c548da88013028c0bc800905de41a2004c77f0db600249df41cf86de0dec1f18da919b6073c735445f86be00dc2be8367295e07846d78c391d0e098c1bd8bc08267178c003402786ce049401384dd0265114648980b301d617c2064c0c90de21a3a148d2b1258a0a4489642af806e0abc40d876f0ac2296a157c0650dde1b1439284c1325e19ac00d87930cda441c1574065955601920b1c16308a1037e2ee80de82ff16dc0bf405f8fba017a008c079002111760a2881288b30df424c445792ba241a22ac7631e1903e63e980f885f7059417d41c78f1e071a0a7c077029d0fd63ea83f4863f178c274415b82b65a1217ac89705e90b7618f851684e70b744684243809e09ca032c2db05b2019406dc5650ace00e2032c3a1073a1f0c38e85250e321c4c16d82d900ca0e4c2b582cd0fee01740ea80db33b5019603282430f85111e362844688a30594caf4315a5c60c5495e444b95aa4bca21ecb05133109461be837304fd03ee12880fa88734b6497887a325e906c60d8913081f703ec2f3406d80da27840b68dae886f15a433387c288670f149fc86cb2d7e08b2195c279065601943e1442d826a04ec270810d1065107e1b38fa0834315740d044178a9a076a177c9ed2bc636b2175d8e114f908e62098a8c84432f0cb388bbe83431c445e1419d81ca05741ad8125003e0bbcad380c2832b05bc0b683811a4d05462bf8ba881bf054406f8e1e831b013cc374187ac5213c2006c567001905d620884ad007104fe3658777078a5afca60841d089e505458d80ef26c61044d0d80210cee159cc36812309e504ae26c8220806b03bc2048441006a58a42ac8810821f090407a40db81b6499c03d965101b6043c02e813f033a05d44ae812b020a061c3cb835b2d7a04947c280752e0e56dc81c418780ba2574554812a82eb04143098175012240e209fc6eb20a904ae095813f0342069482a86a9219d04fe56686a9214504ae93191bd20e606dc35490f8821f036c0c8926681b701ec05ed995327d01ee02e812b085a1e8403d810f01b6469c021813f082e05545f780bd20c2033407980e5244600bc54981871e3a051c1fd818d09fa1e5c2a487a904560cdc913418d80ba10b409f8aa9082d061e2a885c10f26238a09fc0db085a0174095813f0d52102c1758aa8827f01ec8ab819320c1036e216810f00ba04ac06d410f80f6043cb2883b8821f0174904812b15d21aa40c8906080f7017403d8433021e594493381950306415203dc433085a0174095807b01b7055c3b787b680f74fc43d0805d025606340728bef039a634c326841f027e38e403d8b27086e010c06d90452136428401883fb0742424c11580e1087208e206dc043005e061c06d918923020e841fd917b295608ac21cc1290a9110de8a5818720a910ce219805d02561aa4aaa93f10282055c58f443380ba04ac35483b92ca20554574442d88e2017420b842d08660cccaaa93f102ae050471c9237036242f40c3903882571f54095443380ba105c219810f086b55549f881572eee551a219c6a90faa2a947b2442d881610b420f8fef0d5238e2216cf650d522da220fc1ad22963d140c386a920a9105eb2880d717de0394205cf15080b10140d881ad219d101687381b7234d0bae33f847082b31dbc0ac908e83ab07541c0837d1971075663583831ad1063658f805c82572a847b240ad880a11c4b4b84051bf602b402e879b0fa611c4aa59401054a0e241ca83912a62105c095871f15020bac09a80168257101423880ad051201740c6811710d204aa0c6c405010e0db402e8aa108e254c4056828903aa0634b7f8ab0831b017405b812b21ba06342058281205d105e71f8e3d1a8664a46cc440b816e43bc86f85a72f610756144805d15ca075405b96ff21c910163cd87d3022102b62058405015a1e6ccb68f2c88173d2c202c671196e00dc04340ad8f3602b42028417010e32dc6db808f2a89101620580ad0f3613647a59545000e1ce46d340ad8f36101420b8087196e55143e980ac882f00dc9ac8cb6880b10146fd840ba6b23d2a202c05d0ebe15fccd68d57124a1334aa64303ad1a22c20a1c303025216b41e7814288071b2c1f64401a0ae40ec0ce907c87f30fe442d43ff8b12132426343f9aab65944b0343f589ba0bbc32443ed883a20fa02fc3ed00be2d6a1f6c5a90f6909f61f6827d1cf50fb62c785a900b90fa627a87fb09e501be9ac806e849f093c25b80bf059e4e14503406f80de0fe21dbd30f23fe1414988406f80de52bc1c59355298a0da41b3943d31961d2c0038d8d076e045c1f4857d181e36a428c88a919b50fa631f86411b7501be0378d9d298a16e41f6406f87d234b43c883ff1b8a2e146d7812907ea13542d1841711da0f3c371863b0a2622e4452845f00de122c5168c4c87ff1f5c1fcc57d0b0e36c21fad5131b190fb66d785751bf50fa63388da107d215e46d143e9a98e15f46d0427f87ea076621c8367034731541f68c7d034631e40fc83e8834731f459e8589034631ec13f84530836171c0b796b1119a232ca15947707f236342bf999d03b232221fcc1a318f609fca1e836f145231821f6c1a318f60fb463e85a316790fb659e995d18f9068e0d18c8b07da31fc63e879b296631e459e85a70b6e65720d1c1a307f25d9464441a384fe32143bf83f91912) (q (ReplayFast.packedGroup 6 0x2d5c6718ccf0eea073c01f8782839f16dc14f416d823a01b43b085f305c60da41b885b70f0605b419481cf2fb221941b986471729073e595803f182d05b6600951b16ce05b40e74371aa6253141b8411d8bfe01b401b80072a62531408e836906e1047608e8ccf16ae315c674816d318d0dc61b88c012a360e6c631437187fa0dcc1b88b3e87fb0ca417197d9183e3074bf08bea83c35d9403696c51c2a0d9c6778b9b02da073c1b48c22839f0b8c79f824b30a501b6b62806c82ff05fc493406d806e0d7c1b394af03c200241fe806d1b2238145cb88510326073a1fec03706d2002461043eb9c0e37ba154c6f305510fa6183817527f10eb61d683e91ad90eb61d683eb1ac10eb65b883ad1ae60ff41c5839318da002c15c8a4b080a0da46b84405875a35cc1fe838b18da0e4c00582b914960e2469586af313a0d9466943fd9ab20eb46b988ff287a29446a68d6b1a8a23b431d86412b1e35ba1d6c3ad1a562dc46798d58875b0eb41af8d7087d715e46ac43e9aeca35c41d6c57f1ab103263ea846901d21d6c064436186c21702147ccdf22260a3c88e428daf860244146853484c3098401541998d52341a0c0c19903010eaeb2882e886a30d4400496c5172d0d462bf8be486935944aa8433380921f0a158c701099d029618b80a48553097442382a905610b660c5818920910b5620281b9037606cc8624267813e10f459d40e38556038c15641a9a67a2eb4626412d89e6136cb68410b89da042a08ec3ab1ef5024e199805c809b019408e83ad059a0b6c0d4804d01864d3c010801f01262834096881a809b06a416b804d023a0b6416d83a105aa05844e9826709020d2c294999507d50b5602683e883530d2408e404d85b60b54a9b983726c61084362804d05b204740d497b900ca0e841a883ad869211c21a8c9e5154e63a41a5404d8fa601320d4c16104ce609a08ec2d9074201941a884710be206a416a871b097a5f4c38a83e9075a04741ad845733c50fa61d099da875b0b641d0806506a211c42f881a9023e5d9438a82d5097a5f4c38d836d0faa1994cf1435180ca0e842f582d7059a0b5416d87b11d7617ac02e89cf00a23834532834b141a04aa16bc39327dd0b1ebdb86c8852b01941d2426f84de38cc2c58e2484df164c2c68e5284cb0ff42968be882d35cb43df415f84ca13cc2f285e104de057c1ca8bab1c421fcc279854d02d23ca414a87e882d33ca41e5857f07f9057e27985e50a9a17841378e2102be05e41ae816882bf11240af8a9c82d3099427985e50a9a17841378e2102d20a54ae0815f95c61e0c3f4815f0b4616b46f994b31b910a5615f982f0e0d0996279826f02ca55549f894b704ca37d2137c4f30eea094c27c8037063508ee8cc8193031242bcbca923e82d3466c54181892f2a49020afc7830b5e16845c74049850e0122001c28700061584024c56b04de17c426284c302be1dbc360929904760124b03415f858e1dbc1f4815f0e560b5c344800e8007158435b856b04de08fccb194cb2c0e003c335866d0cc2577c1d6845103521c5c0ae816900061d043ad836c8007658c2b094cb08a219ac1378661001e0eb42b5800313ea0a541a8838e88a30a1c54c443187421c9a1f1c3531a0d0f4607080d921550f2e1e583fd00be16bc2638a6507a212a465443d187960ff402f85af098e29942c483d10ba60ddc65443d18b1229941e585ed07420f442c48a6507fa17b402f85af098e357cadf81291c9a18ec2c494d51d163cd415f43d187960ff402f85af19510f2eb62805f0b5e00246f9405f9752017c2e983cb2eca395a02fcba900be0f2c1fe405f975239641af80371b4239541b4836706f60f1cc54805e8797396475c8e59079610fc5d483d113121cea1e8ce590db62ea435785cf1b421d9c1ad805e8797131c532858909661bc42f6981106ee0e8411089e50f06399ccc487c115c50f1e1e383cb0b5216bc61443cb987a168c61843c7966e2cbc2d08b2c80231dc40084307a9820f1436593f9089e1044b07414b8296537a051c23101450b4ea5f813e8023658c19f82770e560042136c4d5149d098e3c983ca80d701ac29c42218392072c1d083070e4d028e31c97f50c6901be36393a719aa171a004c36908520d9c00481c100de028a058c5250be20172051c0090382021e16999e2804f1dd41b387d11252009c204800e80df604c7e0400986ce52bc2c1857d006e5d941af8009014601bc0438e8081472cbc5ad8b7d177607bc051824b2b2e516c136406f8fa210a43ba87db0d1a094c22880b1006e0d7c00486ab2eca15f41b394af00de292c61c8c0f17fa1da432387cf05c63014aa6878511062204732887709a6654a037c35f02f200dc051806f19fa078466d8d050c8e05b483390590cde0e54a1e406f814605e40378e8b1b5217f43e7824b019605b471788831dae1b74c23406f8146073c6d78db30c8e01bcc5a827e839f092c065880104d902c61af87752eca15f41b394af0fae36b461b82211d0a33fc13183731ab500261af9765006e10a41b394af02f20024be980b31f3e02c407599391da601e466b802326d610c41e382ef2415002622f87750fb61a341af9765006e15f41b394af00122cbc5ad8bbb03de028c0f190b32cc24222004c77f0afa002461b8c0f17fa1b6c1e840098afa028c0e780091d0a) (ReplayFast.packedGroup 6 0x24cbc44ad8012472a253c009255912860048990893f00244c6449d8012354a24dc009176912660048ca6892b00246cf4491801238a2247c009174912160048b4e88f300245bb4477801239d2236c00917c911ae0048eaa88bf00245e144578012395a22ac0091a3911460048d66889b0024686442180123a9a20fc00917d1102e0048c72880b00246c043fd801236da1fdc0091cc10fce0048b8687d700245ee43ad801235f21cdc00919910e160048cb686f700245f04371801233321b6c0091cd90d9e0048e7086bf00246bc43518012392219dc00919890c8e0048ece860300246e042eb80123a4a16cc0091d850b06004836c853700245b0428b801233e2144c0091c2509860048b9884a7002469f42458012364a11fc009185d08ee0048b3484730024620422180121b5210fc00917a907560ea805c8337066c29881a70366485a104c2090b3616746a3420b80121b320ebc16504710536004983e825b04b47ac818b1dbd04b60c281911db50386070818f17e10476a5e86d682235f0cbcb85f081c342e40c290b68143106c226883510724f4c49e85730e6663da021c5b50b92010c05080b50bc6178405a8bab016a0164bcb800502f213f4070848f073e3ebc14583a106ba002c4dc823b04562e047be40e186b664fa05ad54b016a35dcced87ab129502d63f08244814300240508bc3008625741a7812c814300242db85b50b1215fc5f48ba502222f94ca5893911be1fa405a854d29ae66142f88bd517c2122c35686473209010e00485b700860284cfe8be881430024021854d0fd2535c2da858901c2678ccc285f110c21104a8c875d0ede02842bf8351174a2f545f0877f32961ab410540a180122f0c5dd8bbf01422f02070c009008602d45e1812d073e423a05ac57f0239010e07085b509fa17240a699e30bc6178405a815320d200bc0214153b3c6062c1ca8ed48087678c0c9815d0742002c1e8923f236a48f487883fb0086051cc4d801f024a0e7c187922d15b2015a05ad9e3016a08420a6c7e1163e0e5468340e18b6a17241d585e302a659441d583a10016147427e8deb072a0e7c57981930fc203840c481af2185038600280e1247e45749168031029a08ac7be419385b245740c9906882cf3de40c58ef682a7147429381532b0a01c6028807082a70eac08e812d801216dc2da85890afe1fa45e08bc5173e535c3bf875f0dce0cec5dd41118cfe1e5c08e958532c604449b98014823b00242da8ba50b6e2fa42f08589074204745f0812d0f2e0e7ccb0412d80122f94c5c800b127224dc46f88d7025a191c5ea94d70fd104b6004877f1322263427e85c90d622e64a6b8bd50d5a4cfc731990502a608ac62e411d80120e842db8be90b6a2e9437385e30b1208fc110872717ca2f5431d87610f4e0c9408e8b610012663208ec0090ec61b9c005811d0f4e4b7c31d87050fd263b45f0411d801217e2080c39f0f2e658a02fc7dd00bd034e0048c090afe3012065c41d0faa1ddc365813f107e075a013c777004d0026004811c81470424b9b8648810f0c04197406d84be09841ac403f8dca093414483430f92546c28d8981130a2d7c17282030f1e1d9c488832302ce1a2c4418881028a08ac9cd942b2ad60a6c22d821f0202034c28583f3100500de4a594e50541009e99b985b014500269d086d1004e094c2f896c5007e0d9ca57803714960d7c1ca800905822e4c1bd8d8a806f1f441b382530eea009c2f880cb076a179c2c496c52eca00fc036835f0a5e00dc04340cb89e6003c4a24087801233aa01bc03727421b4401382530be25b1401f839502f20bac0049237181a0dec5954037804e094c2f896c52eca00fc01b806d072a032c0bc800913da48dc5ca837b1b1d009e3ba94b9295e094c013812d09e9009e3ed86d106ce3e7c01385e3010d0da6cb087c32c72003a160c179073e01b421c966107422e8420f8af2806f0d7c01b803f00125b141f540fb8bda179c733869302ca03ea154c921297a0aa4bb5420b8c8e1be202fc5af0b52017a0f7c1ef041638dc4b28e4e83df2f0c2d28be880531c9c203862d046e5bb435c80290c4d079e5e287d70fd20a9c5b681e716fa0a9c3af870106b62d6ccd6892b10ce235c22a968103ba4cdc0f742a786a22f0214fc85f287e5ac2022c2e10ec61f343c2812909aa27dc43693d3008a51e2148d9811d9d0a3e21e951a84a30944758927884a306e40d391c683c70a04c0941e180b257e42f541cf882203cc01c41a38a9a004a0bfc28f05210076153840b003a43ba013c2530bce17ac0ae802681771dec05d411d823a0d7c01f87dd001201b4b628d390b3a0d9c01b800702f200dc01f8dbd07d505b61c0837b1a490476004835f00da00fcb6282c08197191c36d87631e7e078c46d838513bd00fe004835f007e0474b62885706ce01b41b48775295e339c5c98a4b01962204a3b87db0d1a05fc1d6878306e628a208ec03f2d8a29d201fc35f007e0474b628d94823b0d9cb62811d1b0e1f3403687610be62954692878502da23fca1e8a510f0636346c184d52bda66720b6ccd91a4a0ca43c28a550f9a1d842f9836f0716068c5bd88a11b1a59a43c1812909aa21cc4fb411dad8a33640368037000e2dec52a8d252a62531412883291b1a228413f403f83c25b14bb2836700da1d842f9811d02da))) (q (ReplayFast.packedGroup 6 0x9241d080110016294447f8013023a50f405c827333ba062491b829321e1095612a8a5111fe004c08e8249073e0e8447f85e9287a5fbc10c8266840b294447f8013023a0924a1e82050be20a2c2f483a12fde034e10c80d2851723fc00982050be2294408e8249074200441398119287a23fcc5f821a84e750f447f95df073e0d945648266840b092447f80130bc6095447f943d2f9e03bc52889eb0bc61f4c17482fb0852110c21d82730d3a0eac4708359040a06840c2857f2a062ea2102d23f236a485c91d92390a0e081212ac8ff002609540bc85f133b60d74c16425591fe0924a1e95df02f26074b938219087a23d423c424991fe004c528811d287a027404793e9049260741d08219013e13841cf843c849323fc0098a51023a05e404e41f591fe027403b81788023294447f943d002202e40fa800b057215fc59741d98afe2ef205cc1d916862d245a2895301722d02008c8ff002650f452887d3016a1fc43f9868d303a08641ad811d0986004448e8f4717a219bc04f930516862d241e78b408023004426141f583ea002a11fd4f7327a53d211cce53195a38cc0a18e8c814f029c1b340b5871201da053d51b06f60cec1a8814305b10266c9184c2811f12240c04077814e02d4192808f06ae01dc52880990f321e4c3cd93e929ca08e411f93ef0742607410c843d0436027ca8d8c6f18d231942cf8c70847f023c1ad80a7047264fc3a5873d0c5d08e60478a51014e0d5c03b94e50f364fa44a5823880ef023c52887990dfa01da05ac0a7011e29443cc823f0dfa096c03bc077303a02d211fc08f14a21e6c9f494e5047e252c1cf92d9224e06d48f2423f811e2944a7287990f3608e410d981d043108e63cd93e906ba1e643c9835b047208fc1d2847916ea2dcc15b804d0f1a546a11cd72731e23cba053c08f14a21e643c9879b0e9a1f4cc1d8359014e1a5434e8255323a02741ad821b0756678ca9b87f731e2099a10dc3a12b7e034e1cf8266813b0604049d5bf163d023e047805d0f2611c41c48093013a14fc3c9808f1bf602643cc93ef01a655549f8867704360edc6b186411ac9034ea62835b0712024c06b86c9013a14fc3a5873d29fe01d49bb84f48127023c3c9879b0e9a1cf407c842d027a4fa42388075003e60ec0618092813b1e4c0478dfb0f321df41c4835d013a1084228823906b611c422693ef06521d8c23595071c1e1acc32086d92ce607f439a8384813b0d7412480d30f32023c6b187931bf61d7c3be88b11256235c3818641013a3592124c793011e0d7412489190ff20d6c6fd875f0712001ccd688b127de30fa124c793011e37ec1c487990efa3db438182490c820d6c00c8d0a84930d6c684408f811e092404c879309d2165c238930c811f023c04c87930a8216141d64249811e1e6c00982f92a35023e2c2808e847f08fc71a421b87121e64aaa839f2812086a11fd35b0879023e11f8793011d08feb57835d07120264a6287990f261e6c39e823f0b2e04a40e1824906fa0cec1cd80130a8247e407c927484931cf48f580f924c508fe1bd846d07d608ec7078484814f1424a728358813302643cd835d047e15fc61440998f321d341c480990dfa096cc1d80a714a25fbc03b80b5842a28fa03bc0770592618a053c0990f26029a04cc28b0f321e4c3cd80b51a9637ec72e8ca500ba0df442980991cbd02d63cd836b0f0609241b683890f32607410c84fb14a21e6c009811d016a0e8404f8e79093102d605a818086db1bbc026992284931e6c1b58783071229443cc879306da126c5a18baf17662e745d487c90d7a09242fa86e5083620349d798bd08b6646c5d8436b86d61e6c24d857b17510db63cd8b6a86d70a2c3cd836b0b0e0fea1b5c6bf07121e643cd8a5106d6161c1b6849908ae124412487cd0ffd0dae2be8d488517161414542f98f260262145c5c90f261e6c23b838906ba08fc1ad828b0ec6137c17c8367000e5aba17cc7990f360db424e879308ee1df432086d90d66610ca8396730e7e12620a1c2030dca050a122c2450afe361a0bbc6a90122676c090817684df16447564153941e004cbeb8144814b029403c815d02a6072c2b64153814a158427581528437085c21e415381e603ac22484b4828b09bc73d8abb1cbd03fe177924081031204be0808132ad02f6132857f0795029605e815d072a19342f095df07423554212839f02a62c7c26184ed09d6157c22482bf06d660bc01c82f90efa1fd4c91821b07fe47f49208a2725e64b8c07f8145014a068417788610d5e5e320a9c64d0bc20e546aa84eb01125d14261812b02a646d40dc924081132b1422480892f15128e0878f11055504ae91b818b214902be0c982e901d602bc00f9745096a04acb4d8211098504ae17d80430a9a04aa17dc2fb2bbe5d1428195c101d6057425145039a0e130a17dc54d0086140c2f580f32fa60bec251c4a3015d1436b288192845306dc114450984b654ea198c7bf06621eea281c0430bcd0a4618082e506bd0026004829083df00240f7426580120992280c009275113ee0048f3c834300240d041f5801207d21f2c00907c913e6004852c88cf002423344ef801214da274c00914c1139e0048dd089c3002461944df80123d4a26dc009140913260048ae6898700243f444bb8012324a25cc0091bad12d6004881a8967) (q (ReplayFast.packedGroup 6 0xec0a681fd1272237c0c3805d048e171412783910bb5093e2458409096211cc1bd82b507822c6410f42478722172a0e3c5890b2a17ac02e403d807a068623c81870cce087c03f841f04aa0fac3c385f50f9653ec24d81a105360b843b4845f09f21354a808a148343061c23c866b06f601fc20f835b07e60d94c79823a830f11e403f841f048e423c24d8187053612cc17282f108bd061e12a83eb048e423c24d807f083e1e1c3e1863b0dc25e841278a15127250ac30f83cd0792248c124845b038e237c49b87cb093e1284170876f08be1354732821f0cc219a41bd8225034201741d792e32b7e0c9c1cb848b030e23dc33d90b10d660364431422588be01fc2e082630449093e03f8264848f01fc20f825507d60c9419b833f00360a6c17082470c7655b4242824f04e624dca3b8a2084e701fc20f825507d61b843c393bf0fce0dec02484ac849f01a431d807f083e09541f586e10f0e126c1398acb277e14041bd86f1049d09ce03f841f0dc224e449a942b2662248ccff824903fa02fc162828a848f0cdc14d82e100360cfc192807f083e09541f5878704e61db43dd87970936091c1bd93bf126e24d4a3b9331007607f40a681d9058a01a405f828b83a208ecb2b83f284e70cdc14d82e1064a01fc20f825507d61b843c387cb043e1da401e849b048e0dec9df863d127224dca1594772b5e187c2858320848f006c19f825507d601fc20f8333048e017426084b70b2a09841248a15114e123212ac79504aa1dbc3dd426788f201fc20f836f06fe08fc12d848484ab55e414d825508f20b84328821f0c76099c192835d10ca08ea133c79532c1098e1a0825d895217c212ad57905360fcc1718651043e1da432b837b0d5a18ec03f841f0f9611e43c58375277e24e449b88771cca180c26983b50ede13c20d0c3410bd501fe128825d28560954242823707e611e403f96652cd254c4124849b0b12117c20d81a1053d01fe23c807f06f6095424286df07d605343c798bd2fba1884236821f0c7623bc131425d84aa121444184ef00ba08dc1f981a110be11e212ac2510716004203fc25108be1bbc03f9923044b15f413041d980e60764130820f8afa117a0ecc073041e0a9c24d8249083e1404ca5893527a6076422f8cfb0965083e039841f093613a4107824883b313a4039841f0936140412481d9041f4f1449c942b06c60fac4f499730c76530410f41d9853610a424d87890f9612841538763329624e449b88772856237c46b93f307d6054410f86ad0c8e14bcae182f5320a1f1430283f70a86135c24b82251629054614d87630eee530499b86cb078a5afc1a2952d0c76194c52b823b302e616c3a8874b0d3e2804107848480e713a412486dd04aa67f40a8807306c60a9c35797c482a30544cfe825504924f1449c942b03b2530431d848683b367f412493c5127250ac0ec857f17750766cb981d884ab15fc2c38b8e84a301742bc845e8493123c2bf8b9e83cf15fc0f3423787120042109c0a502be4caccc484c683ff094423141f581224faa0f8c92f127a4cba0dec0110b6e15341ca85ea82f702ac01c41778eee0f1430a826b09e1053e4428837110222dc48185d90252165c0de41378726002a088c00b07420e4c163819a821f1dec06740d3816a5a8204ac38d002101fe1c9801080ef1d8c3c297f12a5a087a029c5410ebe15dca848bbc802301dc00894c3287a29443e982cd00fe014c06985e305525dac0bd870b00425b2a03bc011298601dc2f0855f0ac602640348095029e0f4a04ac011298601dc2f08a510fa61f84524817733c501de00880952a3665ac39e87d311fe0fe43a586fd2ff650f42788077021e19bc991840d29da22cc9ea843c80ef004404a951b0dfa5fec626996b00ee1df4a1e8a5103ea1f941bd8ba317062efc5ec8b330ebe0b942b8410f802265ac3a594c30e7a13c437e8a510fa6043c204976b01d2132c12e80d4821f294400894c3022265acb0380950dfa5fec626873d11fe50f41f387d307f217242f88d0f02ba626c1d0810f0042007c12e81252eae0bcc5c584fb0f464b7204ac01132d61cf4a6188ff14a250f43e983f90e961bf4bfd801309e202540fa81110542178c072989b2732097432f88b30742180408dca7903563932087c10f261e4bd48ff811b2485043e98293ed261d025647f8013002265ac39e8a51287a0f9c3e983f900ee129c3be86fd2ff60a9c08783a9012a2df422f8bbd173e2db43af85f527e60b94af6410f8b922ebc4b6849b173a25ac1094095a87a02542bf83ea812b294404a857f091d025600886fd2ff60a9c320996b298623fc00996070e961cf42788a51287a0f9c2c487d308360f3c09b930502ba07fc33784a31e22043c3048094826f004c15385f1091607c203fc0110dfa50f4528807900fe379c1e940d380221bf4bfd943d0e4a240439382370e15026603483a4802323fc528801122ee02640fa813729ca56f4150409980221bbc026809880230924008943d11fe2944069951a84930044a1e88ff14a2092413382550afe0d4212ac2550afe0b62133c57f0675095627d81438286546a124c0110afe0dea11cc57f1a6d08160b9829e81a708e45df40b98f861efc208947c802323fc0098255002217ac10299e28023294447f8013023a0924a1e83a100226074adf80d28023) (ReplayFast.packedGroup 6 0x628a01bc79332d603fc01f827f022255fc3f886fb293600443ee813101a601a41fe8495006e124c05b95bd2276039c0a140d3802203fc01f80d300ba15dc5be413182962e0a01fc79332d6526ca1e87dd0262034c0348b4b17b205c401f413181a604c20a5c0372b7a05e458f413182621e4ccb587dd00d22d14357817116b61ff45b6413182621f74069857700d1034e3c9996b0fe21bec08880d3073e00da0a1c331063e1862069c01100a6526ca1e80d3074904c600880ac822355fc3e9815881ff55fc07f851d0f261fc434e949b287a26d411f853c81ff0044a1e949b01a61544c0e87930fe21bec34e868d06b6014c1ae83a502220d643a287590f7614e420380fe82231f4c1aa867481ff1eec29c94f1271a61b207ec27907ae1e5400d9107007103c6b47868281a715441cf93f12aaa517c40b40cd9f1e3dcc0c18ef0813f1c9c3e181a881330394aa3801f018501963a283a5065e205c04e405380a611c40328053073a423c2e0406580a601943d0847080cb014c032935908e101961c9943d056e026403297a701a6027c5a68b7517b61a2c5c2409f85b60e840478f0b01861344150409980a6027c2388393287a014c1ce83a10132041c1ec935b051d02e64a5971f0301027e1c9943d073a37ec02e97fb0df6027c2a881071cbe32d475281431c7d027e3c9996081331e4c05c852480a70e741c983a101320b5ca62943d26b65cf4abf96970fba0adc21386c900ba0a9c0348249013e164c02992f3062a546a04fcbb10f1a2eba04cc04d0132033404f83a11461033604f8099073a0e4c1d082b714e207fc22584792a362de45b586af0f1204c40f2409f81320e4c1d0805d03364fa40ff4099874202641c9809f0336017204cc39d07260e8415b804d019a154406880f525c64bcc078854f013207141ad8111107903c62a980cd87423aea04fc3930742027c02e81f50d91027e1c983a103fe0172014c4ed1135001604e802307420e7c0b283950aa252dc0e6955501ca03f407f80f1000a020c04f847114ba00a4979913f23fa06d4754409f94ba1624014843d013e082463540298e4e085c014862b2e35001604e851d0a420e841ca8165004652dc0e680e501fe29742a880f1073e555407e80eb019a03440418a3b000a175404f96b31941001600290b125c64bcc9849303227e5944017822b07de0a4c0a5919a81ff008c04e8165039a0394a5b80d101fe05342908481147638fc2c28350829b03fc011839f013a0e5407e80d12a3603d422540ff804602742a8847081fb1544238969681f706ac8fe40f584fa3a541378be2813b008c18d809d014b0e54554409d80460c6c3b78165039a03aca5b80a5013a5a1c07a8a6501f61e5437b83f512f22a7207dc165296e0734072848106361dbc05283b081eb029407a84e302bd03d60528165004652dc0e680eb06360274b438a0f07422a7425a87d52a7a1a6c28f8bad09cd02760bc809c81c74bcc89f81b523f90276011831b02ca07340759555014a0e7c071809d2a620abca6293952ab6085c177951b02a6488491483192361038e009809d94ca2a72011c3a10bca17840e580230ac215342af80a50682057c1da80f5013a068c1ca8179023202bc0c9863b03ae08f407d827501c656fcb7f8b1f043503ee99b95372e3a038c1ff817f07c903d61ca80230bc2179407d81790a9a02941d087270abe0d0432d801104263ca204ec0230bc202740bc80fe813b153421f8395002102060dd90f080471534011405f81ea2ad2011c5e1014a008c54185e102ca0e842f281cb014a0e540118193279e0d5cadf835d046e0e7c26383c7010210fc55a800b08262a3415c9829087a31d402f8b3a8103072c07d80b13311008e1ca835d0faa072c2f085e52f265d64354953704be008c00f80812e92027451d824881eb5e4c08c40ed898e2a72073d7a7054a300a05fd6ff163d02c602681c916ca1c9a034c07f083d000e001857f00d210a4261406988be2e3c03480b1017e16d41bb40bf81622f045e2877f097a1d7c12480bf31d217c42c4853f067263b4799994a817f12f41d099230e4e1bcc376863b168a2ef45478b6c816312f43628bc1016202fc12484c70b8e549481285ed1476039c7ab95bc817f12f436288eb280e0904a4f80ed01ea02fc2b185f0817f0e8447540b196362ea45e2877f097a09242e393c50bda24dc46b80b10c7610c2058c7030a7e179a034c36d171d00f612885610079012616580bf03a100f6024908f009200f41b7825500fe107c23c837506fe0fcc24287d504b601a40c380fd0ce901a601e807f083e11e41ba83f304ce0dfc242804906de09540a6825b00d20e741ac839f05560a340584069867e55dc3cb87450eb20bb43dd8539080e53c4034870b005a0d74322986c830f01949ff414db03a5b2a024c4e9007a0dbc03f80490f86061c14d814d052a0e942f885eb06f60904208822503b1061e01e807f083e0d6c23c837507e5053623c828706f607240e583a10f8618ec197803d06de09541f5807f083e0dd41bf83f3090a096c1ae8359047660a40fe8a8d121e10dc473821f11ba291a024c33d067e01241bd839f00fe17c414c81d8807b061c0d097890f860e7c3b7803d118a17c201ec255034211e43e1833705360b8403f841f064a0fac1cf803d0936071c50a893728ee)))) (q (q (ReplayFast.packedGroup 6 0x2b4003981d2c36246caa28e8d04323404656404f9ab6012c62687850012011467f8767177e136474a8381003624ac492947711ae4c5c4fb8f6d0fc64f7c093853f0b126394746404b801e1544030804b1cf6010c08085ea80972efc6ad8e952e7623cc013404586b6003e00781bd1cf6009c49284cd1b5a356caa68bbe801f36b46ad80091d2a108ccb785870eca19fc6f6800f1d09006e00490bb12863a1435d801a804f002485d858100433a1400dcded001b003c006933703d209ac4e3400d801e012c0229337298208f41e2800d1c4213cc2b08563046a08b412b400da9820114025800d028a4cdc11e81f30042003c1e284f30826006cbac97ef0b7e2a9a00dc4491bf2676a006c41d00964cdca60823d001a04fc37b808c801b0114006841d001e4cdca60823d0eee006c03e86770dee1e040bc809b05de09c43a88753009d006e99b81e929aa530411e83c50d961c340ba832d015261f2006c00f266e530411e83c50d960f0c1698027001a01d400d4027807205d4055987c801b0f14006400fa66e530411e800f004e0b4c14e80db02ed009e00794c1266e08f401386770dee1074025805b0119026e3a38270811b07ec3ea82c080b7003ca609337047a009c14e803902c205da027cf790c91009e00783c529824cdc36584110ca661f4140813e801f53040078027082605da013d337001e07a4a60823d078a1ddc013826b09e205840bd805a804f4cdc027800f03d2011402583c50eee0514013809b024a133c140818c804f530499b823d0cee185c1e284290f3218a4aef85bd011a4c0c97c811f07aa15b41d7400f808a013c0259337298208f41e287770852616cbfa800f028a028433b8617004e16f498192f907aa577c35283ae804f1e6437a802681434cdca60823d00963ea2007d337298208f4025804f008a3ea499b94c1047a0f1433b80a1001e05844ff40a1a66e530411e81f300420f14013825708c212fc9b1404f8096011499b94c1047a013c2d58145057607cc01294e913ea608a027c045298252fcb0483c300964cdc11e83c50eee013c15d808d0206047c08280390156026c3c984490b7a00240e780e9060a290a04dc10502120fd43e985bd05de3dca046d33703d20f141688fa7031901861c48036809f0024027857f186d013e0258009009e15fc67f404f80121af40279337298208f402581f3004a08c477094bf022e01140ee87770ece0184046832510d60bfa046d6090c76026c2de963700121d9c35e9335257a4c0c49689250c3a186ca1593172d3e0234739409b8faa02d408589f280c300243b394bf00960114a60863b00c2239c49a94e913ea023473994231cd10236004808d1c9604e4722408d92464f1476240618ece5a0a027d4bf00960114a60863b0012013c6c68cdd1b4a30446cd89230ece0c0a027d4bf022e012c02294c10c764cdc0ee80090f92013c35e824b00c233dc67f8d1719e217d4371892308364c6a030c6bd022e4cdc0ee876705c63b9a027c00917fe31246128c2d0ece0b8c17e935f1245012e99b81eb298208f41e286cb00c2271c279875109ba012c209804f27f2113c077808d01b600e411a856326f6133a030d33703d6530411e87770242048c027843307d1011699b94c1047a0f143bb80450faa0184173821d0cea02da030c0450faa1364a6083c50eee01843cb9705297e1cac10094d880c3011426c9337298208f41e2877700c213dc04d879d0cee01f41ae89fe81370f1426c877700c213dc02887d52982538c1fa86491f0a01f417681ed0c4a090a030c7d529ae136499b94c1047a1ddc2a78553046a00e43ce83f50c920bb40309529045e090c05586f72c0637641aa809a808b029c05094d7078a4cdc3bb80a3008a0b041408005000e03d40bc8528808b029ca6093370eee0f14a6b80a1014608d43ce87d30089028e26c84f7018e1f4c3cd80a2818f05e400382ef01ea4902053c3c50eee1544a8c40a189b20f1499b80a1014e1e5c1849704814f029c99b94c1047a0f143bb80b78cee0c3c43840a781424cdc26c879d10fd028699c94d70d460c1c27e83c5085204fc1ef8617201a0f547ff404589b20f143bb89c7115e5462004c4e7008a010c02280090aae55dc22a8797014e0bac2f5837b03960724063839f07b60b74a4e87c302de08f4545400986be029c1758045189a02dc1918009014216d41bd838101a617ac0b7839f01ce181c1ad845481cf48a41a992d681a7153402240a1808a0d442a680b706460d7c1bd8381014e0bac0b780430bd607040ed8127014102de0de8044814f0dec17580450b4e16a419182a506a101161af837b008a0c8c05b80b501fe0e24a1e87f10df6029a05bc0e708d60c0406981111899011617580b706760e041b385af02de081c180835b070e11540228c4d127607040e1846b063a15f414440b787020bac1b384d50b5e1e440b788c906a21f7437480b7267614fc273857d038209741444111aa360b941bd836705d60dcc2cb84d515f605cc45a40ff816a4f5a073c37b2a360d9c008836f01ce1744b32830105b20bac2d1826d04060e2c19d40e786a20d9ca8d837b05d616b4008841b07160e2419d82050601034e1b3803706f60c04a8d8373052211ac1758173029e0e2ca0e833a816f0c8c1b386e909aa279a01fc053074900de01b87930022) (q (ReplayFast.packedGroup 6 0x6c0d381bb218d003e01a800f00d2000c00986a917a60c12009ce3b0005003e0348035058209d413d828500a2010c0098077007601fc007891f0be213ac174407f8bbe12a417d855880ef01a4354800e806300c40c7818901c21294906400f806a000c00782e880271f4c00887ed12b2048c00985f080a301a401a800300ee014403f87d3033101fe001819908e2162400187470ea22c2401d85510a7211ec77d4077806a0ba2039c035025901c60c88185033d01a601a99e280bb4bcc0d7913e807b2a745368b68806b00d4072803d00a2055c0e680230ab21aa4286403d806a039401e864d018a1564027c6a9032500f601a80e5007a000c01185e7009e12a423797450a6a07240578125003e030cce280bd2482062c858404f807a105cade87e13136007c01e81c9298a04940764035800a0174027803d006a179c160850d015e02a414b405d8422000a027c00300a2084201ac05d009e00f41d09555006a2fbc0aa815d024a03cc01284b508920f14b1281f71baa0b0201ad3f12aaa000c27a960702be1ddc03889bf006a01a2038d3f12aaa0e84038814301a605d41a5809b0142570454e405d809e00f400187430ea21d2c4a2805d074255549f8955102be18c425a83c500d200d4222817500e301f408c405d8e961d443a18945007a000c2f3955102be18c402e8069953a0e5416a405d888202ba027c395000a000c58f839f2f4201c201ec003007a010c1ca8093007a0e54008803b0582013c0e481cb0742178c2f0839f00065c2423e805d00a2143408c82752dfe247c78882ac80bb11f41ca808300ba25247bc8ff503563d5202ec47b08a6059c76a812b07a20a0c0c591b524764874916923f062e089c424404f8742010c2f1806e807b0e7c003908f014900ee2e180430b8d003e0288d06800713a400787d300420044001803d00760e540bc85eb33c61fb4489403d89d2003c0088003072a17c2001c00309d2068c007403b801e13a400883950986003c27480110006068c2f587ed00421f4c0bc83dd33c5003e01d99fd001d00ee274800f000600ec0398043007a103c33f403d801e079c001403b8076003c27484c329aa2eec85d892d10ee003c3b284e9098612a400186af009e00f4153404f924a4c5c49688772b9662e41da8589057d00f62b08a99073e0da201dc57f001d000e2748003001f00ec01e800e807700ec084829a807711e4107826100ee01fc49b88d728ee00f4236809b009a01a4170876306525a0431d94c1001a087c02e863f0ce60fac24d80a301fe013c0fe80c9007604e41bf848480ff026c034878b27ce12141f6824932ce117a03bc20f04c21f5423c807f00d200f42368109053601dcb5393e731720dbc24281ef0e92021411d97eb043d01de14d83290ec601a43c58939126e237c46b985f2fe201dc1f5821f09b20542084c343096502c652b823102b102ae02680ab0211002605880088007000c0044177888e00220bac465001105ce1b080088193032400441638e02058a037c06f001105c61cc8008801b00340044019803200220b7c681001105965a9800882b34ffc004415385be0022026c04d0011053ecc48008829b1a84004414b8d7200220a2d8e70011050e15e8008827f279400441399d7a0022098ce670011049e57c80088247603c00441218e025eb208fc70109710476380841882230b3c004410b90220022084d9230011040eb378008820363bc00440ff946a002207ad881001103a6bcc800881cf23ac00440db8ad60022069d4010011031e3808676816f196c00440b58cb20022056c6f3001102ae3788008814f1bbc00440a38dda0022050c6c70011026e3628008812b12f4004408d8956002203ec7010cf1019e380866e80c31314004405b8e020882027c7230011012e3938008808b05f4698402796ba0de2010c061016a0e241ad8237000e1fca00dc1b9045100660088018801f136c034400d809a63b2004c00d0afe0022006c009001a1aec35a8020801b356c00d8e7b001e009c1d3800d189a002474a8d89177d009e00d8e7b001e394c0068c4d1ab600243af80271256235c3398cff06b636b40228c37312a2efa022c00d189a002400d8e7b0ebe003c7298d5b004e24ac46b8925099a19cc67f835b104a36b4a3b88f103fa55945df401b803636b46ad800d0846003c7298011071632b41268bbf05de116474696651c6624240df401b801200340078c4d0ebe356c11b8e95177e10fc47e89350ff2006a006cbbf001a36b46ad804b1d2a0e0400785d300120114a1981f0808b55346ad400d8012013c02287651d0a00347504045864a356c0258e950702003c2e980451cf6158472981290f2200243e4996329960cbc3ca863b1d1a17d450a8939126a50ac22d87c7121e32b4189825b070e51e41ac84ff27d247a2027cd5b00963a541c0800f0ba6394c0948791009e3a3450a893728ee0c84170835b19fd013e0228e7b0ac21e5402783d732c60cfc03385f1067a0a62027c7951ab6012c74a8381001e011473d8e5302521e447198915126e51dc19082e115ae33fa025c0451cf615840078e531ab627d4b3183251c66012c6d68095195a0474119404b808a39ec4fa832500220dbc0078e531ab604a43c882e506420e8c43640458b0a0022007cbbf001e356c022804b009e1e6c0de83892eaa) (ReplayFast.packedGroup 6 0x4bc417b850517f5004e6e680c700162e848c690a5251a4b64978843925ea03644dd82f71651002600480130042000c0ea858500c10026015800906de0e7c001809d002d00ae00480170006004c1b7802b2d6e019c004801706de004c02c802b80060b1c1d240098012004c1b787d50086000c047805d08560212004c07f0086000c2f183a10026008401d806100565adc9e780090016161c2bf8691090607e41be8d5e8013072c1d0800880570724021836f0276000c00980bf00062c7c0ce81928027004c16183a106b6096c1b7802b047e00d401f802d0093010c00b402b80260b0c1d0800306b60dbc015802d002e2ba40218096805b0e84bdc802d0082077a016c3a1014900ae029801380060d6c12d836f002600ac051802d327e031458f402d805600141cf80132aaa0dbc12d80a300fe01a4031802d02b205bc0748ea3029900b612d836f00560e7c03f801301460014034806300ca0d64aaa802d2f2e0222016c02b000a0e7c03f801306de096c051806900c6555437f8049005a073403580fd02c501ae50c981d0429018e1ad839f27e25554001825b06de1f54003806d002e5e5c04886ff00d601f4201812100be018c1df83b280fb01f408f80d500bd01ae1ad8007002e05bc9e7814c80d3057c015405b8296012c316814e8057004c01580210b86004c015836f004217041ad8007303a01ac0344035a7d256b2015c0130006096c1b7803f047e07fa009c05b0056005c1b7801303ea0262009c07f00b600ac00b808300060dbc00996510069016e021802b06de03c4009809f012d00ae1b780230056607404a805a80570d6c011836f04b6028c00b97ef327e4f3c0369797012200ac2f384af0952024a052c003014307840ff409f8faa021204cc1ff0005025e12d8021002e0d741ac971d0b8e676c23984250be10226c0e885480d71bfc3cb80530aa2074404b81f508f601aa034c25b00421f5400b83590076170402987450e9a1d640e886a908f604bcced405f80d2012a02dc35b06de0d74c0e800304b6028c1d080210faa11c4099803b0392072c37f81d1082a00b4060801d0096017c3b9811a803b3c4468c8a8d0112194c02d801c8027000c1b780128107000c1b7971d1c86004e00980030042074401d808280c3018404c409da9ee07fa04cc37106fa101204ac38704b607241d0839f03961f0c197832b06b23464c14408d80b2019a020c5e3011a0104ced808b01de015e9b3800186a66124007800107220c42020c043011a0d4cc24975f001e000cbe185df0bc65944b938613061e04dc20080dd056e045402085c9005e06444cb98832a0649b41f88056811b5f0c2f1807f305a0206ced80032ca2252a004c00902c901de1f180b880db000c033c0e3174e44c40db91ee80c30e0c1c0840a80bb0eac0cc99e2806305e400b401f8042007a012c4c90472094a00fc1030022029c3e98179002e16e43f5839502f2007c1c880170bbe1724007877b10b6028400188e30292676c769804d00fe5c741a68127188608ac5db8030803f17c403080950216678a00ec0b7016a00e200dc0130149005e00d8395002e000c00f81b3035a007401286a923de59445b44025802e000c00f81b30361007e00d8395003e0074b2880250d522a72012c01700ba000a00fc017000603ec00f92f2802f4904001801f002e29ac91b40178006007c00b92370102490200bc01f00360094007877b2ca20e8400b80232aa203c2012c09904b6028a00ec01d003f0e5400d401d8faa1f4c001801d1fde3dcc0ca8a0a803b3b44001401b800638ec00b85eb0006006c18280170a9a556a00dc01b2ca2032200dc6a933b5005e00d800f0ef6005c00e965109ea55444aa401d8036003c3bd8017003a033a00dc01b002e5944010807f004a299409d813d00ea007c9b18d20807b1aa4558402589b201fc010801b002e5944001860f077a676c1a584b502b604fc06584bb00ce10ba00dc025002e55549f889bf0742000c002839f072a006c30783490e8a1ddc0b8807d0c0229e40d9809e804b005c00e8157086a55549f8800f00da00f40a083a12ca2000c09d8135004a0434b518215072a0aac0cb8e3880db00f43bd965114ca043caa8403d8ef610b200ec7d50ea2003c00e803d00061d3c3e9806d0fc20d2c066406d803a11bc812801d0fa61d443a38a650a6612d4068808c803b1f4c35186990faa005c5868aa51ee63dac532834b09fa114c795847f0a423dbc21a8f5901be10a425a40178006005c00780c92aaa00743a387510fa600f45868aa51e6e3dcc0db8a651dfe2c440728fb4807b1deca5b8d55068d00760648003072a007406286a9007a000a00bc003002e02741ca800300ee007407280c50c9a3b747d695c500d902760698003017a01dc00e809d018a4fd427982a3077612d2069c30d017b0e5403f80bc8193005c00140c388d204c205ec003002e04f409d801f00ea4d8c111401bab7e00fa009c013003502be59192668037006c86781a52379007616a801c8153000c53285c1014b020c56640a380b264f4aa340a180062bd43548f4c81374dccc9f8e348063045c018409389ba554a042c00312961aa4159941a804f1c14013407f86ca01fa041c60d1d2d01fe1ae800e80ef035c00140699c9a027c0dc80518c02012a01ac3e1276d003e0bc800e8027))) (q (ReplayFast.packedGroup 5 0x2400985eb00820052009c0090bbe00c400b81e10036004cb5e401b8faa676c00b80030d52022c07780570035004e00485df00621f5400b8353003900260048013005611c41ca973d00420ac4a5b4021805600242388013004254c41ca83a1073e041c007877b00064fc4aaa80f9018e017a016c02102f100ae0018013000e002410540138026000c006800908e235dcced8adb03fe0414a2a4013801a257400180090d5211c4364826915b500260048012801b005400140098056005c3e98021020e00dc0078009072a2bf4bd0830b0019004e015802d002619fc847834f06161f540394013805a03443cb8003005600549f8801301d60cd2016c02b0051002601087930012003a015c179000b0d4c00240298b82005a013c24502da29ca00ec0030bd6043c0ff4015802a0172009c07f0582001c001400d800600f46834005800a000a004c77b010e1922003c395000b607401493cf000e004c1cf800d27e201641d0800900421f54002835b01361f0c197807f17563e0c33a876f00662aa40b492c523d64b5c8c592ef21464a2c97380d907e21172009c013005227340148355001a001c01087d5003a19d4054401d8052004c1ad809b0faa1aa400493b6802700340294007801a014c01480071c6a00342388029013a001e0148059001a001c072835b0039001e002802900fe5e5402c8013001a00241ad8357073e64fcaaa93f1000e0074b5b9797018660a405680b100b60a34015401d800e019a009c00d0052007401380050025009e014800d003a0164072847100cd004e014807f001a0074bca805900120d6c1ab839f327e55549f8800700ce0244b5b9829046200ac009879d04b2268200ec07f00120d6c01f926731e25c9cbc993b4801b007401a802900864fa4006804d07425edc03f811d2f7211d4577400d80fe00a401a804327d201043ea835b005a01d40e5937733b61aa4c0981d30e5a0114013800c808b604c0e580790f7263c4af08276805b0d6c014803500864fa400e94ff2f2600b404d8aee805b00a4bc98009327e24c200ec0350052002401087d504b60d6c03f8041005a01140e481cb3052014401d981d03a2007420a404580520d6c01a804327d200243ea804500ea4ddcced86a9015d0116014835b005a01fc004979301364eda016c07f005900d601a80a1005100d601480090faa00d435487ab126100d60468029801200a458f80350faa1aa40ce80711ebd00d63ea804e805300a40249651001256fc1dc402986b6002401087d5002e01ec003803b0b821e5c01a83b92ca200a44038044806b005c00387970f5219fa015cba123de4634979928d25b2) (q (ReplayFast.packedGroup 4 0x1c00b83a11a46010c00480ab0b8d00260008017008603ac03780b28007001c004800b00fe000c000804d026217c41ad84eb02ee3d72001d6510006001c004807f2e3a2ba4000800b002e010c00f838f028a04040a9804b01664e14088803a8017005c0218001003e05ca004c0090052005c238800101b60d3a004c0070fa6000cb288198800f000400380f5002e002c00b85c30fa60022005c001003e00ea004c01708e20d3c2df4007896a005c02196510006001c82b818b2369001e01281290f0615f42c3845680030024009801b0086000c005895d27d2001c2f8801133b6650c04586a9003a02e403b88f90002003cb11807f0226078c3bc99a88023002c37580110012004c00385f100165af4082835b32a202041c980f68023002400980070be2002c2af96bd09ca0584275801b15320414016804327d225740018c1b00722b8c224830b01761e7c008941b00ed00469f4816b00061624ca88245004e119c0408401264a0e3c0c88d41041a2052003c00b0006001c0bc400b8012006c0098003002a001c00782f30742002c02195bf0bc201fc1ca839f042200445c5971d00760f4476a847b005e062c91d8047236a48f491b922d07de051c02a401d8026216200dc013001217b401185e68027002400180130bc6001c01840138006) (ReplayFast.packedGroup 1 0x302f20002001c005000301fc0018193001a000402695c101ce0e5400c803b002d000e003800302aa000400f800302ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38583 : (runProg 6 (evenMask 217) (s38583,get4 s38583 0) p38583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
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
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h94 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38583 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,Z6630,(R u1 Z5 1)⟩,⟨Z926,(R Z4282 u109 109),Z7293,Z926⟩,⟨(R u68 Z1848 68),(R Z5090 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2576,Z5693,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z174 68),Z3593,Z6795,(R u68 Z174 68)⟩,⟨(R u94 Z1119 94),Z4504,Z7494,(R u94 Z1119 94)⟩,⟨Z2025,Z5229,Z2025,Z2025⟩,⟨(R u53 Z2728 53),(R Z5822 u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3827,(R (R Z6945 u64 64) u128 128),(R u1 Z402 1)⟩,⟨(R u94 Z1315 94),Z4686,(R (R Z7826 u64 64) u128 128),(R u94 Z1315 94)⟩,⟨Z2193,(R Z5394 u109 109),Z2193,Z2193⟩,⟨Z2859,Z6042,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z653 14),(R Z4105 u79 79),Z7119,(R u14 Z653 14)⟩,⟨Z1572,(R Z4973 u79 79),Z1572,Z1572⟩,⟨(R u46 Z2362 46),(R Z5508 u91 91),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 Z3001 57),Z6306,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,Z6702,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z4326 u91 91),Z7329,(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),Z5135,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2635,Z5719,Z2635,Z2635⟩⟩,⟨⟨(R u14 Z243 14),Z3651,Z6851,(R u14 Z243 14)⟩,⟨Z1161,Z4546,Z7579,Z1161⟩,⟨Z2052,Z5267,Z2052,Z2052⟩,⟨(R u117 Z2748 117),Z5841,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u106 Z476 106),Z3866,(R (R Z6981 u64 64) u128 128),(R u106 Z476 106)⟩,⟨Z1364,Z4727,Z1364,Z1364⟩,⟨Z2224,Z5416,Z2224,Z2224⟩,⟨(R Z2907 u128 128),Z6118,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z712,Z4134,Z7174,Z712⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5005 u79 79),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2413,(R Z5551 u109 109),Z2413,Z2413⟩,⟨Z3052,Z6374,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3493,Z6734,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4364 u91 91),(R (R Z7396 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨Z1963,Z5176,Z1963,Z1963⟩,⟨Z2671,Z5736,Z2671,Z2671⟩⟩,⟨⟨Z323,Z3727,Z6899,Z323⟩,⟨Z1209,Z4616,Z7641,Z1209⟩,⟨Z2072,Z5305,Z2072,Z2072⟩,⟨(R u117 Z2780 117),Z5862,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3914 u91 91),(R (R Z7036 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1444 u91 91),(R Z4926 u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2248,(R Z5453 u91 91),Z2248,Z2248⟩,⟨(R u121 Z2932 121),Z6186,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z758,Z4184,Z7197,Z758⟩,⟨(R u106 Z1749 106),(R (R Z5033 u79 79) u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2450 u79 79) u109 109),Z5582,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3102,(R (R Z6446 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3547,Z6770,(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z4414,Z7456,(R u117 Z1069 117)⟩,⟨Z2000,(R Z5208 u91 91),Z2000,Z2000⟩,⟨Z2703,Z5800,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z353 4),Z3780,Z6919,(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R Z4648 u109 109),(R (R Z7726 u64 64) u128 128),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z5354,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2817 53),Z5974,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4066 u79 79),Z7071,(R u68 Z587 68)⟩,⟨(R u94 Z1531 94),(R Z4950 u79 79),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u106 Z2280 106),(R Z5488 u91 91),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z2948 57),Z6250,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z879,Z4228,Z7243,Z879⟩,⟨Z1813,(R Z5052 u79 79),Z1813,Z1813⟩,⟨Z2487,Z5677,Z2487,Z2487⟩,⟨(R Z3233 u64 64),Z6524,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,Z6646,(R u1 Z13 1)⟩,⟨Z941,Z4294,Z7298,Z941⟩,⟨(R u68 Z1857 68),(R Z5100 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2598,Z5697,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z202 65),Z3611,(R (R Z6805 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1129,Z4512,(R (R Z7511 u64 64) u128 128),Z1129⟩,⟨Z2029,Z5233,Z2029,Z2029⟩,⟨(R u53 Z2735 53),(R Z5826 u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3833,Z6952,(R u65 Z422 65)⟩,⟨Z1322,Z4694,(R (R Z7841 u64 64) u128 128),Z1322⟩,⟨Z2199,Z5398,Z2199,Z2199⟩,⟨(R Z2881 u64 64),Z6058,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4110 u79 79),Z7140,(R u46 (R u14 Z659 14) 46)⟩,⟨(R u96 Z1583 96),(R Z4978 u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2401,Z5525,Z2401,Z2401⟩,⟨(R u57 Z3011 57),Z6326,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3422,(R (R Z6712 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R (R Z4338 u91 91) u109 109),Z7350,(R u4 Z986 4)⟩,⟨Z1924,(R Z5157 u109 109),Z1924,Z1924⟩,⟨Z2647,Z5723,Z2647,Z2647⟩⟩,⟨⟨Z264,Z3689,Z6867,Z264⟩,⟨Z1174,(R Z4590 u109 109),Z7586,Z1174⟩,⟨Z2058,(R Z5285 u109 109),Z2058,Z2058⟩,⟨(R u117 Z2752 117),Z5846,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z512,Z3875,Z7003,Z512⟩,⟨Z1398,(R Z4907 u79 79),Z1398,Z1398⟩,⟨Z2230,(R Z5424 u91 91),Z2230,Z2230⟩,⟨(R Z2911 u128 128),Z6146,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z716,Z4146,Z7180,Z716⟩,⟨(R u1 Z1663 1),(R (R Z5021 u79 79) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2417,(R Z5560 u109 109),Z2417,Z2417⟩,⟨(R Z3075 u64 64),Z6402,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3505,(R (R Z6747 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4368 u91 91),Z7400,(R u53 Z1027 53)⟩,⟨(R Z1972 u110 110),Z5183,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2681,Z5748,Z2681,Z2681⟩⟩,⟨⟨(R Z332 u79 79),Z3735,Z6903,(R Z332 u79 79)⟩,⟨(R u96 Z1213 96),(R Z4624 u109 109),(R (R Z7666 u64 64) u128 128),(R u96 Z1213 96)⟩,⟨Z2078,Z5310,Z2078,Z2078⟩,⟨(R u117 Z2784 117),Z5867,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3954,Z7042,(R u4 Z557 4)⟩,⟨(R Z1471 u30 30),(R Z4932 u79 79),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2267,(R (R Z5473 u91 91) u109 109),Z2267,Z2267⟩,⟨(R u121 Z2936 121),Z6210,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4194 u91 91),Z7202,(R u96 Z803 96)⟩,⟨Z1765,(R Z5037 u79 79),Z1765,Z1765⟩,⟨Z2454,(R Z5655 u109 109),Z2454,Z2454⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6470,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3568,(R (R Z6778 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R Z1098 u30 30),Z4472,Z7462,(R Z1098 u30 30)⟩,⟨Z2007,(R (R Z5214 u91 91) u109 109),Z2007,Z2007⟩,⟨Z2707,Z5807,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z367 68),Z3787,Z6925,(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),Z4656,(R (R Z7781 u64 64) u128 128),(R u121 Z1270 121)⟩,⟨(R u106 Z2176 106),Z5358,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u53 Z2821 53),Z6002,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z595,(R Z4080 u79 79),Z7080,Z595⟩,⟨(R u96 (R u94 Z1541 94) 96),(R (R Z4955 u79 79) u91 91),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2285,(R Z5493 u91 91),Z2285,Z2285⟩,⟨(R u57 Z2955 57),Z6270,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z897,Z4238,Z7260,Z897⟩,⟨Z1817,(R Z5056 u79 79),Z1817,Z1817⟩,⟨(R Z2502 u110 110),(R Z5681 u109 109),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3254,Z6574,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z6662,(R u65 Z20 65)⟩,⟨(R Z964 u91 91),Z4306,Z7302,(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z5111,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2609,Z5702,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z212 65),Z3635,Z6816,(R u65 Z212 65)⟩,⟨Z1135,(R Z4524 u109 109),(R (R Z7556 u64 64) u128 128),Z1135⟩,⟨Z2036,Z5251,Z2036,Z2036⟩,⟨(R u117 Z2739 117),(R Z5832 u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3840,Z6965,(R u65 Z430 65)⟩,⟨Z1338,Z4706,(R (R Z7852 u64 64) u128 128),Z1338⟩,⟨Z2212,Z5403,Z2212,Z2212⟩,⟨Z2891,Z6092,Z2891,Z2891⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4115 u79 79),Z7150,(R u46 (R u14 Z667 14) 46)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z4995 u79 79),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2405,Z5529,Z2405,Z2405⟩,⟨(R u57 Z3015 57),Z6342,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3428,Z6716,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z4346 u91 91),Z7365,(R u68 Z999 68)⟩,⟨(R u46 Z1935 46),Z5164,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2659,(R Z5727 u109 109),Z2659,Z2659⟩⟩,⟨⟨(R Z279 u78 78),Z3696,(R (R Z6882 u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1179,Z4598,Z7602,Z1179⟩,⟨Z2062,(R Z5290 u109 109),Z2062,Z2062⟩,⟨(R u53 Z2756 53),Z5852,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z518,Z3880,(R (R Z7008 u64 64) u128 128),Z518⟩,⟨(R Z1419 u32 32),(R Z4914 u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2235,(R Z5430 u91 91),Z2235,Z2235⟩,⟨(R u57 Z2920 57),(R (R Z6166 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z720,Z4162,Z7185,Z720⟩,⟨(R u65 Z1700 65),(R Z5025 u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2421,(R Z5564 u109 109),Z2421,Z2421⟩,⟨Z3088,Z6418,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3534,Z6751,(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z4390 u109 109),Z7423,(R u117 Z1053 117)⟩,⟨(R Z1976 u110 110),Z5192,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2694,(R Z5789 u109 109),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z339 4),Z3741,Z6910,(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),(R Z4632 u109 109),(R (R Z7686 u64 64) u128 128),(R u96 Z1219 96)⟩,⟨Z2082,(R (R Z5319 u91 91) u109 109),Z2082,Z2082⟩,⟨(R u117 Z2788 117),Z5954,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4052 u79 79),Z7053,(R u4 Z564 4)⟩,⟨(R u94 Z1475 94),(R Z4936 u79 79),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u106 Z2271 106),(R Z5478 u91 91),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2940 121),Z6226,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4208,Z7218,(R u65 Z840 65)⟩,⟨Z1787,(R Z5042 u79 79),Z1787,Z1787⟩,⟨Z2459,Z5659,Z2459,Z2459⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6486,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3577,Z6782,(R u68 Z166 68)⟩,⟨(R u94 Z1107 94),Z4486,Z7476,(R u94 Z1107 94)⟩,⟨Z2011,(R Z5219 u91 91),Z2011,Z2011⟩,⟨Z2714,Z5812,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z377 68),Z3801,(R (R Z6931 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R Z1282 u91 91),Z4668,(R (R Z7790 u64 64) u128 128),(R Z1282 u91 91)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5369,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u117 Z2835 117),Z6020,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4090 u79 79) u109 109),Z7092,(R u14 Z609 14)⟩,⟨Z1564,(R (R Z4960 u79 79) u91 91),Z1564,Z1564⟩,⟨(R u46 Z2302 46),(R Z5497 u91 91),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z2976 121),Z6282,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z908,Z4250,Z7269,Z908⟩,⟨(R u4 Z1827 4),Z5070,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5685 u109 109),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨(R Z3259 u128 128),Z6594,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3386,Z6678,(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R Z4314 u91 91),Z7308,(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),Z5131,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2623,Z5706,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z219 65),Z3642,(R (R Z6828 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1153,Z4532,Z7569,Z1153⟩,⟨Z2044,Z5257,Z2044,Z2044⟩,⟨(R u117 Z2743 117),(R Z5836 u109 109),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u14 Z452 14),Z3859,Z6973,(R u14 Z452 14)⟩,⟨Z1349,Z4718,Z1349,Z1349⟩,⟨Z2220,Z5411,Z2220,Z2220⟩,⟨Z2898,Z6102,Z2898,Z2898⟩⟩,⟨⟨Z708,Z4122,(R (R Z7166 u64 64) u128 128),Z708⟩,⟨(R u96 Z1638 96),(R Z5000 u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2409,Z5535,Z2409,Z2409⟩,⟨(R u121 Z3036 121),Z6351,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3467,Z6722,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4356 u91 91),(R (R Z7376 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1951,(R Z5169 u109 109),Z1951,Z1951⟩,⟨Z2665,(R Z5731 u109 109),Z2665,Z2665⟩⟩,⟨⟨Z302,Z3721,Z6886,Z302⟩,⟨Z1186,Z4606,(R (R Z7622 u64 64) u128 128),Z1186⟩,⟨Z2067,Z5297,Z2067,Z2067⟩,⟨(R u53 Z2760 53),Z5858,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3884,Z7024,(R Z543 u91 91)⟩,⟨Z1435,(R Z4921 u79 79),Z1435,Z1435⟩,⟨Z2239,(R Z5447 u91 91),Z2239,Z2239⟩,⟨(R u57 Z2928 57),Z6174,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z724,Z4178,Z7190,Z724⟩,⟨(R Z1738 u42 42),(R (R Z5029 u79 79) u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2435,Z5571,Z2435,Z2435⟩,⟨Z3098,Z6430,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3540,Z6764,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z4402,Z7439,(R u117 Z1062 117)⟩,⟨Z1986,(R Z5200 u109 109),Z1986,Z1986⟩,⟨Z2698,(R Z5795 u109 109),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z346 4),Z3763,Z6915,(R u4 Z346 4)⟩,⟨(R u96 Z1226 96),(R Z4640 u109 109),(R (R Z7704 u64 64) u128 128),(R u96 Z1226 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5328,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2807 53),Z5966,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4058 u79 79),Z7065,(R u68 Z580 68)⟩,⟨Z1499,(R Z4943 u79 79),Z1499,Z1499⟩,⟨Z2275,(R (R Z5482 u91 91) u109 109),Z2275,Z2275⟩,⟨(R u121 Z2944 121),Z6236,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4220,Z7229,(R u65 Z851 65)⟩,⟨Z1799,(R Z5047 u79 79),Z1799,Z1799⟩,⟨(R u46 Z2467 46),(R Z5672 u109 109),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6498,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3585,Z6790,(R u68 Z170 68)⟩,⟨Z1114,Z4494,(R (R Z7487 u64 64) u128 128),Z1114⟩,⟨Z2018,Z5224,Z2018,Z2018⟩,⟨Z2718,(R Z5817 u109 109),Z2718,Z2718⟩⟩,⟨⟨Z387,Z3808,Z6937,Z387⟩,⟨(R Z1310 u30 30),Z4676,(R (R Z7816 u64 64) u128 128),(R Z1310 u30 30)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5388,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u117 Z2845 117),Z6034,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4098 u79 79),(R (R Z7106 u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1568,(R (R Z4965 u79 79) u91 91),Z1568,Z1568⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z5504 u91 91),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u121 Z2981 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z915,Z4260,Z7284,Z915⟩,⟨(R u4 Z1834 4),Z5076,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5689,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3331,Z6606,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,Z6634,(R u1 Z7 1)⟩,⟨Z935,Z4286,Z7294,Z935⟩,⟨(R u68 Z1851 68),(R Z5093 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2581,Z5694,Z2581,Z2581⟩⟩,⟨⟨Z175,Z3594,Z6798,Z175⟩,⟨(R u94 Z1120 94),Z4506,Z7495,(R u94 Z1120 94)⟩,⟨Z2026,Z5230,Z2026,Z2026⟩,⟨(R u53 Z2729 53),(R Z5823 u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3828,Z6946,(R u65 Z415 65)⟩,⟨Z1317,Z4688,(R (R Z7831 u64 64) u128 128),Z1317⟩,⟨Z2194,(R Z5395 u109 109),Z2194,Z2194⟩,⟨Z2871,Z6044,Z2871,Z2871⟩⟩,⟨⟨(R u14 Z654 14),(R Z4106 u79 79),Z7125,(R u14 Z654 14)⟩,⟨Z1573,(R Z4975 u79 79),Z1573,Z1573⟩,⟨(R u46 (R u14 Z2363 14) 46),Z5521,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R u57 Z3002 57),Z6314,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R (R Z6706 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R Z4328 u91 91),Z7334,(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z5137,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2639,Z5720,Z2639,Z2639⟩⟩,⟨⟨(R u14 Z248 14),Z3683,Z6853,(R u14 Z248 14)⟩,⟨Z1163,Z4548,Z7580,Z1163⟩,⟨Z2053,(R Z5277 u109 109),Z2053,Z2053⟩,⟨(R u117 Z2749 117),Z5842,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u106 Z482 106),Z3868,Z6983,(R u106 Z482 106)⟩,⟨Z1367,Z4730,Z1367,Z1367⟩,⟨Z2225,Z5417,Z2225,Z2225⟩,⟨Z2908,Z6122,Z2908,Z2908⟩⟩,⟨⟨Z713,Z4136,Z7176,Z713⟩,⟨(R u96 Z1649 96),(R Z5008 u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2414,Z5552,Z2414,Z2414⟩,⟨Z3072,Z6390,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3495,Z6737,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4365 u91 91),(R (R Z7397 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1966,Z5177,Z1966,Z1966⟩,⟨Z2673,Z5737,Z2673,Z2673⟩⟩,⟨⟨(R Z328 u79 79),Z3729,(R (R Z6900 u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R u96 Z1210 96),Z4618,(R (R Z7642 u64 64) u128 128),(R u96 Z1210 96)⟩,⟨Z2073,Z5306,Z2073,Z2073⟩,⟨(R u117 Z2781 117),Z5864,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3915 u91 91),Z7037,(R u4 Z551 4)⟩,⟨Z1447,(R Z4928 u79 79),Z1447,Z1447⟩,⟨Z2252,(R Z5457 u91 91),Z2252,Z2252⟩,⟨(R u121 Z2933 121),Z6190,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z762 14),Z4186,Z7199,(R u14 Z762 14)⟩,⟨Z1750,(R (R Z5034 u79 79) u109 109),Z1750,Z1750⟩,⟨(R (R Z2451 u79 79) u109 109),Z5583,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R Z3103 u128 128),(R (R Z6448 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3550,Z6773,(R u68 Z159 68)⟩,⟨Z1070,Z4416,Z7458,Z1070⟩,⟨Z2001,(R Z5210 u91 91),Z2001,Z2001⟩,⟨Z2704,Z5801,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z361 68),Z3783,Z6920,(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),Z4650,(R (R Z7731 u64 64) u128 128),(R u57 Z1242 57)⟩,⟨(R u106 Z2164 106),(R Z5355 u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2818 53),Z5978,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4068 u79 79),Z7073,(R u68 Z589 68)⟩,⟨(R u94 Z1533 94),(R Z4951 u79 79),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u106 Z2281 106),(R Z5489 u91 91),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z2950 57),Z6258,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z882,Z4230,Z7245,Z882⟩,⟨Z1814,(R Z5053 u79 79),Z1814,Z1814⟩,⟨Z2489,Z5678,Z2489,Z2489⟩,⟨(R Z3234 u64 64),(R (R Z6529 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,(R (R Z6650 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z942,Z4298,Z7299,Z942⟩,⟨(R u68 Z1859 68),(R Z5101 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2602,Z5698,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z206 65),Z3613,Z6806,(R u65 Z206 65)⟩,⟨Z1130,Z4518,Z7536,Z1130⟩,⟨Z2030,Z5234,Z2030,Z2030⟩,⟨(R u53 Z2736 53),(R Z5827 u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3835,Z6953,(R u65 Z424 65)⟩,⟨(R u94 Z1326 94),Z4698,(R (R Z7842 u64 64) u128 128),(R u94 Z1326 94)⟩,⟨Z2204,Z5399,Z2204,Z2204⟩,⟨(R Z2883 u64 64),Z6077,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4112 u79 79),Z7142,(R u46 (R u14 Z661 14) 46)⟩,⟨(R u96 Z1588 96),(R Z4991 u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2402,Z5526,Z2402,Z2402⟩,⟨(R u57 Z3012 57),Z6330,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3424,Z6713,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R (R Z4340 u91 91) u109 109),Z7351,(R u4 Z987 4)⟩,⟨(R u46 Z1929 46),Z5158,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2648,Z5724,Z2648,Z2648⟩⟩,⟨⟨Z270,Z3690,(R (R Z6873 u64 64) u128 128),Z270⟩,⟨Z1176,(R Z4592 u109 109),(R (R Z7587 u64 64) u128 128),Z1176⟩,⟨Z2059,(R Z5286 u109 109),Z2059,Z2059⟩,⟨Z2753,Z5848,Z2753,Z2753⟩⟩,⟨⟨Z514,Z3876,Z7004,Z514⟩,⟨Z1403,(R Z4909 u79 79),Z1403,Z1403⟩,⟨Z2232,(R Z5425 u91 91),Z2232,Z2232⟩,⟨(R u57 Z2914 57),Z6150,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z717,Z4154,Z7181,Z717⟩,⟨(R u65 Z1689 65),(R Z5022 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2418,(R Z5561 u109 109),Z2418,Z2418⟩,⟨Z3076,Z6406,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3527,Z6748,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),Z4374,(R (R Z7410 u64 64) u128 128),(R u53 Z1032 53)⟩,⟨Z1973,Z5186,Z1973,Z1973⟩,⟨Z2684,Z5749,Z2684,Z2684⟩⟩,⟨⟨(R Z333 u79 79),Z3737,Z6905,(R Z333 u79 79)⟩,⟨(R u96 Z1216 96),(R Z4626 u109 109),(R (R Z7672 u64 64) u128 128),(R u96 Z1216 96)⟩,⟨Z2079,Z5311,Z2079,Z2079⟩,⟨(R u117 Z2785 117),Z5868,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3958,Z7044,(R u4 Z560 4)⟩,⟨(R Z1472 u30 30),(R Z4933 u79 79),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2268 u42 42),(R Z5474 u91 91),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2937 121),Z6214,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4196 u91 91),Z7203,(R u96 Z804 96)⟩,⟨Z1771,(R Z5038 u79 79),Z1771,Z1771⟩,⟨(R u46 Z2455 46),Z5656,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6474,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3570,Z6779,(R u68 Z163 68)⟩,⟨(R Z1100 u30 30),Z4478,(R (R Z7467 u64 64) u128 128),(R Z1100 u30 30)⟩,⟨Z2008,(R Z5215 u91 91),Z2008,Z2008⟩,⟨Z2709,Z5808,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z371 68),Z3789,Z6926,(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),Z4658,Z7782,(R u121 Z1271 121)⟩,⟨(R u106 Z2177 106),Z5359,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u53 Z2822 53),Z6006,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z599,(R Z4085 u79 79),(R (R Z7081 u64 64) u128 128),Z599⟩,⟨(R u94 Z1544 94),(R (R Z4957 u79 79) u91 91),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2287,(R Z5494 u91 91),Z2287,Z2287⟩,⟨(R u121 Z2973 121),Z6272,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z899,Z4242,Z7262,Z899⟩,⟨Z1818,Z5061,Z1818,Z1818⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5682 u109 109),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3256,Z6582,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,Z6666,(R u65 Z21 65)⟩,⟨Z966,Z4308,Z7304,Z966⟩,⟨(R u68 Z1864 68),Z5114,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2610,Z5703,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z213 65),Z3637,Z6820,(R u65 Z213 65)⟩,⟨Z1137,Z4526,(R (R Z7565 u64 64) u128 128),Z1137⟩,⟨Z2038,Z5252,Z2038,Z2038⟩,⟨(R u117 Z2740 117),(R Z5833 u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3841,Z6968,(R u65 Z431 65)⟩,⟨Z1343,Z4708,Z1343,Z1343⟩,⟨Z2215,Z5404,Z2215,Z2215⟩,⟨Z2892,Z6094,Z2892,Z2892⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4116 u79 79),(R (R Z7151 u64 64) u128 128),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z4996 u79 79),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2406,Z5530,Z2406,Z2406⟩,⟨(R u121 Z3026 121),(R (R Z6346 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3430,Z6717,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4350 u91 91),Z7367,(R u68 Z1002 68)⟩,⟨Z1937,(R Z5165 u109 109),Z1937,Z1937⟩,⟨Z2660,(R Z5728 u109 109),Z2660,Z2660⟩⟩,⟨⟨(R Z280 u78 78),Z3716,(R (R Z6883 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1180,Z4600,Z7603,Z1180⟩,⟨Z2064,(R Z5291 u109 109),Z2064,Z2064⟩,⟨(R u53 Z2757 53),Z5855,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z523,Z3881,(R (R Z7015 u64 64) u128 128),Z523⟩,⟨(R Z1420 u32 32),(R Z4917 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2236,(R Z5443 u91 91),Z2236,Z2236⟩,⟨(R u57 Z2921 57),(R (R Z6168 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z721,Z4166,Z7186,Z721⟩,⟨Z1706,(R Z5026 u79 79),Z1706,Z1706⟩,⟨Z2423,(R Z5565 u109 109),Z2423,Z2423⟩,⟨Z3092,Z6422,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3536,Z6753,(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),Z4394,Z7425,(R u117 Z1056 117)⟩,⟨Z1977,(R Z5193 u91 91),Z1977,Z1977⟩,⟨Z2695,(R Z5792 u109 109),Z2695,Z2695⟩⟩,⟨⟨(R u4 Z340 4),Z3753,Z6911,(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),(R Z4634 u109 109),(R (R Z7687 u64 64) u128 128),(R u96 Z1222 96)⟩,⟨Z2083,(R Z5321 u91 91),Z2083,Z2083⟩,⟨(R u117 Z2789 117),Z5958,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4053 u79 79),Z7056,(R u4 Z566 4)⟩,⟨(R u94 Z1476 94),(R (R Z4937 u79 79) u91 91),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u106 Z2272 106),(R Z5479 u91 91),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z2941 121),(R (R Z6230 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4210,Z7221,(R u65 Z843 65)⟩,⟨Z1788,(R Z5044 u79 79),Z1788,Z1788⟩,⟨Z2461,Z5660,Z2461,Z2461⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6489 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3579,Z6784,(R u68 Z167 68)⟩,⟨Z1108,Z4488,(R (R Z7478 u64 64) u128 128),Z1108⟩,⟨Z2012,(R Z5220 u91 91),Z2012,Z2012⟩,⟨Z2715,Z5813,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z378 68),Z3803,Z6932,(R u68 Z378 68)⟩,⟨Z1288,Z4670,(R (R Z7795 u64 64) u128 128),Z1288⟩,⟨(R (R u106 Z2184 106) u110 110),Z5371,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u117 Z2836 117),Z6022,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z615,(R (R Z4092 u79 79) u109 109),(R (R Z7094 u64 64) u128 128),Z615⟩,⟨Z1565,(R (R Z4961 u79 79) u91 91),Z1565,Z1565⟩,⟨Z2321,(R Z5498 u91 91),Z2321,Z2321⟩,⟨(R u121 Z2977 121),Z6284,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z911,Z4252,Z7275,Z911⟩,⟨(R u4 Z1828 4),Z5071,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5686 u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3260 u128 128),(R (R Z6598 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3390,Z6682,(R u65 Z25 65)⟩,⟨Z970,(R Z4316 u91 91),Z7317,Z970⟩,⟨(R u53 Z1885 53),Z5132,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2632,Z5707,Z2632,Z2632⟩⟩,⟨⟨Z225,Z3644,Z6830,Z225⟩,⟨Z1155,Z4538,Z7575,Z1155⟩,⟨Z2045,(R Z5260 u109 109),Z2045,Z2045⟩,⟨(R u117 Z2744 117),(R Z5837 u109 109),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3860,Z6976,(R Z464 u42 42)⟩,⟨Z1353,Z4722,Z1353,Z1353⟩,⟨Z2221,Z5412,Z2221,Z2221⟩,⟨Z2901,Z6106,Z2901,Z2901⟩⟩,⟨⟨Z709,Z4126,(R (R Z7171 u64 64) u128 128),Z709⟩,⟨(R u96 Z1640 96),(R Z5001 u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2410,Z5538,Z2410,Z2410⟩,⟨(R u121 Z3037 121),Z6354,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3469,(R (R Z6730 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4358 u91 91),(R (R Z7382 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨Z1954,(R Z5170 u109 109),Z1954,Z1954⟩,⟨Z2666,Z5732,Z2666,Z2666⟩⟩,⟨⟨Z303,Z3722,Z6887,Z303⟩,⟨(R Z1203 u32 32),Z4610,(R (R Z7626 u64 64) u128 128),(R Z1203 u32 32)⟩,⟨Z2068,Z5300,Z2068,Z2068⟩,⟨(R u53 Z2761 53),Z5859,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3885,(R (R Z7026 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨Z1436,(R (R Z4922 u79 79) u91 91),Z1436,Z1436⟩,⟨Z2240,(R Z5448 u91 91),Z2240,Z2240⟩,⟨(R u57 Z2929 57),Z6176,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z725,Z4179,Z7191,Z725⟩,⟨(R u106 Z1743 106),(R (R Z5030 u79 79) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2444,Z5573,Z2444,Z2444⟩,⟨(R Z3099 u128 128),Z6438,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3542,Z6765,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z4406,Z7441,(R u117 Z1064 117)⟩,⟨Z1990,Z5201,Z1990,Z1990⟩,⟨Z2699,Z5796,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z347 4),Z3775,(R (R Z6916 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u96 Z1228 96),(R Z4642 u109 109),(R (R Z7711 u64 64) u128 128),(R u96 Z1228 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5332 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2808 53),Z5968,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4060 u79 79),Z7066,(R u68 Z581 68)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z4944 u79 79) u109 109),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2276,(R (R Z5484 u91 91) u109 109),Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z6238,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z859,(R Z4222 u109 109),Z7235,Z859⟩,⟨Z1803,(R Z5048 u79 79),Z1803,Z1803⟩,⟨(R u46 Z2469 46),Z5674,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R (R Z3205 u110 110) u128 128),Z6506,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3586,Z6791,(R u68 Z171 68)⟩,⟨(R u94 Z1116 94),Z4496,(R (R Z7488 u64 64) u128 128),(R u94 Z1116 94)⟩,⟨Z2021,Z5226,Z2021,Z2021⟩,⟨(R u53 Z2721 53),(R Z5819 u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3809,Z6940,(R u1 Z389 1)⟩,⟨(R Z1311 u30 30),Z4678,(R (R Z7817 u64 64) u128 128),(R Z1311 u30 30)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5390 u109 109),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u117 Z2846 117),Z6036,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4100 u79 79),Z7109,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1569,(R Z4967 u79 79),Z1569,Z1569⟩,⟨(R u46 Z2356 46),(R Z5505 u91 91),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6294,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z916,Z4266,(R (R Z7286 u64 64) u128 128),Z916⟩,⟨(R u4 Z1836 4),Z5079,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5690,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3335,Z6622,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z6642,(R u1 Z9 1)⟩,⟨Z938,Z4290,Z7295,Z938⟩,⟨(R u68 Z1853 68),(R (R Z5094 u91 91) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2582,Z5695,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z176 1),Z3595,Z6800,(R u1 Z176 1)⟩,⟨(R u94 Z1122 94),Z4508,Z7499,(R u94 Z1122 94)⟩,⟨Z2027,Z5231,Z2027,Z2027⟩,⟨(R u53 Z2731 53),(R Z5824 u109 109),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3829,Z6948,(R u65 Z418 65)⟩,⟨(R u94 Z1319 94),Z4690,(R (R Z7832 u64 64) u128 128),(R u94 Z1319 94)⟩,⟨Z2196,(R Z5396 u109 109),Z2196,Z2196⟩,⟨Z2878,Z6046,Z2878,Z2878⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z4107 u79 79),(R (R Z7127 u64 64) u128 128),(R u46 (R u14 Z656 14) 46)⟩,⟨(R Z1574 u32 32),(R Z4976 u79 79),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5523,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u57 Z3003 57),Z6318,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,(R (R Z6708 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z4334 u91 91),(R (R Z7342 u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),Z5144,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2645,Z5721,Z2645,Z2645⟩⟩,⟨⟨Z251,Z3684,(R (R Z6855 u64 64) u128 128),Z251⟩,⟨Z1165,Z4550,Z7582,Z1165⟩,⟨Z2055,Z5278,Z2055,Z2055⟩,⟨(R u117 Z2750 117),Z5843,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3873,Z6990,(R Z487 u78 78)⟩,⟨Z1394,Z4732,Z1394,Z1394⟩,⟨Z2226,(R Z5419 u91 91),Z2226,Z2226⟩,⟨(R Z2909 u128 128),Z6134,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z714,Z4142,Z7177,Z714⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5010 u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2415,Z5555,Z2415,Z2415⟩,⟨(R Z3073 u64 64),Z6394,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3501,Z6739,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1018,(R Z4366 u91 91),Z7398,Z1018⟩,⟨Z1969,Z5181,Z1969,Z1969⟩,⟨Z2675,Z5743,Z2675,Z2675⟩⟩,⟨⟨(R Z329 u79 79),Z3730,Z6901,(R Z329 u79 79)⟩,⟨Z1211,Z4620,Z7657,Z1211⟩,⟨Z2076,Z5308,Z2076,Z2076⟩,⟨(R u117 Z2782 117),Z5865,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3930,Z7038,(R u4 Z554 4)⟩,⟨(R Z1469 u30 30),(R (R Z4929 u79 79) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2264 u42 42),(R Z5458 u91 91),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2934 121),Z6200,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z765,Z4188,Z7200,Z765⟩,⟨(R u106 Z1755 106),(R (R Z5035 u79 79) u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2452 u79 79),Z5584,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R Z3104 u128 128),Z6450,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3563,Z6776,(R u68 Z160 68)⟩,⟨Z1076,Z4418,Z7459,Z1076⟩,⟨Z2003,(R Z5211 u91 91),Z2003,Z2003⟩,⟨Z2705,Z5802,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z365 68),Z3784,Z6921,(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),Z4652,(R (R Z7732 u64 64) u128 128),(R u57 Z1248 57)⟩,⟨(R u106 Z2166 106),Z5356,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u53 Z2819 53),Z5986,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4074 u79 79),Z7076,(R u68 Z590 68)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R (R Z4952 u79 79) u91 91),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R u106 Z2282 106),(R Z5490 u91 91),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z2951 57),Z6260,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z885,Z4232,(R (R Z7247 u64 64) u128 128),Z885⟩,⟨Z1815,(R Z5054 u79 79),Z1815,Z1815⟩,⟨Z2498,Z5679,Z2498,Z2498⟩,⟨(R Z3235 u64 64),(R (R Z6530 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R (R Z6652 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z950,Z4302,Z7300,Z950⟩,⟨(R u68 Z1860 68),Z5103,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2607,Z5699,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z207 65),Z3620,Z6809,(R u65 Z207 65)⟩,⟨Z1132,Z4520,(R (R Z7538 u64 64) u128 128),Z1132⟩,⟨Z2032,Z5247,Z2032,Z2032⟩,⟨(R u117 Z2737 117),(R Z5828 u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3837,Z6957,(R u65 Z427 65)⟩,⟨Z1328,Z4702,(R (R Z7847 u64 64) u128 128),Z1328⟩,⟨Z2207,Z5401,Z2207,Z2207⟩,⟨(R Z2884 u64 64),Z6078,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4113 u79 79),(R (R Z7144 u64 64) u128 128),(R u14 Z663 14)⟩,⟨Z1594,(R Z4993 u79 79),Z1594,Z1594⟩,⟨Z2403,Z5527,Z2403,Z2403⟩,⟨(R u57 Z3013 57),Z6338,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨Z35,Z3425,Z6714,Z35⟩,⟨(R u4 Z989 4),(R Z4342 u91 91),(R (R Z7352 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1931,Z5161,Z1931,Z1931⟩,⟨Z2649,(R Z5725 u109 109),Z2649,Z2649⟩⟩,⟨⟨(R Z275 u78 78),Z3691,Z6876,(R Z275 u78 78)⟩,⟨Z1177,Z4594,Z7597,Z1177⟩,⟨Z2060,(R Z5288 u109 109),Z2060,Z2060⟩,⟨(R u53 Z2754 53),Z5849,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z515,Z3877,Z7006,Z515⟩,⟨(R Z1415 u32 32),(R Z4912 u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2233,(R Z5428 u91 91),Z2233,Z2233⟩,⟨(R u57 Z2917 57),Z6158,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z718,(R Z4158 u109 109),Z7182,Z718⟩,⟨(R u65 Z1692 65),(R Z5023 u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2419,(R Z5562 u109 109),Z2419,Z2419⟩,⟨Z3086,Z6414,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3530,Z6749,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z4378,Z7412,(R u53 Z1038 53)⟩,⟨(R Z1974 u110 110),Z5187,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2690,Z5750,Z2690,Z2690⟩⟩,⟨⟨Z334,Z3738,Z6906,Z334⟩,⟨(R u96 Z1217 96),(R Z4628 u109 109),(R (R Z7677 u64 64) u128 128),(R u96 Z1217 96)⟩,⟨Z2080,Z5312,Z2080,Z2080⟩,⟨(R u117 Z2786 117),Z5869,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3963,Z7050,(R u4 Z561 4)⟩,⟨Z1473,(R Z4934 u79 79),Z1473,Z1473⟩,⟨(R u106 Z2269 106),(R Z5475 u91 91),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2938 121),Z6222,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4198,Z7212,(R (R Z806 u78 78) u79 79)⟩,⟨Z1773,(R Z5040 u79 79),Z1773,Z1773⟩,⟨(R u46 Z2456 46),Z5657,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6482,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3574,Z6780,(R u68 Z164 68)⟩,⟨(R Z1101 u30 30),(R Z4482 u109 109),(R (R Z7473 u64 64) u128 128),(R Z1101 u30 30)⟩,⟨Z2009,(R Z5216 u91 91),Z2009,Z2009⟩,⟨Z2710,Z5809,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z372 68),Z3791,Z6927,(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),Z4660,(R (R Z7786 u64 64) u128 128),(R u121 Z1279 121)⟩,⟨(R u106 Z2178 106),Z5360,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u117 Z2833 117),Z6010,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4087 u79 79),Z7082,(R u14 Z602 14)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R (R (R Z4958 u79 79) u91 91) u109 109),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2293,(R Z5495 u91 91),Z2293,Z2293⟩,⟨(R u121 Z2974 121),Z6274,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z901,Z4246,Z7263,Z901⟩,⟨(R u4 Z1822 4),(R Z5065 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5683 u109 109),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3257,Z6590,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R (R Z6670 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z967 u91 91),Z4310,Z7305,(R Z967 u91 91)⟩,⟨Z1871,Z5129,Z1871,Z1871⟩,⟨Z2611,Z5704,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z214 65),Z3639,Z6823,(R u65 Z214 65)⟩,⟨Z1146,Z4528,(R (R Z7566 u64 64) u128 128),Z1146⟩,⟨Z2039,Z5254,Z2039,Z2039⟩,⟨(R u117 Z2741 117),(R Z5834 u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z436,Z3854,Z6969,Z436⟩,⟨Z1346,Z4714,Z1346,Z1346⟩,⟨Z2216,Z5407,Z2216,Z2216⟩,⟨Z2895,(R (R Z6098 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z706,(R Z4118 u79 79),Z7156,Z706⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z4998 u79 79),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2407,Z5531,Z2407,Z2407⟩,⟨(R u121 Z3027 121),(R (R Z6348 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3462,Z6718,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4352 u91 91),Z7368,(R u68 Z1004 68)⟩,⟨(R u46 Z1939 46),(R Z5166 u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2661,(R Z5729 u109 109),Z2661,Z2661⟩⟩,⟨⟨Z281,Z3718,Z6884,Z281⟩,⟨Z1181,Z4602,(R (R Z7604 u64 64) u128 128),Z1181⟩,⟨Z2065,Z5294,Z2065,Z2065⟩,⟨(R u53 Z2758 53),Z5856,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3882,Z7020,(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1431 96),(R Z4919 u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2237,(R Z5445 u91 91),Z2237,Z2237⟩,⟨(R u57 Z2922 57),Z6170,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z722,Z4170,(R (R Z7187 u64 64) u128 128),Z722⟩,⟨Z1712,(R Z5027 u79 79),Z1712,Z1712⟩,⟨Z2432,Z5568,Z2432,Z2432⟩,⟨Z3093,Z6425,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3538,Z6755,(R u4 Z146 4)⟩,⟨(R u117 Z1058 117),Z4398,Z7428,(R u117 Z1058 117)⟩,⟨Z1982,Z5194,Z1982,Z1982⟩,⟨Z2696,(R Z5793 u109 109),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),Z3754,Z6912,(R u4 Z341 4)⟩,⟨(R u96 Z1223 96),(R Z4636 u109 109),Z7699,(R u96 Z1223 96)⟩,⟨(R u57 Z2095 57),(R Z5325 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2805,Z5962,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z574 68),(R Z4054 u79 79),Z7057,(R u68 Z574 68)⟩,⟨(R u94 Z1479 94),(R Z4938 u79 79),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2273,(R Z5480 u91 91),Z2273,Z2273⟩,⟨(R u121 Z2942 121),(R (R Z6232 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4212,Z7225,(R u65 Z845 65)⟩,⟨Z1789,(R Z5045 u79 79),Z1789,Z1789⟩,⟨Z2463,Z5661,Z2463,Z2463⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6490 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3582,Z6785,(R u68 Z168 68)⟩,⟨(R u94 Z1110 94),Z4490,Z7480,(R u94 Z1110 94)⟩,⟨Z2013,(R Z5221 u91 91),Z2013,Z2013⟩,⟨Z2716,Z5814,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z379 68),Z3805,Z6934,(R u68 Z379 68)⟩,⟨Z1290,Z4672,(R (R Z7796 u64 64) u128 128),Z1290⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5382 u109 109),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u117 Z2843 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4094 u79 79),Z7098,(R (R Z646 u78 78) u79 79)⟩,⟨Z1566,(R (R Z4963 u79 79) u91 91),Z1566,Z1566⟩,⟨(R u46 Z2350 46),(R Z5500 u91 91),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6286,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z913,(R Z4254 u91 91),(R (R Z7277 u64 64) u128 128),Z913⟩,⟨(R u4 Z1831 4),Z5072,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5687,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3261 u128 128),(R (R Z6600 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R (R Z6686 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R Z4322 u91 91),(R (R Z7319 u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z5133,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2633,(R Z5717 u109 109),Z2633,Z2633⟩⟩,⟨⟨Z228,Z3647,(R (R Z6838 u64 64) u128 128),Z228⟩,⟨Z1156,Z4540,Z7576,Z1156⟩,⟨Z2047,Z5261,Z2047,Z2047⟩,⟨(R u117 Z2745 117),Z5838,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z469,Z3861,Z6979,Z469⟩,⟨Z1358,Z4724,Z1358,Z1358⟩,⟨Z2222,Z5413,Z2222,Z2222⟩,⟨Z2904,Z6110,Z2904,Z2904⟩⟩,⟨⟨Z710,(R Z4130 u91 91),(R (R Z7172 u64 64) u128 128),Z710⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5003 u79 79),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2411,Z5539,Z2411,Z2411⟩,⟨(R u121 Z3039 121),Z6358,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3471,Z6732,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4360 u91 91),(R (R Z7387 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z1957,(R Z5171 u109 109),Z1957,Z1957⟩,⟨Z2667,Z5733,Z2667,Z2667⟩⟩,⟨⟨Z304,Z3725,Z6892,Z304⟩,⟨(R Z1207 u32 32),Z4612,(R (R Z7631 u64 64) u128 128),(R Z1207 u32 32)⟩,⟨Z2070,Z5301,Z2070,Z2070⟩,⟨(R u53 Z2762 53),Z5860,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3886,(R (R Z7030 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1438 96),(R Z4923 u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2241,(R Z5450 u91 91),Z2241,Z2241⟩,⟨(R u121 Z2930 121),Z6178,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z728,Z4180,Z7193,Z728⟩,⟨Z1744,(R (R Z5031 u79 79) u109 109),Z1744,Z1744⟩,⟨(R Z2448 u109 109),Z5579,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R Z3100 u128 128),Z6440,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3543,Z6766,(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),Z4410,(R (R Z7443 u64 64) u128 128),(R u117 Z1065 117)⟩,⟨Z1995,Z5205,Z1995,Z1995⟩,⟨Z2700,Z5797,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z351 4),Z3776,Z6917,(R u4 Z351 4)⟩,⟨Z1231,(R Z4644 u109 109),(R (R Z7717 u64 64) u128 128),Z1231⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5336,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2809 53),Z5970,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4062 u79 79) u91 91),(R (R Z7067 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R Z4945 u79 79),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2278,(R (R Z5486 u91 91) u109 109),Z2278,Z2278⟩,⟨Z2946,Z6242,Z2946,Z2946⟩⟩,⟨⟨Z864,(R Z4224 u109 109),(R (R Z7237 u64 64) u128 128),Z864⟩,⟨Z1805,(R Z5049 u79 79),Z1805,Z1805⟩,⟨Z2472,Z5675,Z2472,Z2472⟩,⟨Z3211,Z6514,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3589,(R (R Z6792 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u94 Z1117 94),Z4498,Z7490,(R u94 Z1117 94)⟩,⟨Z2023,(R Z5227 u109 109),Z2023,Z2023⟩,⟨(R u53 Z2725 53),(R Z5820 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3823,Z6943,(R u1 Z392 1)⟩,⟨(R Z1313 u30 30),Z4682,(R (R Z7822 u64 64) u128 128),(R Z1313 u30 30)⟩,⟨Z2189,(R Z5391 u109 109),Z2189,Z2189⟩,⟨(R u117 Z2847 117),Z6038,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4102 u79 79),Z7116,(R (R Z650 u78 78) u109 109)⟩,⟨Z1570,(R (R Z4971 u79 79) u109 109),Z1570,Z1570⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z5506 u91 91),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z2999,Z6298,Z2999,Z2999⟩⟩,⟨⟨Z917,Z4270,(R (R Z7291 u64 64) u128 128),Z917⟩,⟨(R u4 Z1837 4),(R Z5080 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5691,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,(R (R Z6626 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z6644,(R u1 Z12 1)⟩,⟨Z940,Z4291,Z7296,Z940⟩,⟨(R u68 Z1854 68),(R Z5095 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2585,Z5696,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z186 1),Z3596,Z6803,(R u1 Z186 1)⟩,⟨Z1125,Z4510,(R (R Z7500 u64 64) u128 128),Z1125⟩,⟨Z2028,Z5232,Z2028,Z2028⟩,⟨(R u53 Z2732 53),(R Z5825 u109 109),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3830,Z6951,(R u65 Z421 65)⟩,⟨(R u94 Z1320 94),Z4692,(R (R Z7836 u64 64) u128 128),(R u94 Z1320 94)⟩,⟨Z2198,Z5397,Z2198,Z2198⟩,⟨(R Z2880 u64 64),Z6054,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4108 u79 79),Z7139,(R u14 Z657 14)⟩,⟨(R u96 Z1581 96),(R Z4977 u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z5524 u109 109),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R u57 Z3010 57),Z6322,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,(R (R Z6710 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z4336 u91 91),Z7344,(R u4 Z984 4)⟩,⟨(R Z1919 u109 109),Z5146,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2646,Z5722,Z2646,Z2646⟩⟩,⟨⟨Z258,Z3686,(R (R Z6862 u64 64) u128 128),Z258⟩,⟨Z1172,Z4552,Z7585,Z1172⟩,⟨Z2056,Z5283,Z2056,Z2056⟩,⟨(R u117 Z2751 117),Z5845,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z493,Z3874,(R (R Z6991 u64 64) u128 128),Z493⟩,⟨Z1397,(R (R Z4906 u79 79) u91 91),Z1397,Z1397⟩,⟨Z2228,(R (R Z5423 u91 91) u109 109),Z2228,Z2228⟩,⟨(R Z2910 u128 128),Z6142,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z715,Z4144,Z7179,Z715⟩,⟨Z1659,(R Z5011 u79 79),Z1659,Z1659⟩,⟨Z2416,(R Z5559 u109 109),Z2416,Z2416⟩,⟨(R Z3074 u64 64),(R (R Z6398 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3503,Z6745,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z4367 u91 91),Z7399,Z1023⟩,⟨(R Z1971 u110 110),Z5182,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2677,Z5746,Z2677,Z2677⟩⟩,⟨⟨Z330,Z3732,Z6902,Z330⟩,⟨Z1212,(R Z4622 u109 109),(R (R Z7659 u64 64) u128 128),Z1212⟩,⟨Z2077,Z5309,Z2077,Z2077⟩,⟨(R u117 Z2783 117),Z5866,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3950,Z7039,(R u4 Z555 4)⟩,⟨(R Z1470 u30 30),(R Z4930 u79 79),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2266 u42 42),(R Z5463 u91 91),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2935 121),Z6206,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z783 u32 32),Z4190,(R (R Z7201 u64 64) u128 128),(R Z783 u32 32)⟩,⟨Z1761,(R Z5036 u79 79),Z1761,Z1761⟩,⟨(R (R Z2453 u79 79) u109 109),Z5586,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3105,Z6466,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3566,Z6777,(R u68 Z161 68)⟩,⟨Z1088,Z4470,(R (R Z7460 u64 64) u128 128),Z1088⟩,⟨Z2005,(R Z5213 u91 91),Z2005,Z2005⟩,⟨Z2706,Z5804,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z366 68),Z3786,Z6923,(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z4654,Z7779,(R u121 Z1268 121)⟩,⟨(R u106 Z2171 106),Z5357,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u53 Z2820 53),Z5994,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4076 u79 79),Z7079,(R u68 Z592 68)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z4954 u79 79) u91 91),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u106 Z2284 106),(R Z5492 u91 91),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z2953 57),Z6266,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z887,Z4234,Z7259,Z887⟩,⟨Z1816,(R Z5055 u79 79),Z1816,Z1816⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5680 u109 109),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3237,(R (R Z6532 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,Z6654,(R u1 Z16 1)⟩,⟨Z956,Z4303,Z7301,Z956⟩,⟨(R u68 Z1862 68),(R Z5107 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2608,Z5701,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z208 65),Z3633,Z6810,(R u65 Z208 65)⟩,⟨Z1134,(R Z4522 u109 109),(R (R Z7545 u64 64) u128 128),Z1134⟩,⟨Z2033,(R Z5250 u109 109),Z2033,Z2033⟩,⟨(R u117 Z2738 117),(R Z5830 u109 109),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3839,(R (R Z6958 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u94 Z1331 94),Z4704,(R (R Z7848 u64 64) u128 128),(R u94 Z1331 94)⟩,⟨Z2210,Z5402,Z2210,Z2210⟩,⟨(R Z2885 u64 64),Z6082,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4114 u79 79),Z7145,(R u46 (R u14 Z665 14) 46)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z4994 u79 79) u109 109),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2404,Z5528,Z2404,Z2404⟩,⟨(R u57 Z3014 57),Z6340,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3427,Z6715,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z4344 u91 91),Z7364,(R u4 Z990 4)⟩,⟨(R u46 Z1933 46),Z5163,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2658,(R Z5726 u109 109),Z2658,Z2658⟩⟩,⟨⟨(R Z276 u78 78),Z3692,(R (R Z6877 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1178,Z4596,Z7599,Z1178⟩,⟨Z2061,(R Z5289 u109 109),Z2061,Z2061⟩,⟨(R u53 Z2755 53),Z5850,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z517,Z3879,Z7007,Z517⟩,⟨Z1418,(R (R Z4913 u79 79) u109 109),Z1418,Z1418⟩,⟨Z2234,(R Z5429 u91 91),Z2234,Z2234⟩,⟨(R u57 Z2918 57),Z6162,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z719,(R Z4160 u109 109),Z7183,Z719⟩,⟨(R u65 Z1698 65),(R Z5024 u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2420,(R Z5563 u109 109),Z2420,Z2420⟩,⟨Z3087,Z6416,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3531,Z6750,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),Z4386,(R (R Z7422 u64 64) u128 128),(R u53 Z1043 53)⟩,⟨(R Z1975 u110 110),Z5191,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2693,Z5752,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z335 4),Z3739,Z6908,(R u4 Z335 4)⟩,⟨Z1218,(R Z4630 u109 109),(R (R Z7681 u64 64) u128 128),Z1218⟩,⟨Z2081,(R Z5315 u91 91),Z2081,Z2081⟩,⟨(R u117 Z2787 117),Z5871,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4050 u79 79),(R (R Z7052 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u94 Z1474 94),(R Z4935 u79 79),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u106 Z2270 106),(R Z5476 u91 91),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2939 121),Z6224,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4206,(R (R Z7214 u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1782,(R Z5041 u79 79),Z1782,Z1782⟩,⟨(R u46 Z2458 46),Z5658,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6484,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3575,Z6781,(R u68 Z165 68)⟩,⟨Z1105,(R Z4484 u109 109),Z7474,Z1105⟩,⟨Z2010,(R Z5217 u91 91),Z2010,Z2010⟩,⟨Z2713,Z5811,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z373 68),Z3797,Z6929,(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z4666,Z7788,(R u121 Z1280 121)⟩,⟨(R u106 Z2182 106),Z5362,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u117 Z2834 117),Z6018,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4088 u79 79),Z7087,(R u14 Z603 14)⟩,⟨Z1553,(R (R Z4959 u79 79) u91 91),Z1553,Z1553⟩,⟨(R u46 Z2299 46),(R Z5496 u91 91),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6276,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z903,Z4248,(R (R Z7264 u64 64) u128 128),Z903⟩,⟨(R u4 Z1825 4),Z5066,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2505 u128 128),(R Z5684 u109 109),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3258 u128 128),Z6592,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R (R Z6672 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z968 u91 91),Z4312,(R (R Z7306 u64 64) u128 128),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),(R Z5130 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2613,Z5705,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z218 65),Z3641,Z6827,(R u65 Z218 65)⟩,⟨Z1151,Z4530,Z7567,Z1151⟩,⟨Z2040,Z5256,Z2040,Z2040⟩,⟨(R u117 Z2742 117),(R Z5835 u109 109),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z440,Z3858,(R (R Z6970 u64 64) u128 128),Z440⟩,⟨Z1347,Z4716,Z1347,Z1347⟩,⟨Z2219,Z5408,Z2219,Z2219⟩,⟨Z2897,(R (R Z6100 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z707,(R Z4120 u79 79),(R (R Z7162 u64 64) u128 128),Z707⟩,⟨(R u96 Z1637 96),(R Z4999 u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2408,(R Z5534 u109 109),Z2408,Z2408⟩,⟨(R u121 Z3028 121),Z6350,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3465,Z6719,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4354 u91 91),(R (R Z7369 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨(R u46 Z1942 46),(R Z5168 u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2662,(R Z5730 u109 109),Z2662,Z2662⟩⟩,⟨⟨Z301,Z3719,Z6885,Z301⟩,⟨Z1182,Z4604,(R (R Z7617 u64 64) u128 128),Z1182⟩,⟨Z2066,Z5296,Z2066,Z2066⟩,⟨(R u53 Z2759 53),Z5857,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3883,(R (R Z7021 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R u96 Z1433 96),(R Z4920 u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2238,(R (R Z5446 u91 91) u109 109),Z2238,Z2238⟩,⟨(R u57 Z2927 57),Z6172,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z723,Z4174,Z7188,Z723⟩,⟨(R Z1734 u42 42),(R Z5028 u79 79),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2433,Z5570,Z2433,Z2433⟩,⟨Z3094,Z6426,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3539,(R (R Z6763 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),Z4400,(R (R Z7433 u64 64) u128 128),(R u117 Z1059 117)⟩,⟨Z1984,Z5196,Z1984,Z1984⟩,⟨Z2697,(R Z5794 u109 109),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z345 4),Z3756,Z6914,(R u4 Z345 4)⟩,⟨Z1224,(R Z4638 u109 109),Z7702,Z1224⟩,⟨(R u57 Z2097 57),(R Z5326 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2806,Z5965,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z577 68),(R Z4056 u79 79),Z7059,(R u68 Z577 68)⟩,⟨(R u94 Z1481 94),(R Z4940 u79 79),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2274,(R (R Z5481 u91 91) u109 109),Z2274,Z2274⟩,⟨(R u121 Z2943 121),Z6234,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4218,(R (R Z7226 u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1797,(R Z5046 u79 79),Z1797,Z1797⟩,⟨(R u46 Z2465 46),Z5662,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3158,(R (R Z6492 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3583,Z6787,(R u68 Z169 68)⟩,⟨(R u94 Z1113 94),Z4492,(R (R Z7482 u64 64) u128 128),(R u94 Z1113 94)⟩,⟨Z2014,Z5223,Z2014,Z2014⟩,⟨Z2717,Z5816,Z2717,Z2717⟩⟩,⟨⟨Z384,Z3806,Z6935,Z384⟩,⟨Z1302,Z4674,(R (R Z7807 u64 64) u128 128),Z1302⟩,⟨(R u106 Z2186 106),Z5386,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u117 Z2844 117),(R (R Z6028 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4096 u79 79),Z7099,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1567,(R (R Z4964 u79 79) u91 91),Z1567,Z1567⟩,⟨(R u46 Z2351 46),(R Z5502 u91 91),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6290 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z914,Z4258,(R (R Z7282 u64 64) u128 128),Z914⟩,⟨(R u4 Z1833 4),(R Z5073 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5688,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3263,Z6602,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3413,(R (R Z6688 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z4324 u91 91),Z7323,(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z5134,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2634,Z5718,Z2634,Z2634⟩⟩,⟨⟨(R u14 Z236 14),Z3649,Z6850,(R u14 Z236 14)⟩,⟨Z1158,Z4543,(R (R Z7577 u64 64) u128 128),Z1158⟩,⟨Z2050,Z5266,Z2050,Z2050⟩,⟨(R u117 Z2747 117),Z5839,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3862,Z6980,(R u106 Z470 106)⟩,⟨Z1363,Z4726,Z1363,Z1363⟩,⟨Z2223,Z5415,Z2223,Z2223⟩,⟨(R Z2906 u128 128),Z6114,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z711,(R Z4132 u91 91),Z7173,Z711⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5004 u79 79) u109 109),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2412,Z5540,Z2412,Z2412⟩,⟨(R Z3050 u91 91),Z6366,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨Z88,Z3491,Z6733,Z88⟩,⟨(R u68 Z1013 68),(R Z4362 u91 91),(R (R Z7391 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1962,Z5174,Z1962,Z1962⟩,⟨Z2668,Z5734,Z2668,Z2668⟩⟩,⟨⟨Z317,Z3726,Z6898,Z317⟩,⟨(R Z1208 u32 32),Z4614,(R (R Z7632 u64 64) u128 128),(R Z1208 u32 32)⟩,⟨Z2071,Z5302,Z2071,Z2071⟩,⟨(R u53 Z2763 53),Z5861,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,(R Z3898 u79 79),(R (R Z7035 u64 64) u128 128),Z546⟩,⟨(R u96 Z1439 96),(R Z4925 u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2242,(R Z5452 u91 91),Z2242,Z2242⟩,⟨(R u121 Z2931 121),Z6182,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z731,Z4182,Z7196,Z731⟩,⟨(R u106 Z1746 106),(R (R Z5032 u79 79) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5581,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3101 u128 128),Z6442,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3545,Z6768,(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z4412,Z7455,(R u117 Z1067 117)⟩,⟨Z1998,Z5207,Z1998,Z1998⟩,⟨Z2701,Z5798,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z352 4),Z3778,Z6918,(R u4 Z352 4)⟩,⟨Z1235,(R Z4646 u109 109),(R (R Z7722 u64 64) u128 128),Z1235⟩,⟨(R u121 Z2123 121),Z5339,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2810 53),Z5972,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4064 u79 79) u91 91),Z7070,(R u68 Z586 68)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z4948 u79 79),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u106 Z2279 106),(R (R Z5487 u91 91) u109 109),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2947 57),Z6246,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z877,Z4226,Z7242,Z877⟩,⟨Z1808,(R Z5050 u79 79),Z1808,Z1808⟩,⟨Z2485,Z5676,Z2485,Z2485⟩,⟨(R Z3232 u64 64),Z6522,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3591,Z6793,(R u68 Z173 68)⟩,⟨Z1118,Z4502,Z7492,Z1118⟩,⟨Z2024,Z5228,Z2024,Z2024⟩,⟨(R u53 Z2726 53),(R Z5821 u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3826,Z6944,(R u1 Z398 1)⟩,⟨(R Z1314 u30 30),Z4683,Z7824,(R Z1314 u30 30)⟩,⟨Z2191,(R Z5393 u109 109),Z2191,Z2191⟩,⟨(R u117 Z2848 117),Z6040,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4104 u79 79),(R (R Z7117 u64 64) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨Z1571,(R Z4972 u79 79),Z1571,Z1571⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z5507 u91 91),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u57 Z3000 57),Z6302,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z924,Z4278,(R (R Z7292 u64 64) u128 128),Z924⟩,⟨(R u4 Z1838 4),Z5084,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2560,Z5692,Z2560,Z2560⟩,⟨Z3339,(R (R Z6628 u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38583 ok38583)
