import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s31797 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3457325) (lf 155659) (lf 155659)) (node (lf 15369314469) (lf 102266124582956) (lf 15369314469) (lf 15369314469)) (node (lf 4228358201) (lf 6493947545257412608012) (lf 4228358201) (lf 4228358201)) (node (lf 15101296856) (lf 990888681353740336) (lf 15101296856) (lf 15101296856))) (node (node (lf 13624254603) (lf 3162463) (lf 13624254603) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 9298167931624653324364) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270277) (lf 675618015739559950) (lf 14564270277) (lf 14564270277)) (lf 1941675)) (node (node (lf 14161207443) (lf 10604306462) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 1044959917515800588) (lf 11879686289) (lf 11879686289)) (node (lf 6107586579) (lf 855765298430066708) (lf 6107586579) (lf 6107586579)) (lf 2056419)) (node (node (lf 981886983751221386) (lf 837756396002066460) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8120639543) (lf 1130506872911527992) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357961242) (lf 7969840201240773361690) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1139548161054703836))) (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 112161863598126) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161584323) (lf 7305703363693911605260) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 990893079400251448) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552868493) (lf 3309929) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 1135026961187029076) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504331) (lf 7010591488410552565774) (lf 14698504331) (lf 14698504331)) (lf 7315497005)) (node (node (lf 100615985504407) (lf 12214919222) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685090995) (lf 1022401787874983958) (lf 12685090995) (lf 12685090995)) (node (lf 48934106587159) (lf 693636812295585814) (lf 48934106587159) (lf 48934106587159)) (lf 2040053)) (node (node (lf 17044242358287) (lf 927853678659469340) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550600218) (lf 124807186874428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 972862188216320026) (lf 53332555816989) (lf 53332555816989)) (lf 3449251))) (node (node (node (lf 581639) (lf 3440973) (lf 581639) (lf 581639)) (node (lf 11342766245) (lf 119858981978166) (lf 11342766245) (lf 11342766245)) (node (lf 1026930679425286276) (lf 7305757406889440149516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 882809986878046270) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3424633) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 123159932829786) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 8117459183229922230286) (lf 130306960629901) (lf 130306960629901)) (lf 1958095)) (node (node (lf 5973155865) (lf 119855827861588) (lf 5973155865) (lf 5973155865)) (node (lf 1098981675520901268) (lf 1044959918186889238) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1108004270019068054) (lf 7305757412386998288406) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16577650871)) (node (node (lf 10671546511) (lf 14362001436) (lf 10671546511) (lf 10671546511)) (node (lf 4094124061) (lf 1130522267014070342) (lf 4094124061) (lf 4094124061)) (node (lf 68725718491165) (lf 8117396146029278461990) (lf 68725718491165) (lf 68725718491165)) (lf 3211535))) (node (node (node (lf 1384581) (lf 3490133) (lf 1384581) (lf 1384581)) (node (lf 3959775243) (lf 125356808634426) (lf 3959775243) (lf 3959775243)) (node (lf 8486466154191170060422) (lf 891789698342109196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016073) (lf 972885277960503364) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187983) (lf 94567060045852) (lf 1187983) (lf 1187983)) (node (lf 8781442908838841073806) (lf 124807858315334) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 693635711844433940) (lf 131405532684431) (lf 131405532684431)) (lf 974947)) (node (node (lf 50031738724379) (lf 15033491552) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 1022420480646676518) (lf 105015777091751) (lf 105015777091751)) (node (lf 103972048137830297449857048) (lf 8117306067439661121562) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1121531563521933496)) (node (node (lf 3422855203) (lf 100066161770526) (lf 3422855203) (lf 3422855203)) (node (lf 4228341807) (lf 7969660049559096819724) (lf 4228341807) (lf 4228341807)) (node (lf 52232641437727) (lf 855780691592855600) (lf 52232641437727) (lf 52232641437727)) (lf 3473693)))) (node (node (node (node (lf 548883) (lf 3408175) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 117659287601196) (lf 56628540153895) (lf 56628540153895)) (node (lf 516153) (lf 7969687071156861091852) (lf 516153) (lf 516153)) (node (lf 811043) (lf 7969849224932702535736) (lf 811043) (lf 811043))) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 136353133035596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 8117306060842591354894) (lf 1663051) (lf 1663051)) (lf 1958059)) (node (node (lf 1220629) (lf 94563637493765) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 1022418280012775438) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 8117450179329202356244) (lf 14698569923) (lf 14698569923)) (lf 1859763)) (node (node (lf 33537051025421) (lf 918828887084204060) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416639145) (lf 1022425979412856888) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 855768596964950042) (lf 121510733439179) (lf 121510733439179)) (lf 9335178535360133824700))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707362447494) (lf 119858445107246) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8338874188302428700867) (lf 792710506539778060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 8117423179721670639676) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891648401540) (lf 3457387) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6936768500368374268044) (lf 15301640276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 828740403070435342) (lf 44535388872717) (lf 44535388872717)) (lf 1941677)) (node (node (lf 118209782145171) (lf 112155823800325) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685041813) (lf 1022420479572934678) (lf 12685041813) (lf 12685041813)) (node (lf 52232641372183) (lf 8117315072439892623382) (lf 52232641372183) (lf 52232641372183)) (lf 2023543)) (node (node (lf 52228882915343) (lf 1117004865827602460) (lf 52228882915343) (lf 52228882915343)) (node (lf 105016045559963) (lf 1130524465366270012) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605901) (lf 7010510435711887654948) (lf 68725718605901) (lf 68725718605901)) (lf 3383707))) (node (node (node (lf 1630343) (lf 3440975) (lf 1630343) (lf 1630343)) (node (lf 11879653541) (lf 136351656640566) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 846753702068322316) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 990896377800818750) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7600770206283894702214) (lf 3219847) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155307) (lf 138553095848026) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062970472097464460) (lf 972855591146553358) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16040714415)) (node (node (lf 14563877015) (lf 1135024762902249558) (lf 14563877015) (lf 14563877015)) (node (lf 1499191) (lf 1130506870898262042) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7969849206241004863510) (lf 1777753) (lf 1777753)) (lf 8121147481)) (node (node (lf 105014032031895) (lf 1026943867054456860) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570860061) (lf 6936615359831718608908) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 8117414160427787976742) (lf 139103322218701) (lf 139103322218701)) (lf 3195157))) (node (node (node (lf 1646737) (lf 3490135) (lf 1646737) (lf 1646737)) (node (lf 11611234443) (lf 138550948364346) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 8117540246923703418892) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 972886377472131142) (lf 893027) (lf 893027))) (node (node (lf 1450129) (lf 119852807454725) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 1022418279878557708) (lf 1450033) (lf 1450033)) (node (lf 130855776862350) (lf 8117315071340380995604) (lf 130855776862350) (lf 130855776862350)) (lf 811059)) (node (node (lf 50031738707987) (lf 15301927012) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642841239) (lf 1022424878693253158) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043081) (lf 792718202181648410) (lf 136903762043081) (lf 136903762043081)) (lf 1121530463204868280)) (node (node (lf 12013854883) (lf 113260301500446) (lf 12013854883) (lf 12013854883)) (node (lf 4228243487) (lf 6051207673089068548108) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 7305793455477668479024) (lf 1843297) (lf 1843297)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 125355869110316) (lf 96218610196643) (lf 96218610196643)) (node (lf 499761) (lf 747674509326467084) (lf 499761) (lf 499761)) (node (lf 1859747) (lf 882806687403638840) (lf 1859747) (lf 1859747))) (node (node (lf 24740957888523) (lf 3457381) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915460059301) (lf 119860592590926) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 747675609777618958) (lf 13893214411) (lf 13893214411)) (lf 2056363)) (node (node (lf 10182981044251920580612) (lf 11543814188) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1532083) (lf 1130507969604599822) (lf 1532083) (lf 1532083)) (node (lf 51133264076821) (lf 81370169344020) (lf 51133264076821) (lf 51133264076821)) (lf 8389599349)) (node (node (lf 51129237020685) (lf 1135001672419213340) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614297241) (lf 972878681226281016) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126020867820241050) (lf 8560145018799807512602) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 211114555015264))) (node (node (node (lf 565253) (lf 3522881) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 136351119769646) (lf 3288670247) (lf 3288670247)) (node (lf 55531042054213) (lf 7305739392490930634764) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288199) (lf 882808887366418492) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81604190059559036492267526) (lf 3482023) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 16912449620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 7305766415188206534670) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980484301)) (node (node (lf 7896026202252887867526) (lf 13690830853) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16443220153) (lf 1022424877619511318) (lf 16443220153) (lf 16443220153)) (node (lf 103367511432038389123694614) (lf 792716003158392854) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7986798679)) (node (node (lf 52231030431767) (lf 13825064988) (lf 52231030431767) (lf 52231030431767)) (node (lf 105015911211163) (lf 990896378270679102) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057749) (lf 8117396144929766834212) (lf 68725987057749) (lf 68725987057749)) (lf 3260681))) (node (node (node (lf 79791760605869320014184452) (lf 3211601) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 1008908577555513402) (lf 15637815465) (lf 15637815465)) (node (lf 127007486189767) (lf 855760901323079692) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257833) (lf 8560262132181328658494) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 138553498501216) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 6789077440436839301140) (lf 44535523106831) (lf 44535523106831)) (lf 130857723297968)) (node (node (lf 1515673) (lf 1135026961925505114) (lf 1515673) (lf 1515673)) (node (lf 31339772698647) (lf 137999044821018) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 882787996645490710) (lf 53332287348809) (lf 53332287348809)) (lf 66527500640313)) (node (node (lf 15100797081) (lf 15301640220) (lf 15100797081) (lf 15100797081)) (node (lf 68723570745373) (lf 639588119208902668) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553297944780) (lf 855775194974240806) (lf 138553297944780) (lf 138553297944780)) (lf 3162391))) (node (node (node (lf 7379454317793767374980) (lf 3277145) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 1008918473160163404) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 5534689832924518449166) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 120952588042320) (lf 811083) (lf 811083))) (node (node (lf 1812127763) (lf 229383) (lf 1812127763) (lf 1812127763)) (node (lf 3288702993) (lf 1022425976460066828) (lf 3288702993) (lf 3288702993)) (node (lf 101553310987325458780586000) (lf 792714904586289172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2056437)) (node (node (lf 120407194820747) (lf 16643981317) (lf 120407194820747) (lf 120407194820747)) (node (lf 9076653869361651925158) (lf 1044959919260631078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454570696) (lf 6936804518712649908250) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1007675)) (node (node (lf 55528357437477) (lf 123155906297886) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911309487) (lf 6936651388628737638412) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018385) (lf 882802290296651824) (lf 53332690018385) (lf 53332690018385)) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 138550008840236) (lf 127005875314855) (lf 127005875314855)) (node (lf 4765294659) (lf 6789194529629104635916) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 990893079265935416) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 136353267253326) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 7305703364793423233038) (lf 13893198019) (lf 13893198019)) (lf 7315693645)) (node (node (lf 84022336846697872777953286) (lf 11678031918) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 1022420479438716948) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632852) (lf 6493947550754970746902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389566549)) (node (node (lf 10478164998020038606860) (lf 12214255644) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1531963) (lf 1022421581634715708) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 891797394923503642) (lf 1810525) (lf 1810525)) (lf 3260675))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 3825541157) (lf 112162400469046) (lf 3825541157) (lf 3825541157)) (node (lf 125907840311491) (lf 828739303558807564) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 103360401899580) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 96216999387275) (lf 3473779) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189316623) (lf 126458199326806) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 855762000834707470) (lf 121509793849485) (lf 121509793849485)) (lf 7449927759)) (node (node (lf 3825410071) (lf 1135020364855738446) (lf 3825410071) (lf 3825410071)) (node (lf 12684927125) (lf 137998776270870) (lf 12684927125) (lf 12684927125)) (node (lf 119311441649815) (lf 7010591492808599076886) (lf 119311441649815) (lf 119311441649815)) (lf 16712130775)) (node (node (lf 10551960982613777399822) (lf 126450682986524) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224218816401005428890) (lf 1022425980218163268) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725987057693) (lf 6936768496512700645414) (lf 68725987057693) (lf 68725987057693)) (lf 3244301))) (node (node (node (lf 1384583) (lf 3342673) (lf 1384583) (lf 1384583)) (node (lf 3020251171) (lf 9298140900131284402234) (lf 3020251171) (lf 3020251171)) (node (lf 127008023044291) (lf 882782499087351820) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241481) (lf 891820484667686980) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288473613) (lf 3383707) (lf 3288473613) (lf 3288473613)) (node (lf 105015105872015) (lf 138553766936676) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 6493947549655459119124) (lf 52232104501263) (lf 52232104501263)) (lf 15839592624)) (node (node (lf 32437673631771) (lf 14630838362) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123407855654) (lf 1022424878559035428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865689) (lf 8117540252421261557782) (lf 66526426865689) (lf 66526426865689)) (lf 136905641238745)) (node (node (lf 15033680016) (lf 16912449564) (lf 15033680016) (lf 15033680016)) (node (lf 16980091053) (lf 6789068428839538032652) (lf 16980091053) (lf 16980091053)) (node (lf 53332690001999) (lf 8117396151526836600880) (lf 53332690001999) (lf 53332690001999)) (lf 3293463))) (node (node (node (lf 1812062219) (lf 3440987) (lf 1812062219) (lf 1812062219)) (node (lf 24741897609229) (lf 117661435084876) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047159881) (lf 7010438366023221690382) (lf 7047159881) (lf 7047159881)) (lf 1958125)) (node (node (lf 12013707411) (lf 981871589245796382) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 1130522263121756172) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 7010609506107596963860) (lf 5839167571) (lf 5839167571)) (lf 2056439)) (node (node (lf 837756402512576650) (lf 16912449541) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9076653868811560468630) (lf 1022421580829409328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454455960) (lf 7969822186842263846938) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2072701)) (node (node (lf 11611185315) (lf 138549069316126) (lf 11611185315) (lf 11611185315)) (node (lf 105015844192430) (lf 675616915288408076) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510321753) (lf 990888681219424304) (lf 6510321753) (lf 6510321753)) (lf 3309863))))) (node (node (node (node (node (lf 286731) (lf 3506477) (lf 286731) (lf 286731)) (node (lf 15369347237) (lf 112161729380396) (lf 15369347237) (lf 15369347237)) (node (lf 4228358193) (lf 6789095450437302304780) (lf 4228358193) (lf 4228358193)) (node (lf 827491) (lf 7010609525898806263864) (lf 827491) (lf 827491))) (node (node (lf 10403045515) (lf 3244383) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 123158993305676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 7010456380421731205134) (lf 15638012101) (lf 15638012101)) (lf 1958115)) (node (node (lf 12013756563) (lf 837764092583575557) (lf 12013756563) (lf 12013756563)) (node (lf 797232803100295312) (lf 1130485979371716622) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698602707) (lf 7969849205141493235732) (lf 14698602707) (lf 14698602707)) (lf 2056403)) (node (node (lf 15944730714125) (lf 1134993975837704220) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279136297) (lf 1022421581366280248) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357895706) (lf 8117414153830718210074) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1139548161054703804))) (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 113261375242286) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13624729795) (lf 792710505600253964) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 7231979464182001549372) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 774698310208405636) (lf 3359083) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884133) (lf 14630469716) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043708269824413548682) (lf 7305739393590442262542) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1941733)) (node (node (lf 118208171548823) (lf 12483338298) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416606373) (lf 1130488178931875862) (lf 12416606373) (lf 12416606373)) (node (lf 52232775721031) (lf 6936714444521079078934) (lf 52232775721031) (lf 52232775721031)) (lf 16980549861)) (node (node (lf 34636696870935) (lf 112155823800348) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178115550791936065562) (lf 138001326407740) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398294605) (lf 990876586725834778) (lf 51133398294605) (lf 51133398294605)) (lf 3482023))) (node (node (node (lf 1171591) (lf 3457357) (lf 1171591) (lf 1171591)) (node (lf 11879653543) (lf 123157516910646) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878448541828) (lf 846753701128798220) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755045) (lf 891817185193279550) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 113810124955787) (lf 3449251) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169870) (lf 125358956118106) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464516) (lf 891790797853736974) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1958063)) (node (node (lf 10268893333) (lf 688133) (lf 10268893333) (lf 10268893333)) (node (lf 1098979476094877844) (lf 1022408385213284378) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9076770979996205891734) (lf 7969840199041750106134) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1117028512710705334)) (node (node (lf 12819095703) (lf 1008926169741606940) (lf 12819095703) (lf 12819095703)) (node (lf 8389107771) (lf 1044959922616074328) (lf 8389107771) (lf 8389107771)) (node (lf 123709890977997) (lf 7010609516003201613862) (lf 123709890977997) (lf 123709890977997)) (lf 3244303))) (node (node (node (lf 1646725) (lf 3408215) (lf 1646725) (lf 1646725)) (node (lf 11745468587) (lf 126456320278586) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489772093574) (lf 972854491232206860) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712016041) (lf 8560262135479863541828) (lf 16712016041) (lf 16712016041))) (node (node (lf 11879456911) (lf 113258757996572) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651726) (lf 1022398488668962828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130855776895174) (lf 7969687075554907602964) (lf 130855776895174) (lf 130855776895174)) (lf 974931)) (node (node (lf 32437673615379) (lf 15301640197) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015777091735) (lf 1130506871703568422) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509769) (lf 8117315074638915878938) (lf 123709622509769) (lf 123709622509769)) (lf 1121531563521802424)) (node (node (lf 11208532131) (lf 9297996769550045495326) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 8117234002149041668108) (lf 4228341791) (lf 4228341791)) (node (lf 12913153249393756520478) (lf 7969849220534656024624) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3490077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 119858310889516) (lf 56628540203047) (lf 56628540203047)) (node (lf 516145) (lf 8117261023746805940236) (lf 516145) (lf 516145)) (node (lf 1876195) (lf 8117423177522647384120) (lf 1876195) (lf 1876195))) (node (node (lf 13624369291) (lf 3514795) (lf 13624369291) (lf 13624369291)) (node (lf 97318390292645) (lf 138552156323916) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 6936723447322287325198) (lf 5302231115) (lf 5302231115)) (lf 1859787)) (node (node (lf 46731190509587) (lf 981879282806915077) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959840803) (lf 1130504671069667342) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 8117459186528457113620) (lf 14698569875) (lf 14698569875)) (lf 1728691)) (node (node (lf 51129237069837) (lf 927836086473162780) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416639129) (lf 1130512370469748792) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 7969849208440028119066) (lf 121510733439131) (lf 121510733439131)) (lf 1024121))) (node (node (node (lf 106501) (lf 3350935) (lf 106501) (lf 106501)) (node (lf 8486322024707295297670) (lf 123156980039726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 6936804511016068513804) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 855787289602146364) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1171471) (lf 3506539) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 15435874388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140365) (lf 7010609502809062080526) (lf 51132727140365) (lf 51132727140365)) (lf 16980484325)) (node (node (lf 118209782210711) (lf 112159246417996) (lf 118209782210711) (lf 118209782210711)) (node (lf 12013838485) (lf 1130506870629826582) (lf 12013838485) (lf 12013838485)) (node (lf 103367511432038939215151174) (lf 747680007824130070) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147495)) (node (node (lf 52231030431771) (lf 1135019264605519900) (lf 52231030431771) (lf 52231030431771)) (node (lf 103916399648939) (lf 1044959920737026108) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 8117315080136474017828) (lf 51133398229021) (lf 51133398229021)) (lf 3178761))) (node (node (node (lf 204817) (lf 3457359) (lf 204817) (lf 204817)) (node (lf 12416524453) (lf 138550679928886) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 855760900383555596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659625) (lf 104459913527358) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 125359358771296) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062970472097415308) (lf 990869989656068110) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16040927409)) (node (node (lf 1253525) (lf 14362386518) (lf 1253525) (lf 1253525)) (node (lf 31339772796967) (lf 1022421579353014298) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348821) (lf 8117423158830949711894) (lf 53332287348821) (lf 53332287348821)) (lf 8121032793)) (node (node (lf 105014032031887) (lf 1035951066443415580) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094009373) (lf 7010402336126691033100) (lf 4094009373) (lf 4094009373)) (node (lf 123160135155916) (lf 7231979452087373643814) (lf 123160135155916) (lf 123160135155916)) (lf 3227925))) (node (node (node (lf 1384601) (lf 3178841) (lf 1384601) (lf 1384601)) (node (lf 11745452195) (lf 7896134317226884448332) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 972854491634925580) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 990900775981645894) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 125351036682245) (lf 1204243) (lf 1204243)) (node (lf 3288719405) (lf 1130504670935449612) (lf 3288719405) (lf 3288719405)) (node (lf 1071970524325265550) (lf 7231916391796985692180) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 679987)) (node (node (lf 102815008776339) (lf 1135033558995271782) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 1022425978204897318) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043033) (lf 7969786158045244817434) (lf 136903762043033) (lf 136903762043033)) (lf 2056315)) (node (node (lf 8338730055520019054755) (lf 10603888670) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576148527) (lf 6124994649384040972300) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690051161) (lf 882802289357127728) (lf 53332690051161) (lf 53332690051161)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 126455380754476) (lf 127004935774371) (lf 127004935774371)) (node (lf 466993) (lf 7969741114352389636108) (lf 466993) (lf 466993)) (node (lf 1876069) (lf 8117450199120411656248) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 3506533) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 123159127523406) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 6936768483318561112078) (lf 13758980291) (lf 13758980291)) (lf 1663147)) (node (node (lf 83572884127876) (lf 11543085063) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466531) (lf 1022425976594284558) (lf 1466531) (lf 1466531)) (node (lf 48933972254741) (lf 8117540251321749930004) (lf 48933972254741) (lf 48933972254741)) (lf 8121131109)) (node (node (lf 51131384569877) (lf 11543085084) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622825) (lf 1022435875017654328) (lf 16711622825) (lf 16711622825)) (node (lf 1126020867820175514) (lf 8117450182627737239578) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3162371))) (node (node (node (lf 1155205) (lf 3547567) (lf 1155205) (lf 1155205)) (node (lf 3825541159) (lf 138550143057966) (lf 3825541159) (lf 3825541159)) (node (lf 55531042086981) (lf 828739302619283468) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 7969885255928744820796) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370651179753903570950) (lf 3359091) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707709976289488437388) (lf 119861129461846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 855761999895183374) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16980484269)) (node (node (lf 7896026205551489900678) (lf 13691297868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416491669) (lf 1022425977131155478) (lf 12416491669) (lf 12416491669)) (node (lf 119311441748167) (lf 8117360108436166410262) (lf 119311441748167) (lf 119311441748167)) (lf 7986798647)) (node (node (lf 52231030431759) (lf 117653516222492) (lf 52231030431759) (lf 52231030431759)) (node (lf 9224227824150620029098) (lf 1130524465500487742) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767837) (lf 8117414159328276348964) (lf 53332555767837) (lf 53332555767837)) (lf 3293449))) (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (node (lf 15637881001) (lf 12482936890) (lf 15637881001) (lf 15637881001)) (node (lf 127008023060679) (lf 7305793435686459179020) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 990896377935134782) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140973581) (lf 3473789) (lf 1140973581) (lf 1140973581)) (node (lf 131404458762415) (lf 126459138850916) (lf 131404458762415) (lf 131404458762415)) (node (lf 61029271347279) (lf 7010438369321756573716) (lf 61029271347279) (lf 61029271347279)) (lf 130857723297968)) (node (node (lf 1777817) (lf 14630469637) (lf 1777817) (lf 1777817)) (node (lf 34638307680295) (lf 1044959918455324698) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769431) (lf 891795195900248086) (lf 66526963769431) (lf 66526963769431)) (lf 113643491687329514818043960)) (node (node (lf 15100797073) (lf 15435874332) (lf 15100797073) (lf 15100797073)) (node (lf 12685107373) (lf 5534689831825006821388) (lf 12685107373) (lf 12685107373)) (node (lf 138553499295948) (lf 972868785286086694) (lf 138553499295948) (lf 138553499295948)) (lf 3211543))) (node (node (node (lf 1138699) (lf 3342681) (lf 1138699) (lf 1138699)) (node (lf 12550758539) (lf 1117004865827668044) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 8117234003248553295886) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 990910671586295896) (lf 811051) (lf 811051))) (node (node (lf 3422740499) (lf 1105948) (lf 3422740499) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 137998105182220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502259728) (lf 6936804515414115024916) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007267)) (node (node (lf 120409073901723) (lf 16644087928) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925142) (lf 1022418282294476848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 7010591495007622332442) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2072827)) (node (node (lf 10773096719422698307588) (lf 125354929586206) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 105015911309471) (lf 7010438364923710062604) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338137) (lf 891809488611885104) (lf 6510338137) (lf 6510338137)) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 7600878309163263246382) (lf 100617059360931) (lf 100617059360931)) (node (lf 97322144410151951708749891) (lf 6936768482219049484300) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076771388835266596) (lf 101161378644024) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81000833945388945089052676) (lf 3457383) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 138552290541646) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698537163) (lf 792711605111881742) (lf 14698537163) (lf 14698537163)) (lf 7315693613)) (node (node (lf 84023517438318590189256710) (lf 11678048302) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 1022421578950361108) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 6789095455934860443670) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7852564565)) (node (node (lf 85837127663780156267462668) (lf 1116994970222805020) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638576115755) (lf 1022424880169648188) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332555817045) (lf 990876586591518746) (lf 53332555817045) (lf 53332555817045)) (lf 3293443))) (node (node (node (lf 122887) (lf 3260743) (lf 122887) (lf 122887)) (node (lf 7046766629) (lf 113261912113206) (lf 7046766629) (lf 7046766629)) (node (lf 125907840344261) (lf 8560117989505461846028) (lf 125907840344261) (lf 125907840344261)) (node (lf 8781695141208057757862) (lf 8117540273311982485564) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 96217938927759) (lf 3506547) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994319) (lf 136353804124246) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629957) (lf 7305793436785970806798) (lf 130306960629957) (lf 130306960629957)) (lf 7449927727)) (node (node (lf 5972893719) (lf 13825515598) (lf 5972893719) (lf 5972893719)) (node (lf 16443220133) (lf 1130524462816133142) (lf 16443220133) (lf 16443220133)) (node (lf 135804250415255) (lf 8117396137233185439766) (lf 135804250415255) (lf 135804250415255)) (lf 16712130743)) (node (node (lf 10671579287) (lf 136347495596060) (lf 10671579287) (lf 10671579287)) (node (lf 9224227823600260169882) (lf 124807857963078) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556749) (lf 8117360117232259432486) (lf 68725718556749) (lf 68725718556749)) (lf 3260685))) (node (node (node (lf 1646727) (lf 3375445) (lf 1646727) (lf 1646727)) (node (lf 3959791659) (lf 119859250413626) (lf 3959791659) (lf 3959791659)) (node (lf 127008023109831) (lf 891789697402585100) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241449) (lf 972885277557784644) (lf 15638241449) (lf 15638241449))) (node (node (lf 5435957261) (lf 3244417) (lf 5435957261) (lf 5435957261)) (node (lf 131403384938639) (lf 136354877866086) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 6789095454835348815892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 958563)) (node (node (lf 50029859676187) (lf 15033171973) (lf 50029859676187) (lf 50029859676187)) (node (lf 93696104730989123407855638) (lf 1044959919126413348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103971162662587912732344344) (lf 972859989193064470) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 136905641238713)) (node (node (lf 15033630864) (lf 9297933719155262193694) (lf 15033630864) (lf 15033630864)) (node (lf 138551150198956) (lf 6936642381429482881036) (lf 138551150198956) (lf 138551150198956)) (node (lf 52232909938767) (lf 828759094768107568) (lf 52232909938767) (lf 52232909938767)) (lf 3326231))) (node (node (node (lf 9597722763) (lf 3473755) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 8265123241897275113548) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 7305586271203111387150) (lf 13490512069) (lf 13490512069)) (lf 1941731)) (node (node (lf 14161191059) (lf 1035914784774340638) (lf 14161191059) (lf 14161191059)) (node (lf 11879702697) (lf 1130524462145044492) (lf 11879702697) (lf 11879702697)) (node (lf 6107603027) (lf 7969840197942238478356) (lf 6107603027) (lf 6107603027)) (lf 2023651)) (node (node (lf 981871590588432522) (lf 16912523388) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1515577) (lf 1130507971886301232) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 8117396139432208695322) (lf 1794139) (lf 1794139)) (lf 8389566557)) (node (node (lf 15369281699) (lf 95669054717996) (lf 15369281699) (lf 15369281699)) (node (lf 105015844192414) (lf 7969669056758351577100) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510288977) (lf 96763332132912) (lf 6510288977) (lf 6510288977)) (lf 3375405))))) (node (node (node (node (node (lf 548875) (lf 3522861) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 113261241024556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516157) (lf 6936669403027247153164) (lf 516157) (lf 516157)) (node (lf 843875) (lf 7969840217733447778360) (lf 843875) (lf 843875))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 125358016593996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 8117261024846317568014) (lf 15638143177) (lf 15638143177)) (lf 2056431)) (node (node (lf 14161240211) (lf 918828890909671468) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1130488178395004942) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 8117423157731438084116) (lf 14430134467) (lf 14430134467)) (lf 2056371)) (node (node (lf 33537051025429) (lf 10603446300) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639529) (lf 1130507972423172152) (lf 8120639529) (lf 8120639529)) (node (lf 104576584816600607743361050) (lf 7231979445490303877146) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1139548161054572732))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 11677630510) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161600707) (lf 7969786150348663422988) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 855787288662622268) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 918813498284261508) (lf 3391851) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739076749) (lf 1135030259721961556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 828740402130911246) (lf 1679437) (lf 1679437)) (lf 2072813)) (node (node (lf 100615985488019) (lf 12482723847) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416606357) (lf 1022413882503069718) (lf 12416606357) (lf 12416606357)) (node (lf 52232775720983) (lf 738672808569372694) (lf 52232775720983) (lf 52232775720983)) (lf 2072821)) (node (node (lf 52228882915351) (lf 981896874993221660) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124557991190806554) (lf 1022435875286089788) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605909) (lf 8560280126788628873242) (lf 68725718605909) (lf 68725718605909)) (lf 3514795))) (node (node (node (lf 1237127) (lf 3490125) (lf 1237127) (lf 1237127)) (node (lf 12416524455) (lf 125356540198966) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878649892996) (lf 7969840193544191967244) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282196222757233557544) (lf 891817186132803646) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 113811198828687) (lf 3473785) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943849737030778894) (lf 126458467762266) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990904631520952460) (lf 990869989521752078) (lf 990904631520952460) (lf 990904631520952460)) (lf 16040911055)) (node (node (lf 1253527) (lf 1089620) (lf 1253527) (lf 1253527)) (node (lf 1098981675118133396) (lf 1022418280818081818) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1108004270018969750) (lf 8117414151631694954518) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2039929)) (node (node (lf 12819095695) (lf 1135026961187029020) (lf 12819095695) (lf 12819095695)) (node (lf 33539064438813) (lf 5534662810227242549260) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218715) (lf 7231970444888118886438) (lf 139103322218715) (lf 139103322218715)) (lf 3260687))) (node (node (node (lf 1253521) (lf 3424599) (lf 1253521) (lf 1253521)) (node (lf 11611234467) (lf 9298276008120105762874) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 990868890010124300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 990899676470018116) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1187981) (lf 5637373957) (lf 1187981) (lf 1187981)) (node (lf 8781505959783715618958) (lf 1022399588180606988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071970524325265550) (lf 8117261028144852451348) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 974899)) (node (node (lf 32437673615371) (lf 15301910628) (lf 32437673615371) (lf 32437673615371)) (node (lf 135802505339063) (lf 1022421580158320678) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930391) (lf 6789194537325686030362) (lf 136904298930391) (lf 136904298930391)) (lf 9187586568371679461560)) (node (node (lf 11476967587) (lf 102265185058846) (lf 11476967587) (lf 11476967587)) (node (lf 4228309039) (lf 666609716973174796) (lf 4228309039) (lf 4228309039)) (node (lf 12913153249393756454942) (lf 8117423173124600873008) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522845)))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 9298167914032467279916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094107697) (lf 693631314737446924) (lf 4094107697) (lf 4094107697)) (node (lf 1892579) (lf 855785090578890808) (lf 1892579) (lf 1892579))) (node (node (lf 7453250302387237781643) (lf 3375461) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 13825114190) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107537483) (lf 7010510423617259749390) (lf 6107537483) (lf 6107537483)) (lf 1859755)) (node (node (lf 10182728842672787832836) (lf 1135001672419213319) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959840787) (lf 1130506870092955662) (lf 3959840787) (lf 3959840787)) (node (lf 981902380672499858) (lf 891794096388620308) (lf 981902380672499858) (lf 981902380672499858)) (lf 9224480056518695862450)) (node (node (lf 51131384569883) (lf 94563637493788) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622839) (lf 124806918438968) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 8117423161029972967450) (lf 121510733373595) (lf 121510733373595)) (lf 1024097))) (node (node (node (lf 172037) (lf 3375425) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 125356003328046) (lf 1384489) (lf 1384489)) (node (lf 46734412128323) (lf 7010591487311040937996) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118798886) (lf 882808886426894396) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 43433863553039) (lf 3539307) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707655931444491223180) (lf 1135043453861691476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458639373) (lf 8117414147233648443406) (lf 51132458639373) (lf 51132458639373)) (lf 15906676941)) (node (node (lf 6715326495144419672198) (lf 1026932871938015237) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685090981) (lf 1022421579084578838) (lf 12685090981) (lf 12685090981)) (node (lf 103367511432038939215151126) (lf 6936768487716607623190) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147479)) (node (node (lf 34636696838159) (lf 13690830876) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399648923) (lf 1022424880303865918) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 8117360116132747804708) (lf 68725718605853) (lf 68725718605853)) (lf 3211529))) (node (node (node (lf 335889) (lf 3490127) (lf 335889) (lf 335889)) (node (lf 15637749925) (lf 112162668904506) (lf 15637749925) (lf 15637749925)) (node (lf 118210990497987) (lf 7969849200743446724620) (lf 118210990497987) (lf 118210990497987)) (node (lf 16712016103) (lf 8117540274411494113342) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574581174406) (lf 3391869) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155303) (lf 126458870415456) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695823) (lf 1044913185855619086) (lf 1695823) (lf 1695823)) (lf 15906709681)) (node (node (lf 12416393365) (lf 14362402902) (lf 12416393365) (lf 12416393365)) (node (lf 34638441930791) (lf 1130507970409906202) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426882133) (lf 855766398881218582) (lf 66526426882133) (lf 66526426882133)) (lf 8121032761)) (node (node (lf 105014031999119) (lf 1135030259721961500) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107757) (lf 7969633027961332547596) (lf 8389107757) (lf 8389107757)) (node (lf 138553499295962) (lf 7969849215037097885734) (lf 138553499295962) (lf 138553499295962)) (lf 3277077))) (node (node (node (lf 1646745) (lf 3211609) (lf 1646745) (lf 1646745)) (node (lf 12550791339) (lf 113263388508236) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 8560262104693537964044) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 118753564754000) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 229381) (lf 1543675923) (lf 1543675923)) (node (lf 3288719401) (lf 1022420478901846028) (lf 3288719401) (lf 3288719401)) (node (lf 44535523156041) (lf 792714903646765076) (lf 44535523156041) (lf 44535523156041)) (lf 111830139851395718072385586)) (node (node (lf 120407194820755) (lf 15436128358) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322647) (lf 1130512369261789222) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930377) (lf 8117360110635189665818) (lf 136904298930377) (lf 136904298930377)) (lf 1024123)) (node (node (lf 1351717) (lf 117658348077086) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 6493929530858903093260) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690051153) (lf 7969876242132420296752) (lf 53332690051153) (lf 53332690051153)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 9298276000423524368428) (lf 100617059377319) (lf 100617059377319)) (node (lf 1441185969646010416) (lf 8117315066942334484492) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731139018789) (lf 891813886658396216) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42334217707533) (lf 3359079) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460059277) (lf 125358150811726) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698520779) (lf 7010555459613533536270) (lf 14698520779) (lf 14698520779)) (lf 9224444023323630321834)) (node (node (lf 1237015) (lf 11543830572) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 137998239514638) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400632900) (lf 972858889681436692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121131093)) (node (node (lf 51131384569869) (lf 11677319196) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622809) (lf 1130524465097834552) (lf 16711622809) (lf 16711622809)) (node (lf 9224362949183415074970) (lf 882790195668746266) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195139))) (node (node (node (lf 1220741) (lf 3490115) (lf 1220741) (lf 1220741)) (node (lf 7046766631) (lf 102266795671606) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 7969822179145682452492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 891816086621175868) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723237347941498886) (lf 3391859) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1433647) (lf 123159664394326) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 7969849201842958352398) (lf 121509793849541) (lf 121509793849541)) (lf 15906480301)) (node (node (lf 1253401) (lf 13691314252) (lf 1253401) (lf 1253401)) (node (lf 16443187365) (lf 1130512368188047382) (lf 16443187365) (lf 16443187365)) (node (lf 119311441748119) (lf 792716004097916950) (lf 119311441748119) (lf 119311441748119)) (lf 7986667575)) (node (node (lf 10551960965571011592206) (lf 119852807913500) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150620029082) (lf 138001460740158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057741) (lf 8117423166527531106340) (lf 68725987057741) (lf 68725987057741)) (lf 3326217))) (node (node (node (lf 1187975) (lf 3260753) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (node (lf 118211393151171) (lf 882782498147827724) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835915945) (lf 8560280146579838173246) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288473615) (lf 3506557) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 9298276031209849946212) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232238784527) (lf 8117243013746342936596) (lf 52232238784527) (lf 52232238784527)) (lf 15973843120)) (node (node (lf 14564139161) (lf 14630821978) (lf 14564139161) (lf 14564139161)) (node (lf 30239992635415) (lf 1022408385884373028) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 990874387568263190) (lf 66526963769429) (lf 66526963769429)) (lf 136905775456473)) (node (node (lf 10604445840) (lf 1135043453861691420) (lf 10604445840) (lf 10604445840)) (node (lf 16980091067) (lf 5682263784414951669772) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034775) (lf 990883183795601446) (lf 53332690034775) (lf 53332690034775)) (lf 3227927))) (node (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 1135019264605585484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973352521) (lf 666610816484802574) (lf 5973352521) (lf 5973352521)) (lf 614443)) (node (node (lf 10134659219) (lf 86870478979102) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526761) (lf 972854491970469900) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396644407632368042000) (lf 8117396136133673811988) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007251)) (node (node (lf 120409073868947) (lf 16643981319) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 1130504673351368752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570648) (lf 7231952423892539605018) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2056411)) (node (node (lf 10773348921001831055364) (lf 126454441230366) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105015911243935) (lf 7231799293808627335180) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510338129) (lf 891809489551409200) (lf 6510338129) (lf 6510338129)) (lf 3227943)))) (node (node (node (node (lf 1204363) (lf 3309881) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 100067235512366) (lf 127005338427555) (lf 127005338427555)) (node (lf 13356277955) (lf 7010555458514021908492) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 8117540271112959230008) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000834017446539126980612) (lf 3506535) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 14362001492) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 8117360104038119899150) (lf 13893197963) (lf 13893197963)) (lf 8389501005)) (node (node (lf 84023517546404981246148614) (lf 927841587856785462) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 1130524462681915412) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400518164) (lf 7010456384819777716246) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16980582645)) (node (node (lf 10478164998020038557708) (lf 1135009369000722460) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 94905178124558541550665770) (lf 1022425979681292348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817037) (lf 84668704227354) (lf 53332555817037) (lf 53332555817037)) (lf 3326211))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 3825606697) (lf 12214501430) (lf 3825606697) (lf 3825606697)) (node (lf 918844288368394372) (lf 7010609501709550452748) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076843046387410583718) (lf 972880879913992252) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (node (lf 25841409253391) (lf 138552827412566) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 882783597659455502) (lf 121509793800333) (lf 121509793800333)) (lf 7449731119)) (node (node (lf 3825410069) (lf 13825531982) (lf 3825410069) (lf 3825410069)) (node (lf 846777896962130068) (lf 124804636852246) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1108004270019068102) (lf 828744801116946454) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16577781975)) (node (node (lf 10671579279) (lf 138546787287068) (lf 10671579279) (lf 10671579279)) (node (lf 1548349) (lf 138001997496390) (lf 1548349) (lf 1548349)) (node (lf 51132995575837) (lf 792724800190939174) (lf 51132995575837) (lf 51132995575837)) (lf 3326221))) (node (node (node (lf 1187973) (lf 3424597) (lf 1187973) (lf 1187973)) (node (lf 3020251147) (lf 9298167921729048674362) (lf 3020251147) (lf 3020251147)) (node (lf 7896134315035445444742) (lf 7969885229540465754124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 107758448410692) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219409) (lf 1105925) (lf 5436219409) (lf 5436219409)) (node (lf 7010555477762724118670) (lf 138553901154406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644899552838074382) (lf 6936669407425293664276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 958547)) (node (node (lf 32437539397651) (lf 15033475168) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015777091763) (lf 1022413883576811558) (lf 105015777091763) (lf 105015777091763)) (node (lf 103972048106303450790821912) (lf 990874387702579222) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 136904835801273)) (node (node (lf 1335331) (lf 94568603549726) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 7231790286609372577804) (lf 1564735) (lf 1564735)) (node (lf 52232909938719) (lf 7010609521500759752752) (lf 52232909938719) (lf 52232909938719)) (lf 3375389))) (node (node (node (lf 10403029131) (lf 3490139) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350157) (lf 9298140910026889052236) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 675618014800035854) (lf 14564270279) (lf 14564270279)) (lf 2056429)) (node (node (lf 10403111059) (lf 1134993976576671774) (lf 10403111059) (lf 10403111059)) (node (lf 11879702673) (lf 124803965763596) (lf 11879702673) (lf 11879702673)) (node (lf 6107619411) (lf 8117414150532183326740) (lf 6107619411) (lf 6107619411)) (lf 2023635)) (node (node (lf 981886983952621714) (lf 16912449543) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825655849) (lf 1130524464560963632) (lf 3825655849) (lf 3825655849)) (node (lf 52232909905947) (lf 828747000140202010) (lf 52232909905947) (lf 52232909905947)) (lf 114852565098911132447113276)) (node (node (lf 11611218085) (lf 100067101294636) (lf 11611218085) (lf 11611218085)) (node (lf 105015844126878) (lf 8117243009348296425484) (lf 105015844126878) (lf 105015844126878)) (node (lf 12986944728738600517712) (lf 8117540266714912718896) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391789))))) (node (node (node (node (node (lf 286739) (lf 3359023) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 11543412780) (lf 1368103) (lf 1368103)) (node (lf 4228325425) (lf 7010456379322219577356) (lf 4228325425) (lf 4228325425)) (node (lf 811075) (lf 8117414170323392626744) (lf 811075) (lf 811075))) (node (node (lf 13624270987) (lf 3342687) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 126457528238156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874296258756) (lf 693632414249074702) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1958091)) (node (node (lf 7748434236364146507923) (lf 918828887084204039) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1130494775464869902) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 855765299369590804) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 51129237069845) (lf 837764092583575580) (lf 51129237069845) (lf 51129237069845)) (node (lf 11511308765289750265880) (lf 1022424879901212728) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584825607806998102042) (lf 7305766421785276301338) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1139548160517701820))) (node (node (node (lf 1597603) (lf 3506491) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 117659421818926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161633475) (lf 8117360102938608271372) (lf 14161633475) (lf 14161633475)) (node (lf 9003056068993060733092) (lf 7969849227131725791292) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918828891447050372) (lf 3441003) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304812884109) (lf 15033172052) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132727140421) (lf 8117396132835138928654) (lf 51132727140421) (lf 51132727140421)) (lf 1941709)) (node (node (lf 118208171532435) (lf 12483354682) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685041829) (lf 1022418280549646358) (lf 12685041829) (lf 12685041829)) (node (lf 48934106488855) (lf 6936723451720333836310) (lf 48934106488855) (lf 48934106488855)) (lf 2007269)) (node (node (lf 34636696870927) (lf 1008918473160097820) (lf 34636696870927) (lf 34636696870927)) (node (lf 105016045559979) (lf 1130522266342981692) (lf 105016045559979) (lf 105016045559979)) (node (lf 51133398294557) (lf 6936723459416915230756) (lf 51133398294557) (lf 51133398294557)) (lf 3547567))) (node (node (node (lf 1368199) (lf 3539277) (lf 1368199) (lf 1368199)) (node (lf 15637749927) (lf 126456051843126) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 8117414146134136815628) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 972881979022901310) (lf 15638257893) (lf 15638257893))) (node (node (lf 6420178585566483398790) (lf 3187075) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510375) (lf 136354072559706) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062962225558880396) (lf 78071634460686) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16040911023)) (node (node (lf 12416393367) (lf 1106004) (lf 12416393367) (lf 12416393367)) (node (lf 1098981675520786580) (lf 1022420479841370138) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1108003719927611542) (lf 846759199626461206) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8121147497)) (node (node (lf 87421577519247) (lf 14630469660) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860077) (lf 6789041407241773760524) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766861) (lf 7969840207837843128358) (lf 139103053766861) (lf 139103053766861)) (lf 3326223))) (node (node (node (lf 1384593) (lf 3473751) (lf 1384593) (lf 1384593)) (node (lf 12550774955) (lf 136351925076026) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 76972122832908) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 990900775847329862) (lf 909421) (lf 909421))) (node (node (lf 11879456909) (lf 9060384796) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959233624260750) (lf 792710506875322380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855776895118) (lf 693635712783958036) (lf 130855776895118) (lf 130855776895118)) (lf 811091)) (node (node (lf 50031738740763) (lf 15301640199) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802102669479) (lf 1130507971215212582) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509721) (lf 7231916395095520575514) (lf 123709622509721) (lf 123709622509721)) (lf 1121531562716496056)) (node (node (lf 11476983971) (lf 112160789856286) (lf 11476983971) (lf 11476983971)) (node (lf 4228309023) (lf 5682272791614206427148) (lf 4228309023) (lf 4228309023)) (node (lf 12913153249393488019486) (lf 855780692532379696) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 123156845821996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 499769) (lf 7231862344203410636812) (lf 499769) (lf 499769)) (node (lf 1859779) (lf 8560145035292481929272) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3424613) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 117661569302606) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107553867) (lf 8117315068041846112270) (lf 6107553867) (lf 6107553867)) (lf 2056395)) (node (node (lf 83418980732527781374738436) (lf 11543085061) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499315) (lf 1022421578547707918) (lf 1499315) (lf 1499315)) (node (lf 51133264076869) (lf 990873288056635412) (lf 51133264076869) (lf 51133264076869)) (lf 2007157)) (node (node (lf 33537050976269) (lf 1008900880973791260) (lf 33537050976269) (lf 33537050976269)) (node (lf 136901614297257) (lf 138001057972280) (lf 136901614297257) (lf 136901614297257)) (node (lf 1126020867820241098) (lf 855768597904474138) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 991329))) (node (node (node (lf 303109) (lf 3473729) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 126455514972206) (lf 2751782949) (lf 2751782949)) (node (lf 55531042021443) (lf 7231952416195958210572) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 8117450201319434911804) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488486540) (lf 16643981396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 846754801579950094) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906676909)) (node (node (lf 7895918115861830975622) (lf 1026932871938015239) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685090965) (lf 1130507970141470742) (lf 12685090965) (lf 12685090965)) (node (lf 103367511405016791359471638) (lf 7231916392896497319958) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121147447)) (node (node (lf 52228882882575) (lf 113255335444508) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399583387) (lf 1022435875420307518) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767885) (lf 6936804524210208047140) (lf 53332555767885) (lf 53332555767885)) (lf 3227913))) (node (node (node (lf 598057) (lf 3178833) (lf 598057) (lf 598057)) (node (lf 12416589993) (lf 113262180548666) (lf 12416589993) (lf 12416589993)) (node (lf 118211393167559) (lf 8117423153333391573004) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257865) (lf 972881979425620030) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600842271574514024582) (lf 3416479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524477583) (lf 136354475212896) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784583) (lf 6493929535256949604372) (lf 52232238784583) (lf 52232238784583)) (lf 15973843176)) (node (node (lf 14563877013) (lf 1026940568519524357) (lf 14563877013) (lf 14563877013)) (node (lf 34638441930775) (lf 1130524463084568602) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106603545) (lf 8117450180428713984022) (lf 48934106603545) (lf 48934106603545)) (lf 8120901689)) (node (node (lf 855771350710796430) (lf 15033171996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107741) (lf 8117206980551277395980) (lf 8389107741) (lf 8389107741)) (node (lf 1135030266232520908) (lf 8117423167627042734118) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3326229))) (node (node (node (lf 1646761) (lf 3227993) (lf 1646761) (lf 1646761)) (node (lf 11745452171) (lf 981896874993287244) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 990868890144440332) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 1044953867785797712) (lf 909355) (lf 909355))) (node (node (lf 1812111379) (lf 1089564) (lf 1812111379) (lf 1812111379)) (node (lf 3288703017) (lf 1022424876948422668) (lf 3288703017) (lf 3288703017)) (node (lf 53331750412365) (lf 8117360107336654782484) (lf 53331750412365) (lf 53331750412365)) (lf 2023669)) (node (node (lf 102815008776331) (lf 15436144742) (lf 102815008776331) (lf 102815008776331)) (node (lf 7010591510958326464662) (lf 137999850012710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930329) (lf 792718203121172506) (lf 136904298930329) (lf 136904298930329)) (lf 1007707)) (node (node (lf 55528357404707) (lf 119857371365406) (lf 55528357404707) (lf 55528357404707)) (node (lf 34638307647519) (lf 6789077436038792790028) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510338141) (lf 8117450194722365145136) (lf 6510338141) (lf 6510338141)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 136350985551916) (lf 127005338443943) (lf 127005338443943)) (node (lf 1597507) (lf 747674510265991180) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 891813887597920312) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 42334217805837) (lf 3408231) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 126457662455886) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 7231916388498450808846) (lf 13758980235) (lf 13758980235)) (lf 8389501029)) (node (node (lf 47832447049751) (lf 11677319173) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550856883) (lf 1044959917650018318) (lf 12550856883) (lf 12550856883)) (node (lf 102762089264516544363790356) (lf 990873288190951444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389566565)) (node (node (lf 10478164998020038606868) (lf 1008906378532012060) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1116994424628641944) (lf 1044959920468590648) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1126020317460381850) (lf 8117459189826991996954) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227907))) (node (node (node (lf 1351813) (lf 3342661) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 9298077847537477845046) (lf 3288670245) (lf 3288670245)) (node (lf 112713432342723) (lf 8117396131735627300876) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394310) (lf 990895278289190972) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370723245044590043142) (lf 3424627) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637904994343) (lf 125358687682646) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 8117423154432903200782) (lf 112713566560397) (lf 112713566560397)) (lf 1957999)) (node (node (lf 1677910037) (lf 963883579015348302) (lf 1677910037) (lf 1677910037)) (node (lf 16443187349) (lf 124804636737558) (lf 16443187349) (lf 16443187349)) (node (lf 135804250415303) (lf 6936804516513626652694) (lf 135804250415303) (lf 135804250415303)) (lf 16712130791)) (node (node (lf 10551960982613777399830) (lf 123151745450012) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150619963546) (lf 1044959920871243838) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555702301) (lf 990882084283973668) (lf 53332555702301) (lf 53332555702301)) (lf 3195149))) (node (node (node (lf 1253511) (lf 3293521) (lf 1253511) (lf 1253511)) (node (lf 3154485291) (lf 8265123232001670463546) (lf 3154485291) (lf 3154485291)) (node (lf 127007486173379) (lf 8117450174931155845132) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712016101) (lf 891820483728162884) (lf 16712016101) (lf 16712016101))) (node (node (lf 5435957263) (lf 3539325) (lf 5435957263) (lf 5435957263)) (node (lf 96218744414351) (lf 136354743648356) (lf 96218744414351) (lf 96218744414351)) (node (lf 43435743043599) (lf 675621314274443284) (lf 43435743043599) (lf 43435743043599)) (lf 15973810352)) (node (node (lf 1269787) (lf 14630469639) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 1022418281489170468) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 82469680971798) (lf 66526426865737) (lf 66526426865737)) (lf 136905775456441)) (node (node (lf 15033680024) (lf 16643981340) (lf 15033680024) (lf 15033680024)) (node (lf 139100906021037) (lf 6493920523659648335884) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690034767) (lf 6936804530807277813808) (lf 53332690034767) (lf 53332690034767)) (lf 3277079))) (node (node (node (lf 1812045835) (lf 3391835) (lf 1812045835) (lf 1812045835)) (node (lf 1417261) (lf 13690896460) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 5682272792713718054926) (lf 7047094345) (lf 7047094345)) (lf 109412288176133264657432618)) (node (node (lf 10403094675) (lf 963857190736281630) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526737) (lf 1022435872064864268) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 828743701605318676) (lf 1728595) (lf 1728595)) (lf 2007219)) (node (node (lf 120409073868939) (lf 16644104312) (lf 120409073868939) (lf 120409073868939)) (node (lf 9076653869361651826838) (lf 1130506872374657072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117012018962432152) (lf 828746999200677914) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2056379)) (node (node (lf 10773348923201055662084) (lf 136350046027806) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 105015642808479) (lf 7305586270103599759372) (lf 105015642808479) (lf 105015642808479)) (node (lf 53332555800657) (lf 972874282441506864) (lf 53332555800657) (lf 53332555800657)) (lf 3260711)))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 102266258800686) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624713411) (lf 7231916387398939181068) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 972878680890736696) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552835723) (lf 3539303) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577741) (lf 1008926169741606996) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 792711606051405838) (lf 14698504387) (lf 14698504387)) (lf 8389500973)) (node (node (lf 84023517546408279781031942) (lf 12214902838) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 1044959918052671508) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 8117261029244364079126) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 1302559) (lf 12482723868) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 1130512370738184252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 8117540254620284813338) (lf 68725987057755) (lf 68725987057755)) (lf 3416479))) (node (node (node (lf 319495) (lf 3375437) (lf 319495) (lf 319495)) (node (lf 7046897705) (lf 117659958689846) (lf 7046897705) (lf 7046897705)) (node (lf 8412634141899923931268) (lf 7231970430594467725324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 990895278423507004) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113811198713999) (lf 3375481) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770711055) (lf 9298167939321234718810) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 882783598598979598) (lf 130305886822541) (lf 130305886822541)) (lf 1958119)) (node (node (lf 5972893717) (lf 119852807913477) (lf 5972893717) (lf 5972893717)) (node (lf 1098981675520901284) (lf 137998776385558) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 972895731106496662) (lf 7010609507207108591638) (lf 972895731106496662) (lf 972895731106496662)) (lf 16577781943)) (node (node (lf 12819095707) (lf 688156) (lf 12819095707) (lf 12819095707)) (node (lf 4094124077) (lf 1022435875957178438) (lf 4094124077) (lf 4094124077)) (node (lf 68725718556701) (lf 6936804525309719674918) (lf 68725718556701) (lf 68725718556701)) (lf 3162383))) (node (node (node (lf 1253509) (lf 3473749) (lf 1253509) (lf 1253509)) (node (lf 3959808043) (lf 123157785346106) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 8117459182130410602508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 1044942872669454404) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9731956877) (lf 94560953008133) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 7010456383720266088468) (lf 113813078204559) (lf 113813078204559)) (lf 958515)) (node (node (lf 32437539397643) (lf 15033171975) (lf 32437539397643) (lf 32437539397643)) (node (lf 101717107957927) (lf 1022418281623388198) (lf 101717107957927) (lf 101717107957927)) (node (lf 103972048137830297584074776) (lf 1044917583902130198) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1121531563521933528)) (node (node (lf 2617548835) (lf 95668115193886) (lf 2617548835) (lf 2617548835)) (node (lf 4228341815) (lf 666609716033650700) (lf 4228341815) (lf 4228341815)) (node (lf 52232909873183) (lf 8117414165925346115632) (lf 52232909873183) (lf 52232909873183)) (lf 3440925))) (node (node (node (lf 11476770955) (lf 3539291) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 119860458373196) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 8117243010447808053262) (lf 15638012103) (lf 15638012103)) (lf 1941707)) (node (node (lf 12013723795) (lf 10604290078) (lf 12013723795) (lf 12013723795)) (node (lf 11879686313) (lf 137998105296908) (lf 11879686313) (lf 11879686313)) (node (lf 6107586627) (lf 846758100114833428) (lf 6107586627) (lf 6107586627)) (lf 2023603)) (node (node (lf 981886983952621706) (lf 16912539772) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 3825655833) (lf 1022420481854636088) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961290) (lf 7010609509406131847194) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 139104127525053)) (node (node (lf 125905692598437) (lf 9297996777246626889772) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015575691422) (lf 675616916227932172) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305049) (lf 972874282844225584) (lf 15101305049) (lf 15101305049)) (lf 3440941))))))
set_option maxRecDepth 524288 in
private def p31797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eca7daca9f0b7629ea7d9c5a90b4a29c27d8c043009213aa7d7c0ed02353eb62248acc9f573eac2ea85d7151d3eae54985db15693ea655985d915213e2e3428f8b0da93e967d28fa79f4e2a042d18aa49f4f166c2ce8a749f4b2afc53e85af15413e8e0a4812c9f430f845194f9f87be292a40cc8c310313e76157832d055922de46188b70dd93e663e1886f917a21ba3dfc8c70f7d3e2e7c08f8d1f32198c32686f90de23e2c3b14f9b913620927c5cf9b071a1ddc5348a3307c22b744bf8f8b14953e6e4bf82fd072a01c27cccf810cc63e344bf8f909f2f0fac5254f958e6214ac785862a90a321443dbc8c90f6d3e4e09583749f23054c7c7c0e900e12dd63428b7516ef195c3674b759f1a1a145ba8b77049e198c3684f8d8d0a3dde33086ce96ef1a1436a8f8f1f192dd67c78f770df21bc43b086630cc22dd45c084131f1a2dda5bacf8f0de21be43b086630cc210442078f8d16e93e3e7c886571f1d3e4637c86f10ebe05543b04f8f95b23e4c37c86f1072a1d8a7bbcf7715b23e447c786f90de21d8c7c9c56f0f1a2b2a7c7c6f10df23e443b086610cc63e3a7c5c20b1f153e461ca8f810cc2094c7c7cf770d0a1b547c6c0e91ef93e2e3bb83f91f151fae3f587ac9f1708a45b34f898ac21ec602887b110e13e167c287ae9f0f13d44378f85917a214a7c1c30100e13e0634286ce9eff010c17347ed917a1fb27bec96512d201c27bdc15500e105fe38186f91ef505f60bf801d02f93dee2b285409ef30a6c1ed4f778e021be439086570ec20cb43124f7585f23dce36182e29ee30e8441485869edf140c212845c9edb0de41b880fd028e04ba7b5c23703e53da618f831d1e3d20a6414883310fd21964618864909b222c4264ec38ee205842d58ec29ecf20cc414489b9162226a783c6771e0e20927b2c45b0c6d3d8e75688ca9e071dc41ef8f029d831dc41f181671ebe0e7c33a8ec09ec313f42ea857e9ebf0f8c73f4f5d9e361a52786c6051e193d6e07180c89eb311243154f578d4a1e0a754c5b70d42025c7544f55812e10cc2594f5391b220b27a8c49109853d3e24180709e9b19043674f4b8f62014240ec88510393d2669a84131a793d1e31986649e8b1a9c3674f438d861b52454c8a90ced3c863bb870b063a0c7c7908596919b1424014479f8f3e23327a0c3170f453cfe13686949e7b03142734f3b91b221d2782c45b03b115d63bb83171e0915c62b8806d0ae93ce63bb81731cf13cde05e83029e6b094418144d78eee135a2a2c74102560de229fc5450dfa14fa799c6c109c53cc636086949e5f127424c80288c5f18143174f2d8c1a1b1422d873d0c7d3cae2488f169e53091c12086249147183430882248f531ea44518676914b19dc16088a5119e2022793c77d0cee232c46c88a290fb090c16683028f4b1e9443e4877919e21da792c4a11e413c8e04581751e43127c0144f1f892e124c0144f1d804a05ea213c08b084e04140144f1b8c1e184401448439162210a78cc16b02de00a278bc6b51dbd3c5627d85a30afd2086062826d07ea0b8a3d1c74102560dca26bc1731d110b163028821104a1e7c3d18809112e22a416284d70c5d203e385854689af135c33b47a78f4e203a789c40d06b13c46405889991862262787c25f05813a1e74386769e1b11243174f0b913622c44334f098cee21ec783c8b111513c161f983b29e070c1c1ce4f0189f214aa77fc5030e8204ac2a34efd8a06151a77dc87511b2232a406c8b110193be611186c7044d3bde02382230d8e3b323d8c8af0f613bd618d870d02020dca1a3c41d08bd0cf619e86f7068d3bce07481da814700cc14d80a29de3140c2c840fb81f603e43864eef86220eca776c6c30152028c353808104de1a52775c30f06e5076639f81d89dd300dc13181e50cae0812773c63308fe3b6231ac60d0c6a1a52772c1e304093b8e024842309221172770c47b09853b7e3bb82670d293b561318ed49db3011c76c4edd808e09140384edb892a1a5276cc227004e118276bc15103a93b5636382e09da7012423f80709da303940ea4ecf8066028a3f5c8c90fd53b260238ec89d9b090402381e3044d3b2e1668ec69d93089c00880709d8f011c12182289d8b1db440f88270f521e94465887d0b02160c36e866b0ef93b0e1d18ec18dd6161275fc7730d561c8c3c146698cd21df446587a9103e22cc1ce86730dd919a6334866d0dda0e7475ec8b71186208a749c7751d251e862de84330e36025c301861b111e1e8475dc7ff10823ae61438eb78cea12ca75ac0650ae53ace27c854b0a553ac636484ea9d5f05b40b880289d17140c3ba8e8b0b2e127c22f4ead91b2207a755c12b039d3aa627784b1891612c273cce790b2d3a9e22a80289c47388c61e84a91c490a1e35082869d4b04ac2a04ea386220d12750c87509f610cc3d4885b0a293a7e30586229d3b1f5445e87c29d371d043864e998eea12542ca48318f4e20c274bc4810ebd06de08b81b69d2b1dd42818e938936163a748c7751d153a3e4678820850f025c1434e8d8f7e231c4274e8b89363a2628185969d0f233c4524e85860e0e8a741c317063a089a740c76f09f616942bf4e7f8ede059c1d04e7d879639ee04b81989cf31424285802883b3183436382210c7d075e0eb806503b139de21184649ceb1764245844909b5) (ReplayFast.packedGroup 6 0x3fb27efc6a91fbd34263078d089f4701147d14f5b80863d6a5c5c60d17153ffe3538fc6900f1a9c403450f8ee6143a7b7c0491edd3dd61318f749eaf1dcc7ab4ef784823bda77cc0471df1028e07380a29e53182c794434780920d1a410c6c910413a263ba8e889de31dd47784eef8eee3bba772c2411dc93b9e1238ee68447011c1114225808e0892113c047044d08ae023822a88c3012423044658092119222fc04908bd1176024845c88c701242314e77809239da114c0470451081601b82049d07011c74145938eea164a2c8c7750b210eee3bb83ba8b2f1dd42cb458f8eea163a2cac7750b291e163b98784814f00cc05340a5806602920f5c61103d510a63078428822700d408940cb8086032a067c043019d18fe306863e825f01140974131808a04c2099c0450265033602180cc818f010c06340c980860322054c033015104b6022812c8c4b182c31246278c16189a31ec60d0c7918ee306863a8c73183431c46378c1a18da21fc039087d10f601c843c888700e4221444180721102222c03908890ece3bb83b2876b1ddc1da43b78eee0eda1dcc777077118a630586288f131dcc3c447878ee61e1a3c1c7730f051e063b9878094b31db452c4fe38eda3f8a3b5c6a30ed53e363548f8c9147011c45147938f26002a7fec0c7010a3fee04386949ff3118430784250e193fde38681071fe13fd6346827304e21c347f9c5050a0e00a27f8c68d1fe13ede09f80311f6d3fc6345808d1e3534b66dc8dd706a234b27f7c42308bd3fb604380c89fd709b41f882e29fd3010c02382e09f9718341108fca94b31dbc3b88a589fcf1c7c32b875e9fcb0c5c1f985449fc71dbc5644f658e721b04306864d1ec91da63b48fe1809214fa7efc3011f8d0e3e1c8838e8c471c7c74b86229fbb1ce42a086f50ec51da639c853f0a82109422f47678ece1bbc3b44fdb82a6076a684c47d090210a249bc56d126d29d668489ab14ea169c53e4fd98292051c3b14fd78d823f5624884e69fa715ac29f438f871e01c27e8c73b0cc60e3c3b04d0d9a2231d42688d0c9f9f32e472584d11c893f06022804706f13efe6438c7503062f426c9c015002e05ea684cd090b7a16ac5504d09937a168c4e24c579a12364c0c18c569f371cec1c8812106e53d4e3608f769b9716fc4a24da98c0a1aec399820b0c5921d637a85350ec5207e3068fca80a725ec0298f8d10ea2f043b680390ed6248c4b28911123e0f0c34b87171f1e207c46c88cb0efa166440389330b76251243ac05312f6143c6e586c300721dac01a803712ca1c8418883431f7e21d46d3c7570d9d21d602f805d03aa09b418883bb02ae23bc5e087170d2e1c843b6805f00ba0184031817312aa16b43be88cb11b221d46d3860d1d923f026d3c6950e1a122427b85849a4736bc69183511b4d20064588800900f00cc01c84ca80a725ec01c876b00a6201c3068bc11b513a062478e80900f014c3068bc1100d372e1de8dca80a7014c4bd4f038d821b426e5c035006e1c8475140539ea6014c03080111782088c7e580390ed636a602980610022088c01b8039123e24644b2896d07f2248c1f286030d761ccc1058dcb1b520f0c12f86151e063e6c3164f5380a601840088bc104463f2c403c035006e247c48c896d07ca1c8418886bb04160d141a183bd07a60dec488825705d60b0420a8f53100d13a636084e89f9b097c7814fcb8c9a1cdc5c54fc99f8a081c17482c09f8f1b0436a4fc58c9a1afc368484b9162212a7dbc5131f6d3f0e299870c9f83017401a803704da0c441738343077606f476b4fbf80be01741fa81d49f7b17fc7794f8f84b60efc7814f8d806600dc17c826305592e061758b809f171a2436a4bc18e422f027c2c80d10493af675e86ec978300d401b830f17813e0646c880697830e341a14bbd845e2dc25d3c2cb05a20eea5d1c05d00c20c0a5cfc4e10d9d2e3e01980370da21a241564b8b8d7e18e25c0c25705812dd636086ce96df1ce42b2875e8ed7182c38f86570c45143e287897b0a1e00cc01c8f810c822dd43ba876b0d1e1ddc26387170d2e180c4aa8923126625142d483c308661df4595861696db1e344ae4891916222425b1c3f706052ce63bb82d107f91ebe45e87af00a12cd62798f8500a11fae02887eb03e52cae44788c311a1143e37886f91f1a3e0433186850daa2dd47c5850f160d2c3616682249617048c2a04b079f2224743b1486b90d61f4646387d0926f15bc038492b913621ea48ec1511f1d143e34287170d2e193432086030ed61c0c37c868f008a010c02484e5123a0ef449b875d0a8624f44b786b9129a11245de8bc10e623d6444a88d9111a232c30b877d08561664253850f098624aa581c6b90e663d6444b8355116b233c45a86ec926f1a3c02186850092139402380450e0a1be41ba8921126e2ce45818b3509a224f249bc68f00861a1402484e5127a24dc023804316160d445b784d1160d2c2e5c784d1161524de024804717160d445b6491d8d1e010c342804909ca011c02287050df224dc1ba8ba717462e045868b63173e2cac1a884d112392e9e1e18777124d24de3bb875d126e0f0c49349378e06011402486f90a861a3c021868509ca2e8c5d38b0d173e2cac2688527126d3ede7db810f1f7721b43e4c8c90f913ee63c689609f6f11c42b04fb38b3e)) (q (ReplayFast.packedGroup 6 0x1884222510f87f203141fd510d8a061502442c0790165215e4428856a21705341a251098a22043a883c0e305a22ce458651058f5a22143225103959e190c565510189fa13e455150ff86c6051c1cb50fd90561f6a87dcff30a8143e637f90f78e16150287ac10700510b0e12f82c29ceb11ec73a50f383be07ca878c299040943be16880e3060543b601c8033098d43ae22385309d371ddc18b8e9aa1d3099c1db50e7812e0672867c317219d439607280a8a1c7051409950e181c2033286fc6c5043e18fa86ec10d21b71f243e950d98d8a1a5286bc72507aa0c443c186810771435611d8f4aa1a71c6484b50d187a2405638c9014a1531a6485447bb8f761f32867c3f104da0eea866c48d0965432e79d87dca1930414286802102f50f5e35983d70f0542de39d90b6a18f08841bc485181b613d4428809ca18b03f40975013871a404a861c3170e1942de39090b6a1831b1439e845b0c6d404e1879012a17f1c943c150bd86f60dca85dc71d0ec542e639588b6a16f0e343b150b58cda1df2859c263055d42c613182e2a15f1c9c38650ad84c61a52855c4fb0b0142a6219861aa14f080c1a250a586223fd477750a3891e1af426e50a1875a1c3284fcf2f0d2940663939018a13b3fd41dc509b8922412e362904aa1331ab43938e9e8c7b1c7c31e50978d3a1df284ac54d0a59424e2a68514a1231a7c1e88282a11f045c2248530a11b050c096508b86220ee2844c2030c49421e10582c0a10b1cf431c50838c0a1ccc45b508186220ed273cc6bd1cf141fe05786bd05850a2e145833ca0fb19cc814507b860e0e7a83cc149026541de0dc90758fce21fa839c0e5098d41c612282289ebb1904312417582ee05d41d88f5ca0df05441cb506d86220d02835c2a30d2941a60a2812ca06313e4818506784061abc31450658d5a1102831c3bf20c3096c1d0505f89f2145282ec3a907f5416e13383b2a0b30c443865057877209b41ff505584ce3bba829c07f1d9d41460fc82aaa09f05440384f6b892a3daa31ec7370c7941363f18198a097116c2715049884210f2821c8910c2d18f632486370c7a19e43638f292086088a823c6c70c6d411643088d4a087078c3125041883a117281fc6990a961c6c27c85af08661454257884310bd40f638984fd0a9a406a806c5c9201940ee2428636a07315b4329875e817309bc05c82e2a06f3b5c3b35035895231aa819c54b1cd940c62a6852aa05f1aac3918780917f215445f46238cba188a816c6ad08763a7a815c26d05cd40a63d286eca03710cc80d50278106031a793c71d1ec212143b1489d89163c9a434c02508bd213624784fd112e227443b884d10d2161c26e81a10a61409617182e504d6089a811c52b10ca21e2810c26d0765407e04180cea03b190c752c6991d49406e2d18eed11294066101833ea02f3bec3be50158d3e1df2809c7210681404608e900f8fa21e72806c6b10f01402e04180c8a01319fc3c050078bfe1d9a802c49109c5400e2a487668b3b167424688aaa003185c28a886111253ff62e587809f5f1ac42e38780917713bc45d4f7184be3dc27cac49b0b8a163a7b8c3c90efa3d8c1d04f6d909621ea7b5c5c30b1d3c9e3b6825f07923c9a7b0c71d0ec13d6627d8f15891e15fa776c5151dd3217443c4ec38a06163a752c4330c2d3a2e34b877c90932124432852a9d0b038c0664e7984ae228273ac41d08c11e4e3c9879c912b123444a4b038c0a2c0a162c6bd05892e9e3b88f708cd31db43344b0d80863ff248ec6051f2923662468ec2919f3f047b648c980663bb2463c7751cf1230e1248ee88c47182c31148c18e623d6245ec0491d151e8635087a091771ae473a48b98e823a9243ac6fd10e922ce3bb8ba6916300f47d748af808e2c32456c24f123922ae3b78f60915300bc7b548958ede3c521d0c7710741185e3018616821b00b4086462b8c0a18aa0fac02f03e907ce01781f2886b00c421a409d8056027204cc02b0131026e015809a823b00f408e411b807a046a08fc03d023d046601e8118822300b408840b1807602c205ac03b016902ce01d80b2816f00ec05b420d807e0832107c03f041d07de01781f6821f00b4087488b8ee23a12225c041089518b6302862c8ffb233c3fe483591b220d242ac8d911291e6645787988fef22bc3fb47bb915e1eea3e2c8af0f8920ee4578854907322bc41d4797917a1e5a3fac8bd0fe91f5645e87d48f9722f43e54833917a20e240dc8331035201641988048fcf20cc3f347e590661f9220dc88b083521a6445886890c3222c4304845911621123f1c88b0fc5228645888a8911f230c460485d91862172443c8c3111d20ae4158886906f20ac41b4873905621ca42cc82b10b120f6415883c910b22144504815910a20523fcc8850ff11fbe44287ee8f2b23243ca4793918e1e4a440c8c711011fc646387f08ddb22ec37648a791721bb241ac8b30dd919de45686768f6b22ac33b47b3914e19da20dc835083501463da80508f5b1ecc02847ab8f5a01423cec7ab00a1002e3ce800a8f331e64005479b8f36002a3cbc79700151e563ca800a873b1dc41ce43a58ee20e921cfc771073d0e8e3b883a28efb1db43be45838ede160a2c3c76f0b0d15fe3b7857e8b031dbc2c045858ede161230cc6030c31186e301861a9fdf01247f74fed8086) (ReplayFast.packedGroup 6 0x16fc53852778a22362a734ccc91cda134473452758d6a3b3c26552738dfa49c637a875e923b1124321891ca40b03b4902526f837e164a936d26d139a16944db526d8b5a169c552512b826e44aa7a5c14706c604b2438cf4b10e2157a771c4e91cea491477186c509cd49ae21e9245083e138a934c6a30c49484e1c392130231499e22e922908c144b6082912ca4cb034c60d526380d6019c0ed526184a61b5a92fc6ad0c490a4e1498694a4bb01ac03381d4a4b7077c1064fbb806211bc7a5455d890a1b5a087c10f1f76157286ed0dd02311f36242925882231f2408842b39e961f3408842a985521a041595153826e454a74ece9d023149660a98fb4a4af1aa436a52558c421992929c6a31d3d49460aa8396a49f120c220524d88fe1182925c1550eba12142bb524981ca0292923c0e51d9d42be18790aea48b107423d843c8137036c254809aa42720743ec5205826e484c90250c583764312921c07501a602ca920c6570d461b4291fd159025d0da61b4836d0e1948f603d80df014948ee07a81cd025d48e61b2835d0e1924061268ed291ff240447f8070a46f03dc90d5235801e005c0385233801a0054038522fa45e044a19ac0fb02250c8e19a83230e1948c603280690af148be39080faa45b1ce439b8460a457094c33252298d8a18e203fc07f01021a52893c483224d489e0d08884813b01d4254809ca3c71aa48f1522582924312911c0df1d9d3ed601980e500e10dbe1ec836e94eb108422149a5934a29d27d2c6a316e929d67d28fb50b6216d453749a59f663e924d1ca751346488c2df85bb1349488e4d189b50b8229ba4d1c5ad0b4a16a44d144e189be138434a42d585960b5434a52218a4e046a086c0ef0219487e13d809c8513009c22b822485030a0433682889fdf11fc3198feea1ab00bc09d803d08f2435290ec46308ca01a401080caa437053c0894eb580d23ad290cc225242f007c06341f5845e077c0fa521584a6092c3125213a1b6043a079c0f101e640a42c2521180f202c2907c6b30de648361ec8782a4170aac15880e70149482602280472231481e09b920581da04628fdc6fb0e1207140e08378977b47ec5de8b5aa407037c03d80c6a403053c2bc51ff828603d408951fd8296076a885d10b072d47ee11d823516a91fae0ef87eaa3f30d8485851f780f6032a8fac7d7023547ce450882507452eb60a281c303a92c6e58d851317590e7e1cf81970fc6209a8f8c13b0a4a2f0e08d886b0ab52e1e5c68b8709522ba25cbc01d01492e4e5cb874b0e9a2e4a5cbcb970e9e2f0a8f7c4850cc947b605e84e6a3d70e8c8f4c6750b09400634c84332001479e2ea91e589fa16028f1c3010da94786305860f0881476601a91d8a3bf1bec384860d0c220dcc1ba83f70449477602e805f03b5476e17c86d0a3b303dc03e8f1aa3af21fc7b3839ea3ab123c2c150898e4e42227a3c47f1e8d1ec63d8855aa3a719e434082e2a3a311fc33251cf829214e48e6c47d0aed3d1e1238f46a397107422051c98936139a8e3c245044d47160738ece9b730afc6dc51c3862e1cfc1b951c181ce131a8dfc6a701ca13228dec0e1204d46ee0228043039d46e60b98f21236546de8d883b8a36b12542e18592a36705cc8d883ba9e431c2c79051b18d2609c413988c6a35f03a47ed51ad89fa161a8d5c43322f546a635f864d0d9d469e35291a587aa42fa36cc73b06e51b5e36c86790dad230630288c0a3471c747ab51a1828a04ba8cfc85511953c862cb84a11e414676281853ca337087c1ba51998e76430a8cbc4d702e61a4c1dd50c38eee430a8cac4951d11464e0b99116a323126c271518f84920c0a8c6c12b0a7d462e187874106e5462618b83b2a30f191c35f86cea30b1d2c28a51838f521fea8c0c8a1114d45fe448887aa2fb45e4259517b8c2e12bc8bcc84511253a5e22284831d2d45de3528780a2eb120c22251738d46195c31283330ecd45c6187870ca2df078c111516d8dfe0cfa8b5c3111d460cfc0a68112a2d31bf43b251678e760e347755165829e15ca844c6af211142963bb90a4a2c7198c0298070a2c31d643aa870ca2bf03ec8a4515d88c2117477190d8a2b704c48acc10101fe1c3241ec07b01be3b3c052911b018e124436490ac8f8f002400084d10166112c41e87c6a2af1b1c16f515581c206f40ea51538a2645460768110a29f19e434384c68997132c33f84c4a29b130425c8694a2970c7413883b8a293052c08951478fa21fc408c820d033e0ad406351458056036c3ce514382a203847a751418eba121433286290eba44fe3518664886b1c9c31444198a26106421a513d808200f46a948158f5a2054179513b87c20f9451a5139886a20dc3de40078232001c106513782a2076a89ac47f08c544ce33c8687099142b635a90ac8f9f20dc3e7513181ca3f6a889c30f2225203e3a0812b101e15123c3c73f0d8e088431c43778cfe1a4c155436f8d661e1a026c3770dfe0dba025c04b009a1d441c3512f9136229a896c1030e1944ae076810ea25303dc08951278c421102892c07d0149448e20e8e750c9211023e0c0750166026c3db87c0a243043486d811aa23f1fbc3ec511d862600a288dc07b01be032288cc7090df60dd288bc49b0b2d3a9e7f990fb0a7a049c753511584960812889c73b06e13d3e01c8f4ea223))) (q (q (ReplayFast.packedGroup 6 0x4da679d8584a6cf4d549b2c8230b0a19c445b536382c227ba9b0d35526754d7e0c1851aa6bb1cc445b4f1185823c4431647b3910e1eca466c7ef0f3505b68da8f6b02e205b446652bd86264af29adc54d0a314d563b8887910fe22dc7b3867307494d4e240843ca677168c99d484d88922134460534789f6169c996c48f0b094b662d1848d268d4af613292d88407098c99686b504c6182c833820325794cb630586af20ce4cb49aa52bf84d639fe10e81ea898b132c23d84c48c4b13ec0b385a3091a4afc73f4435886a4d4c312499187820efc4c85359804200940bc535788424d4a84ac72d21294d56833908926a7120c21e50a78e4e429a70cce19095230da76dc6a71db54cc62d19330a6a34a3c30592faa69f025c3508284a69b01ac0328302a69713546f341b9815e177c0dc5349867a0d04124872704094d1e784933aa68b1a844505343849e0c0a20fc41f094544a60a69128a683099c18883d3077141561e99054a67f123c2c3533d80ce01941cb49db8796276a1dbc26d076d33be8d88f21077112fe6778d6d0306309a25bc4b7097e1a521adc81706b54cc638d843326624cee27d9336a6731ce42a05337891a161299ac07f01494cce905807d05614cc68bf861aa65f124479e532d883e1a52995c0e701514ca633c93278d0e130a992c41f08854c8e1278396a64312042205281a5020ee231cc7370c71415e0fd8028a0430fc48104f1d80423c721dad05707694bb61fa92eca63f1c7c324863d0c4a189c23d841d0d5a10f298ec06900da075298dccf51af6060c61b51cd94960f94519445980921164014503b8aee473481d412f829204ba98cc0e903a9455e1109156a18f1cfc86353178b7a169c53f531589f61612325c64b04921892989ca3107ca2922988c77707761c34896817711993d6e16f8f5b05cd3ca67948226a61f0c7496383baa61b086c16e530b8aee05240aa804ca6133ca411253078996132401c8f1ea60b0e5c1a1530380d609140898342a60346c479083baa5ff0c5c867850302ee1424467821b00514bf618b83f307754bee35386c109223f5c27192232396131a79ec6c91e794be618892f702de05ac78d83f51fca1e8c3a0821b06623fcc82c52f784da0fd41dd52f589221a9c7eb9223099119de246867711423d9c43d88d8a09b413441352f380fa029a88ac31125e603dc751911506814bce188916b040a01ac1258113068145b6377916ca0a3099482852f18f162aba977ca5307be28f2976c26d1ddd4bae05e84e8a36f05cc8db52e981ea04ba973c26b043607aa972c2e90dad4b8e34b87170c314b8624a85929e4b1c2c18a8f250b2d4b7e2c885930a16128401452dd8a12127c2c752dba2160cfa96cc1f903d54b5e35384951ed61c1c34a52d58d82139a8a5d2c722954b4e3898717155947ce3b891f2a5a3140c45c4fc99f92207a967c2630d521a52966c1d90f0e4b2e23f845ca593140c7b552c7803e008c0bd52ad900a235a079c50101e5458e3309162a13b1ddc84e41758eee05d2087c13f021d484e09c9212909b177c4264ff58eee3fd27fcc0491ff113c623a84f0a53f11e494f505f8e32417a172c1a105c91f1e06b87c6a2e71c848b9514184a6450280dc71b20354aae09d92aca4f711ac955521f81b2487a857c60b215d488609d9220813b035c04e5143893e49ea3e0c0d30f81448e1299142883311ac20c50398906448a303c7372071106e303841aa55f05249575255849a495204fc497013d48ee0a1923aa1e708bc8795113871a444a460c6b91181461e3519186a1bf1cfc86f50d18b7e4342878c24921e122c609b88b0915f090c45740c781be031a911c07b244545be120916ea58b052c89451cb88f6472a8fbc0df23ed4b0e24091e0a0cf1c9c833504188f64102287c67d0a1d3bde0f18ef6868f11ec1a34ee5806e3b92960c6c9018a0b9a88ec31522394afe41387a50b094af685684b7055942ce17c90b2a577196481652b982c2160a1ebc72507ad4ade9228636a56b20a41d152b38e7e18fa958c4850af13dee1278f7aa55f14ec0984337829a0cdc19a525f887a497c220479d88ea03743ce525589064952956c52701e20472063c07b22361b2406350278d92409a955c523099e112a954c03d02761eba953c06f00d21b0c18152a58e3e18927fdc26f05b63fea951c6c10da64a8633f84e6a223120c888510981de04fc0c3910889e317c426a84f0a53f08fc0a087aea53b1aa4369529b8226007491a81fd1d9d4a6607389bca52f038c8134e8d9d1a13c294ac01b0881271620f843c936b167c4e189b50b622712949c7390a8d4a4604580890d294a3e36084910d4e1a5282cc77720b14a3635384911fae4a2e16a8b0d81c62c3282fc5bb20bd4a2624584aea50f1c7480652858dea1bf43b148758a7e1ce443a853ca5074a0c4f689e90bb627ba941d283151e177c55952838bc217745484e9d82960752172d22701e23a7216ec2e50d120b72940c6810f1149fe0c38cd2a4fb17840578c811992149c6615275a4ea130a832d0650991131626284c90d5a472a810c3172041402e070900aa4f70084012850902f21652936c0e5137b01f4767459fa4da166c2d0859f13792a7e4e18a9f0b7e2afa8d9c70b236549e635382511e9e130a04fc09f04d20232538ca71136e16ec4d34a718b82) (ReplayFast.packedGroup 6 0x3c249964af58d7a122c3d4495f891e4f4a4adc77d0cd64c52441c6a905591ffe35482ae8f3318149c84797822a42f2359c727289e0d0a2f2d42100e1032607080c886370c6418d452da64a29d42cb4197832e511428cc7250d6648320cbca0f0a325144a2283d50e8a42bc2b881970e2a297c54189cf14862ad427c854d012e0e0475e8af528b22e4228cca0f28a251140cb94250e4a0f548bb877f0b320d243a290af0ae20ef42bd8715139e297c4af8a8312b62ad412d809709f215343969447033e5184515943f280a1ffc3fd885d10ca3ab428a851920c60e742158433085a042c0af830b15961e5c3cc8e9f11061f5c903852f0a5a17943238faca8c30fdc361945f189a10242058c35184a0e2c779544794be27c4a23815928a7413483150afa8a20ef4a128197288a0f5485789cf1486283c3528a5f1506096c7c78825100250149a78a2b05d23d0a857c6a50a061dd43a09453215e183c3418443141e2a0c4e78acb012e10cc577945fa6561b52a23d44714bd415ea109056a8bb0c9c386545b9d1e4fb4743508784ae0bac84349cd8b7a2732a2cd33d0151515e27c8ebca8a71dd4281874128a5515601b80350689514e3929170a8a35134a2252e982864ba2a12d425234e511295bc6bf256d229630286bb04162292a27c20103f60892755c3f71d554ade32392b71d3d50960cb944515062b0452f944d0b460f644e79425141d513635290be8e8f180c4128823112222dc3a38616a8971c947fe544988664d7a9b3c3cf07822972881c17325ed1e262e38788832f511435891a5032e297c52189cf116a2b04a1a9444916b0f0438a84fb02c24d9a165c7711d1e22d20cbc197286e51120cbc9cf032e2ad4396854d09f21d1438a8a5f288a1ac439294350f021e0c560859907b2058450782cb10f221fc42e888f1ece1454831842b081250fc3a986410f0e3a7c8818acca6a31cfc5c54197832e1254a2292bb8b8e3b0a7afc3f71dd5065e0cb944512ba258418b87410e4a0f547fa857503ad065ea2286b10ee61c543a2830f0e4a1e0c3c08a5f12ba2b044e783bd07b216640b08a0f04b60b2c43d887910fe224444787e51ece3d7c9d39063074627c451583dd08121b9409585450f46065ca2492bb1596440c9d185130ea50b2e4e7816109f61ac43b993cd0b0a2a4c24486c11ffe139c9a886cf04a2038c1658302a5771b0c10d838b0e820c3c7e092bb215e3b747f982fd017151261ee943f218e2b32a23c3e313e13cfe3618f3ea5f34be497654458f162b42967c6c3259d510e23f853ea883150429f850508bd50fe1f08a2aa87b090c181543b8c0a123c9c8528da51a3ffa506c3bf141950e637a858ea86f1ac48d253678b4e4d9aa1ac7251f5d22d69f688b4a867191c369543187c60e82a17c42508b950b699e9342a857124426350dd81da04dc86e53a1a01e046a9b3c7710e5e0f7c183936727414dc69489370a8534cf489b5427a4623f6aa12c16126fe508e43f87e51cf5507e402887e8b37166ca0f444589021112312c25b077e0f8c312536189f64d82a10c039006e18a282bd0570869507e2eb8f58a03713ec80d535b89f24d6a84ac4f9212950761f089dea8373d6c10d8f22a83316ec2df89aca82f181435c848f114150561038b8aa827191c3c350b98c0a42e27c9c7411f25504636183fea81f47dc265540d8e061c1c947540b8df60c5c1f992fd02de3f040b58f1aa8131d047fa5407811e0662a02c25705d64d3aa01c07f014d4d7e4658f3b267613ec468885d11a6210c9af938ea803491474f53ff94060bac51053fd8d161c329e8c3070e324f429fdc3f323714fe623c8870a7ef05cc8da4f2586263c929fac1610b094fce3628636a7e3447438653ef8e321db427c935ca7db19cc374839ca7a313e49e8416782ce05644e3510d8aca1ce488653eba3fe459a9f4c31107754f9e2d290aaa62b169498a51698dea45a29f2c5a50b7e271a9f1c4770f5d4f862199288a7bf1b2427353dd86224bda9edc7370c6d4f6637b86ff0ec94f5e24588a0a7ab0684665489d8d3a1af444e53d38d7a22829e8c7350cd14f3e0f68282a79b058499653899d5a3cec27d816127114f2e7568f3b0786169476053c9808e012431f53c78d260ab23fbc20d0fee1f5a9e2c5a527814f0e0378224a783177c7ac53bf888e18ba996c4fb265941fe1f4907ea77b0c5c1dd53bb83c60dd29dcc1e304494ede01680310a3522062f38881109d4d76302935ca76b0584563815723691e6e3fc879aa5cf0c6497353b38936164a9d8d12d02f14ebe24d8f3c9d7b1dc41838f8f0e6a3af29d6c161274d4eae1fb90c6a7530fdc3d153a787c2097c1d052bb8e4e4aea9d2c8c115b94e8e34d86169cf70f0473d53a187be41ea9cfc6bf25394e768bc938ea7370f041f0825f272d1bb628a88610dd94e6630286b911414e5e0b0937f272b20a41d053938a061c329c8c6b90f514e3e2d190cca71b223479d933a86370c6c014538b90ee3a3c9c4c5850cea0e82849c4f921254e1e364849b0d294e1603e8180a7071fa43f8820ca7031104265537f82c24cea9bec79501261eaa9bdc73f04420dd28f5cf3b1d5a47aa9bcc01d02254dde0df81d4a6eb1b2427153739866129c6175371a25a06021b2c365066d4dbe6ef932b188d4db695a933aa6d70a140cc87e31005)) (q (ReplayFast.packedGroup 6 0x3c8a8e7d0c7239e0762a61c6cd0d2953063538f3e9d33170c74c54bf8e4e1c9456c41b987d206e2a5ec6570dad52ee13c84b2a9731c948bb503f89de122c81f54b788fa1182a5ac6a316ed52ce24d9490a9630cb43b3518d8b5a51aa85cc26b2171022609587410d9203141fb8eab230a52c410d8215296643ec8c685410112113c38582e3115a0dcaa59c15300e211f427454b187ee203c2a292c108aa09bc18d5185818a1b240749184a95f113c27447f5803e008c0c042c78486079c16382228fd708bc3f540078faa1fd40034b0d80ea02c2066c0e3161a1b040664133826604b439c9158a95b4e1c56754ab8d4a52a638e8780a94f0a6c94c54a5863e0eea159c13f01de0acaa51c53709d15226752843327393aee04b86a11d754efe10586bb277d3da635392f70e123da479f546b89fa176c78a546580da076a8eac1610b42175c8ea50cd8b564332a26c78f139d50ee1e083bf132550563a394150f1e2a9aa0ac74728765054558543b8e8e1d1497854158e8e26fc1e087250a3240343528a0714ee1e047c780970b32171482681611545502e35386d4a80b123445053878f1e5112987c76f28753cfe3bb8f3ea5a70f2ca02512384e24c3a4c8c3c3132142e63ba93869db71dd476d44f181ae13c23e3c4690f8d427e351909ea1531c6c854507d8d4e50aa80ec68d28153a9638d8ea4916b1c6c969488b8086448a40cced300e2205e02184e88c6f1904321863715b91d1e3c582ca86b71a649444359860e51ac7e642cb91160d6c16588170ce21d1c56c83df07020f0439783070e4e22d45198fcd104a208c44d881906b25194103940115b922d61cc835b0596205c45a86710e8e2b6439386a307020f043ba874506921b0c1018a1907b6517c04b8c2b242a41ba101c6c305f2080a3a3c2cb102e19c41e087471f9a3e3c5198a191e0f1b0c4abc6a905f21b5245ac2cb06b62a2c338c6a50ce1205e16589d90d4a1e3c0cb86718b8a1c943c042cb8f160b2a304c25f1e0e3f32165c2cb15920d6c53f89c70ce2282c04b825b0c121a942de89570e2a1cbc183838107be3e3c4128823209a2004972881902ba057c1438ac306b207b40ef81f50e46105c21a467184ee521a304c3c5290d0b2e38a872f060e1dc427d88b5203a19c42d1907d0c1227644e889930e460d6c38a872f060e1dc41c083df1f1e0b2c411881721720d644e982072801407645a835b0e2a1cbc1838277203a41f4a4489d8916b13ec1ad872f060e1dc41de88b52946168c3049415078a513450c48b5877a13ec1ad872f060e1dc480e85a30c1222d4a0a507d89f61dc40b0937f20fa4db2338c4fb06b61c5439783070ee2280c4d6825b262e058433854a394060f144d6541593b23afc4e8501d8a322a2a453c5bb27a11d1e1ad8a8b0d3210cc1ef83810e2a1cbc1838771104a208c3a38891103213e4752901d06b22af4320941515b9182638a86030c1210cc34c88a6874b132426591330926493c7a2435ba946222c3c5949d0e2a27e41f683070e5e27641d28ac925922af427c81170e5e0c1c1c0948b06b5528e3c594a28ce721e443f88b71ece19cc1d154a3a946222e3c781968ce3222c4118671104d528ea4e89d90e8a22d456486a7092a4b242e184c30c0212040e8857686b70b2c1ad52798d4e1b3c93c86d4a94327642d38ac8a93f079c115549d8e4a4032a4dc4fb09f22acaa10c6ab284152660308037006a017c1cb833ca92f096c972528988664a22a4ac49b2095524e97980a709423a22a48c0c51d614a262779288a91f16bc545512181da4482a46c25f0739522e1e083c313b1522628c8992a90f146450554738e7a51caa42d23d187951fe0f6947ea0f70f0483d443f883a10faa41c64123b71aa436191daa867174c9d9509f8d7e50ca5e1c6c1213d233609d8bc283eb00bc46681f4a7af1a749eb43a582c21dc438a84fb07495206354849b0d823f1c5ba84e305fe3b4a993c5770d4e121424093271e89500635f9400a8ff190438986990c3151f68c392faa8f719045ba547984c61b0c17c82de8963025c35084b0a8ef1b0c170507b82c241eaa3ac6a51f8d4cde0b090438b564cda453c8a70e96410aa39c45b0a8d51c63608f44a79b169c9e650098b22164c37a9008906b098c17046ed8cfe1a1c368463b8d7e18ea229c64f0e7a1afc22986368c13180c21986ec86131824184883488731ab478f843900514d9639e85408287050c09844398872130a9aac2670605415e351872720ad0e962d3935526ca0e92a1cd4390f0151be360928ca17b1c5485e4f63873a3d8c3be535b8e2a4d6a8b5c311068a03dc8b5546d8d424b62a00c6a30c8e5002a0ac73d282951ae105882310320d62a00d4010c7551a60118178a8cf019c05d9024a8c3140c2cb94611de15196397820b1b521d341ac54639d1e1e7c85a839ca8c312542e954598b7e0f249e851e984be2bd21d2c16123d20e929a2c77104b64d1295dc49525754d162459344a03b1c5480e5451848e08a2a27c3d51dde1a048d254478e4a0f54852543f8d361ed2338c8b70f4a19c42c25425a52206029f9c73f27e54f4e03e92488f131ac43c452e591222004752934f0c824b92984d30906e94e462818e9aa64b4a440bc520d818a1b248c2cf3d0d260b8a85ec433230a3a92857cee500993eb605582e69723) (ReplayFast.packedGroup 6 0x58c375830b08361e6c107491d8d5242ca1bbc77123d105d631b94bf0e4a2a2c7528893108a223442a848b08661a64266833113f225ec4bf84af0e1e27642de8f550e924f842598a19011e1aa41e9934120aa099c157817506ee407c8bc86b70d9628cc56e80af0c56133c66648c59cfa2862417c7710d821afc3618a9b15ba28cc245825f0f31185e0f282748a371c9454d8725066227e434486a7297e1b5430b882f101221dc28d46178d4e1a2439286d5066227e47f1869304aa185c43d851a8c2f1a9c31b94bf0c061c94387889112be185c519842b05fa5352417c2e90cda1a6c50c82f920fe28ca3cbca9b15ba247455e472f8d4e0cea296cac90a3752849e0433b892a170c2614331895e1c949c38637095e52fc392870f0dee1bd4198944912fe25ec525833b15923dac9fd8a8b13b229a475294c70b7a22344488abd1d5a23149bf83c120021b8c375875306f610243d1839d07ee097c519433b86621c94a248a4b0c6e52fc38786f509f60cec54594c70b4640049bf8abc86770cc43929449149625ec39387210dee1bd4353833b157a2c2c09588b90ac653248e5851b14d20fcc7f287a31e8e3b747a286d70d0e470228dd4490e4a27649e28a9b0a364f3219dd4490af61c941988a4b29424f1454d8637095e1c3c37b86ef0a9a1cb4a3585db10f20cec432888f14d242543a983f30f2d146ea248725278a2a6c1988a4b0e4e1c8437b86f510fe3d9c19d8abd1172158c4ec948b02c24e9c51986c307ee473c7a2922b0f450cee43c888f10ca21ec44d880d0c6e12bc392870f0dee1bbc2a6872d0bb6425481888c10ea604542238add06f6104c20481d906ea28cc10386bd1e1d0cc625787250e8e0cc43c58a68866312bc3c584af297e1c9c39286f70dea25fc4bd833b1ed605cc8db8597151627642969341066212842198a19014e0e04a03433b8c6e52fc392870f159213ec19d8a8b0d323a94a44848d0b4622344498f3b10c2161428d818313b10cee3928ac912f625fc257872f0c6e52fc37b86f30d4e4f1454d94d9067627644178a33268e4bdc1368f3f10f605ac78f889b1cfe07ac56e82070d7218b2417c38107ca20baa6cc38125da28cc1f289d9105f2b242478fe30c06535c50c869b05d60f2c73c882f0829535e9a081bf20a94d1e99792f71536055c9a389d8a98f18dca5f8ea51126218421984af0e4a1c3c2a684f920be531c800417582ea41525c8c48f1721535637986f10d2a131c03f828f1d9d2c2e37a86ef0ace2c2a31bd4490c6d534e3209470a99f1cb481854bb8bb226c261fca690596292a31bc725095e52fc3218add0d7e19045588f4515161bbc3938637239652ec61f54cd81c60b3ca1e54c78b7a2762a5dc72513b252ec1e58a18a9771aa43674c3fa97e12bc321864108661294392944913b22b7436b86bf0d9e1aa450c932b012e30fc198874d185d18de3218add0d7e18da805c1bd20151d263718749200145e61d486bf22f151263c584aea80f025c61751cf87ee473a9e5c09729114f1635387270de61bc42488fc7251e1b0497d84e3051e53329bfc549117115562aa8196a037225480d887b0e96224475252898d3639e248ec54d09f224728bec45509c545e6354817486ef10cc34c86a90de61bc496782f904c612241bb82af03da023c8be90a8895f534c25750dfa2f24a2257ad0d115ea234a774c6c305f2502a6e4cddf195a0ae46e44eb78ba2180274cc67529752bd61e892e494e710cc34b90cd26be1df40c4818f26763ba428d49bb85d20b0a4d4c9a9137617045394975a8e6116c82590df02523cba257caf5297e533c34b87210e1e1bd45578acf14ce12bc56389d7079e16fc3be88d50fc625d454486a7092a170c74c84c902ae501a4bad4bf299e1a5c3908aaf0b7e1c3c3be88d3108622442528433215207b44ba8a1725ca025c75b497584ce5352257c721155e52fca6786970e1e1694257877d079e275a257c72115ea299c9e589f7299e2abc2d284fb12ea25c4a5f86970e1e1bcc46988d111962244421885d1e764f1454c86c126fe285c1e694491512123421990b52152146c25784b30a2a08ec09f847701b62cd2a24c7210de6533c55789f7278a2a64360928d8de24a329e5d4cf0e422abc2d294bf0d2e1db430187270e1e1bdc37989d7079e1df446988cb1e76512454493cb15321b0479592faa797123c996815726824bdc50b8e7914614dfe35493411dbe055c244931495eb52fca6786970e421c3c1e18af5155e2b1c2d2877d11963cec75693cb13ee275c0b093cd26fe4e9c54c8a89265e28c2a4bc69309be0b9a57ac7210e4a2bd4a568721155e1b0ca6783c3297e1a5c38786f51ed6275c54494190efa234c4ab9497142d2bd63908725295a533c1e194bf0d2e1c8438792f11462097c57a8157274e3d9c46b94c70ef92bd6a5f94cf0d2e1db430187210e1e1bd474c8a890b761df44658af5222e2a62a6ac6a926820f4c99954d38f1a533aa68c25f12bd533e392872115bd53368e5907ca9971b048e4451b89f610cc2d1851aa9931bd43778546838f126c88b81c725a94e76219939d21512136398884c913b170444e49a98b7616fc4d454c78b7e275a85ac5bb1d4a2cac3be43a19d1e1e7c85a83a0a97f1c9c3908ad70f1652faa62c6c31db53c8e24a859682eb0ec40ba933303f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1a349c3838911463b5c97e86fb0e120ea49be53878d1a15d476b537f8f16275a9a4c1c90d1a182c33d861126fe4d241258205065a0aba9bfc1510df61a34384824f2632228c1f992fd26fb06ec1bc53498d1a19ec15681c914320e3497cc78b142d0dc61238224839318343089209166e03a40a283710486089417c81c907b6433c0dd81d48393072497c4371a4122cdc0a286fb0e120dc40e19318a4770b841fe4b5796e62d5c13d8ae8839300dc37d87090c161844379923b0682482459b8249040a0be418088a306e207240958e9c9b8b123c6e25347918a1b4291dd19724131a0c33d86d49f07182c308803704923e0c10241c98c1a18444578b3724121bec384860b0de6465c878834101ea4ba491d81c91fe12da65aa861516d116d62d885b514ed4cfe0a281d4a60b47fc1a152f98e121bcc19f52df8c824b66341867b0da144664b6864312e53fde3208bb98d0619ec3674b378df61c24306861106e622bc88c4b318d1a19ec15682f905fe228a578cbbb177212a45784ae595ca2cdc2548b308e031bec38387090e021bcc0e181bf1fed0246306860f01214a8654e8a8d0bb62a8a946c6fb0e120fdc8ef81bb03823f0407a8ff0a32f182c308829721bf092410250bf8bfe075a58bcb17176e0afc5b850a58d8a116c9594f419e822b3a7f5c6810d121b427f2c6c31fd53d763c78f41832e2a9a5c8d0bf07e61d0489483171f82511c80e87771fca2e440058e9b1fe6087ca0492fd02ae465c7f18f41214a0cb482a92f9040e4a343c590df14662b245588add04ae1aeca5086050e563d74a368a8a9ebb4a3c3538a9b265a2a8443d869b11362b647ae862ca51b3f8c56f92f1158e2b6c50b8a3127ca181412b869f0d762a8496c8a99251e2a22944d4ad270e1e3456f4b9184e605bc97e4aa18c0a1ae45c849b581d24d0a0f7c1ef0b3e26d42d98aa0a4e31ff440451e98cf24a82894c3f30256459c894878b12e544a6894902107aa25ea894d129062e002ca2a91cf87aa45e64b9878b12f544a61f980111fca3d04122822500ba1d0432691370aca49c445c511b8e3242d286fc3f30f16513c50c50cb890649aa85fc3f30256459a859c6610cc601c2855ce711996134473550a78d820124021849109c93cde79e8f36a12b11f4271508da5ba3abc96f507f8c9a4f6a480c03712013c4e00581f922d52b9e57391829e1f01140248546913f029405486a900fd206e07a908c8f4f1af418383df0e6a082c3928897113e3a3c3d3881b1f9a3c4c78750618bf639222d7c3c5012e514a1adc5af06b540c61ef8e4e9f5b0f14830492b840e3eb2455c48f115624ac39242c18d760b0280cc69f07a21df20e4c37103920dd27b6c48f28d63db426e4fa989fa4cfa4abc84512ad3d5e1de90be8e4b1cc43924f4780161dd434584a127e13c363ba93fd0b2d0d6639983589dab169c85544eb893a030c2754e7f904a3e3a6e2c5df0b05333637386db0dc21ba43344b0b8c1a182c33243c7878e1a7c12d882711aa16b40b0877d0dbe0e8a2d4c6990e2e16a43be49578c061dc412d943e8f6b180c34c848b0f690b061f58fcd04163e1416048c5849a0812452c31d04e20eea447c6f71ead1e5e246879690ab1f8c46a483789265302417c00b068a0d04125906e8fd7095c17588a48f2f16ac2c18749a19639f2392c6b91e191c3e36d877c8de30f4c9a08311214e44a480c46378eea4e4a296c555159e152c55d451ba916267c1e78a68895f002c01b80350685106e7d58fa88663002c0308037006a017c98242cb80160cfc19b8344841f00fc3f541ef8b7226d2005c00b0e421c940dcd2f11561002e257878b0015024623f845e801712bc3928091159206e400585c3270d002e392800b1536024456486f51d2506e639280911592002c54d86f51d261c940dc8a33151618dca5f8ea51126218444688550866002c54d80911592126c257870f0b321d248498abd292a2b740b184471e6506e63928a8b0372055c31b94bf1d4a224c3f1800b15360244564849b0dea3a4c2cc89d90e4a1bcc37892cf118906e6392800b1536024456486f5222d058e35d862a81231c940058a9b066227e431b94bf13b2056c0488a8b271a3a92048c6c10de64a32005c725001628cc0b18ac9066227e4296887f0fce02440dc41758c064a22048c15b13b1002e39294bf095e058c564833113f2177c80d8a8b0d4e123c7f184cd12f225ec4be897f0c6e180c39387210e1e1bdc37a86f30de21bbc361851b1e8a502c296869505f60be443d887910fe1e9424b8a191122226c44787e50d364e8c30c8431085e07b40f781f10122193c242847f15ba1cac35c862d0c561ed43cb820704b609e412e85431eb607ac53490ff1e3e0fc407580f51496002c9a48381106e028c3a9841917b10246361940b05f2286417e82fb1e8a2b244fc897912f625f44bf866500e239fc09a8f1f01d62764a50815b07960664048937c82c71c942578163270d059634c8ea50b5e437a0b1c6f51ed61c941988637095e52fc3018a8b0d323a94219848b111a224c0ba8a69059620bc1bb8a3302c6096c4ab8a1882c71c945198a4b0ee23ab426689f90e4e1e6456e81d92396058c1de943102b227620b1ca3314962b740ec8447044227e44bc897d02c6286417c891d22363b520b1c3e3077e418c1ce8dc502ca) (ReplayFast.packedGroup 6 0x2c0c1dc91970c1a18440e482b504562d54017809116be0df41bf8381077a0ba43058b0f12ce2b4c50886bb0e660f5412b8b8115b2202c404869f11321ff46d4862f050a11b40499104961f07243068611045603a4181806f04a22dc48f08b689607183430881c9056a08ac5818b65037e0ffa581cb01056a02440e4860d0a86082c4b6852107fe2e0c1a88b2d028a4c62580c2b5039218345808543041625b4581852107fe2de48de82b9161d2c0e0e482b501221a3438483bb07fe2c0c5b98b0b86a2070c5924b038c1a082c175934114252c06306861103920ad41158b5d0c1a18440e482b5045602442098b5e95fb2ca41a88b6095e318343058ad304be0c1c34587070e2e1a5c7b185990b1e07243068ac50b4a2c02570ca630416287a48acc3f156123c656d8a49041628c246ec06d00de0e5a2d8c8dd137e27642d889ce91bb237455385bf15a123762dc85b31561236e29092f6812302445dc488b94a61e4651e9415155d150e490896f0416246a290c16b02de3c6a104c71b1661024657e85e911e21d743a2860d0392184412982270c8202440e486fb0d061a2c383860b0c1a0114021804911ba24844b4896f09ca150c49e894d08922b845dd8b6b16262efc59984750412035c29092a91606236c38b87908123482447886610c1a07243088253044e1bec341868d0cf61bcc5858b17122a4bf404882e7111605445839163123e469c1ef8922911723c43ae8baf2412198412986fb0de6222c5838b1b12890246306825311e2245497e92090cc21d7437d86830d161c1c33d86f305a2139c0a88b071f6a024449d8f4f12da43b44998af10a7a11244a54b17a41223c433082530df61bcc01a8b069617482407482b5241223c4129867b0606483c0a8916296032aac1058a3c95fb482457bc0e9226d2bbe50e83e713bd2bb60e4868d0e1218443078919143a246c1ef8a1f1e320eea571c3d3141d245648c88f10cc2094c37d86f3160e4822478c60d0c16094c0e4866500da0e5a0f8ca3914ee2a243a38a4c8393184430581c9241e07c43798fd1040a1c2490488f1260a2cda478c38d03e11c069198ece84ff244448a90b283e348240e4920f0fe209fc7fb81f10ab351344eb42798f1e275a0f8c67b03921bcc3c08599241e182c306860f0bd240342e28443137e23b44eb8993138e274c4d689d111e21c6c24684fb0d4210cc752900129122d648bd888d08ea156404a827903e24c3c59a427f83921c04904867b0de61e042e285990c1e182c806844304fe483c05487830df61a0c34587070bfe1b3c12888a30606018c036847f03aa14f4271901d15de2bb4571832f25192bbe3068a1314062824502844915e12bb6305860d012e2a1453b8a4d150e29b453f869b0ee2096c0b08aa095c72bbc57e8af715c6144c95048a384a22c2a380c27f0e011fc6305861121bd1c0689b81db028a075c03591de84ff01a4306860b00ce19945dc41c997724df4380827f03921c24305860d0c221bcc129866500d211fc242920921e2228c3f88344914725fc346870923b20cbc1dc86fb0e0e47fc28d8b290a862e945ce852715791c060e48ff704fe1c041c6868d0e12182c30688a304a61994197805b23b21f441dc8b4725121e2c5338aaf177a4ed44eb48a3865e2eac1e788f30fa31a3438491d90772146a380c7010fa209fc0e492d901ce1fc614d94a72686433c1ed47d184fe1a0c384860b0cf61844379834521e21b42380c27f0e024df43e881c904a609fc341860b0cf6183433283d300d226f486793430da91f4613f86830cf61f447bc86d48fa309fc380c6830e12182c33d86110de60d1487886d484ff3fdc30688a326fa09fc38087f124aa1f423f8c6110c160724451838904fe0814196891d06663fdc5808b1f1756063c2028aec8fa31a2c305867b098e1fc497883c317791c0633d868d0c22182c0e488a326fa0e2413f8205065a0abc48e833307163fdc306897f14d228cc7c183e10fa20f0457692550e012bb61a48b1f176e0d8c1fe8b41033e4372380c8a314d2184430581c926fa0e2413f8205065a247451983e10cf61a34157838b12fe3e0c1998037090a1c023e8c60d17562c6492a848517362e942898ab084ff0724451937d07123fdc345860b0cf618343e88b17065e09fc3328483098e4e3450c8a6915160efc5768b9b09522e829c6c68b0cf6131c5ad8aed17362e8425491fb8f162a225adc3c3079a280213fcb0116b62eac13f8a190786280258bc7d10e121bcc1a288a307b51f460e488a326fa0e24346860b0cf6183415882ad065e0be43e886650906121402d80630fe24e1c1f08701962e0ff40e28700977b1c643c58ad715122cc634b90b4962f2ebc58d81b88fe329a43f4c78b14cd1f46346867b055a0be445182b103920cbc59882771fee0d245ad8b71177a2c7c87981df0fd21f443f8820d271a0d8c58b8bb707d20f848fd89e4a71b0d2437d870906f22d041fe819f240d446e34d911aa70f28cc9bfc78b14614df61c681c89f1b3e34488519fa6fe27626e5c9f90f1627da451c1c91fee1a2c305860d11464bf476b901d17223cf44bd896512da3e344778dcb129624ec38b89112032467c4605349895229da97ec6830cf648ae17e86d491470724305860d269209dc451806925fa0e3491552fd8d0619ec4da86d29147)) (q (ReplayFast.packedGroup 6 0x1a0c346867b039a287416f837d0da107360e4891f1242024c1ee868d0e1244ec1f483bb0a422782049c09306964822049c1c9012619ec37983bd0f060734525434b8126072433d86f30696292c3c087d10ffa2264451806d1de522660e480930cf61bcc3c087d104a2247c49080910df61d8c3308f908ffb19ec37987810fa219040e4860b0126291490789fd0d3617148068a41147228f49e589988fa3072404980910df61bcc3b08a4917261e3c2ff8a428697072404980910df61bcc1a587610a871e2c524434b8392182c0498a450e2e1a5c48f892101221bec345867b0c1e1bcc32082510f1a1e2c5218a490ec624dc51e924f238242d451c41cd879e2662049c1cd0696150c3e887fd1132150c0e686fb0de602443b0866104a219ec029809312362c1a44cc7d10126226450f9415146122663e88543039a0d2c3fec2f907b51f460e6834b0a86024c3e892890ffa28cc3c68a2a8ffb1bec37980910ec21984128867b00a61ff44bf8b068ffb3ee433d92fd0df61bcc04887610ec6465c3849163029e0d0a3e8c543039a0d2c1de809301221bec305860f0de61f443b0876304a219842b7924f11321ff451692fd1ef92266345867b2382131c91980a28ffb1bec37980910ec219043fe8a331442082451247fd81221bec37987630ade1d8412886410cf6014c97e82f9126e09fc4bf8947223624d23e8c6830cf61b3c2a18093270e0734451806d00c612bc98c46118c1a18441218226895f236c02386830d1a0fd47bf88da839b0724341868d0ffa4b7c44c81cd07f62b843e841cd86961ff40e680910e1212bc1e992d90d1a1a0c0e4837d05c2024438486f30c16184446283431fd203840a590b2839b0d2c1e981c90ffa4b7c44c83a90d1a1a0c7f48709012212bc46d81cd0d161c1c2cb878b01220724384860b0c221bcc4eb89f7158e2b940ad8343118a2d4a46dc70911b507362a1897b0d1a1a0c3fe8fe9069607243068611039a2bf41d4852105be0b8c11380e112cd2bf61e9809103921c2430586110de64bdc572834324ba0812572cae515e3038474e4ae58d061a34306861105c24974113496780d607520e6c54313b225ec34686830ffa3fa41a5809103921c2433d86f314d20f6c4b38343055a47640e683fb13f205645a541cd8d1a1a0c3fe8fe90a86024438486f303920d2c4bd8967068619ec1ed82ad23b229a44ec8ae105c2073416f4ae183920efe1be92d8839b1a3434187fd1fd2150c04886fb0e0e1c2437981cd077e3c340b08ac892cf1a343418fe90e0e1c2430686110c1e3b3419c82e105be0fec06081cd039643d21dfc8f116960b641df48f1806a1844307808301ee00a20b3c16726c6261244cc6830d1a0b7c1be8bb69037096c7b147fd8c161a0c33d86110ffa4d1c04987fd0a86183430881c90456024438486f30686206c2098b7916ba2c2c1ff481b93f6246448d809116ae4e1c0a580e521664b623fec7fd07a60d2a3fec1c901220fe45c1841316f1150e3fe834b07aa483c04881c90df61c2430586110de6206c3b08f270ec6198c4628343029e486c91a92fd07f2150a40dc3d5241e0ef41c08a67142e275c12d8f8f104a20045dc92090c162b5c34d868b0cf60ba44518285269e120c04784c715111ff61a580910d0619ec5c186cf0de60f540e483f9241e024437d87090c161844462834325fa1ff479387630cc6053c91a921a8ffb07241be83f901221a0c345868d0ffa2c2417088a3171a11fc2728b8909a2293c405d41515311ff616892088fa3071417045438df619ec37987810ec6104c5bc81531f790df63068611048e089a1a5c37d1732150c0e48091069511b62ff876286971c2434683b916fe11b430686f3095e0cfc1a085211d9a0d2a2a1c543165207240e183fa8a8702445bf81c90e121834379835116c23b3419f446d808a011c57e43bf96862c841a88b4486ff24dc3b1437d8392183437980910e120cfc76680930d061a34305861106fa0164021891b040a0be4170437d81221c24379834101261a341be83b906fe1de41e18b5b0fa2247450f437f8e121a34049837d0772072430686f301220cfc7668683077e287c534920f0fe20b8416f81c507f50df61be837f077f50ec907948a86ff024438484af03921a341bf8a1f076614841ff437f81221c2425786f3068203dc78d80830392183419f8ecd0d061a3417082e70fe20bdc9078a6907ea3a721bec0910e121bcc1a091d9079e0f344ca891d13250d2e40d8afc812707243068611056a08ac04983f916ca082c570834b17320f0c1df8add241e284a1a5c60d0c22072415a822b01260fe45b2820b01222e0c570825f0c162b4c1a88b2d06961c2437983bd291a2094400837d15ba483c50982eb0d360a0c0f6930486fb18340e48611056a08ac04983f916ca082c5788ae081272c0c9a08b0316021c2434683b9232e024c105860d03920ad42a180910de64d341ea834306fa0d441c088f10c1a25b404886fb0d1619ec37987610ec6458c96180e701c647047f88a8701ea2b921bec60d04162b740e482b50a86024437d868b0cf61bcc3c588f10ec21d8c8b192c301ce47045c38a868127183430881c9056a08ac0488b5f07021c243468b0307721bec379809313a6275c35d83d313262e0440588991b5219043b0409396064d0458087090d1a) (ReplayFast.packedGroup 6 0x4e3138944801f41f449d400d801e4a1c3d986a5087e004c5ba91a90019004e3d9800f250e24cc34c86a5295217144aa88ef128a017c02e86412912025c28c827e801b014c02e800d002600e403180cb1276117c40749b984161c92407c9b9197a32fc2678cba8f67203c030805f00ba018c7be400f901e017c02e806100c63df400780531231003e029800f0a322e8a007c00f05d61ecca5c46778ede19da3d9c0910b8a1724301880f0ee60034009806100c61a94a3a84a31636190433286bf1266251449d89550d2a1a6475286bd09161dbc12a87b296372e3c488400fa9721724007843f926610cc4a2400fa972171401a8033001e003401c8c1f19d610fc1ea81811ace060c4774b198d82464258bc4ab1bd52c4e0058ea2961f1c743c14b0b8b1a0602584c6bf20fd241635386a912092c0e2d287190d3a405c44a481b8dfe002c352864d10363d82314c03700721ab43144b018d2e1c6421985bb26bd25963508f549297081c40f49478e6e19343af492f807a4042467c26d219e0c5c78282210e7e4b0446745a980be017401c806100c616a43b58f7c887f10fca4c4907a3ae160247fc5bf27a1206e190878286f31ad41564053928a0de4029862791de146448883cb101e259438d8bc1123e002c0198039234e1a9449194a91f1e096c2cc882525ca24cc2e48faf20fa25744aa893b0bae206a029c379128a25ec38c862712ca3e340298697079a1a9c49985bb08661df44698891108642a474c92e511dd206e27d8f8f104e1e942c0816111dd0de602f805d00c2018c47f881b06f2002c4b9894522f23d74407949d12ca24cc352901b0f0217144aa48ff8662473c810481b923e25144b987471245201e34f881a8c4f00e43b5433192e6247c19894150622248a1bcc37900e225140ea83f706f201c400988ff0256201c4a389070c4e15e4497845f1dfe24ec4ae85d712a9189e1fb8627061e1512313c9070aca004c1fb812b129615243a080370072088422f854729923bfc27b91410c4e24cc4b2911912aa168c570c71b2001252e3a08373009a1c2c110845f0a8d251e1bc807103aa23fc8949233246a0314755894715c206024a3c37923ba01c2403c37900e200cc01c907d06f201c40ea880711fd24be3c382210eba0132403c9070e8204ac1fb80130d861a9c40385791f96117c2a3870b0f461d7436748078bfe201a483c74102561504a20870b275523fe1bc8071006600e447f894b126641f4483893b12aa1764397895c91ff0de40389233246a23fc252801320ad241e4a585db127523fe1bc807103aa23fc0098461006600e44a5896d12ca10cc4838955296624ec2248c531f1a025c47749078bb624ec06284e891ff0fdc00986c703b2088496694971e7920c604888178e82002c1878636901f1c8ca10443f80160c3ca2a439b978245e21bdc6a30c510de6021804906f213a449e4379809207644b78605008e010c022843f0d7223fc1fb82dd009a46ec40782e906f625342ec85db12c225640b988f3124e0f043b88635128e13e41bc8f6b0b1e24d42cc85c512fe1a7438c877d11a6234446b93d726ba20c41cd841486f3011c022870b0dfa0de231ac04700861a4c34382e68bcb012440b443f809201142ef85e112b225343a08efc85af002c35186590bc9021e04386a7010e44f435182d71aae00fc6958635010e1a8c7728d25087e2ffc2548907125e09ec30a8d350d9a357a31ac6a9010d10fe04386a90076488c64042d79aa2079e23d843e810f00ec64080e1007e34ac89e8b3f0076320416b808703ce18cc5cf41e7a27a00fc69582d7167e00ec6408087167a13840f38225048609147a440878196008400f8085010e18d49e1845e85af00ec640803f1a5644f459f8b3d05ae0b3c16d84e10d2a3fbc3684afd82d60c7c97b4aed9df242c41114ae987c6287a572c00b06692b8674a85ff25a12a7e147905294fb1a648d549f78ba63c8c2e649b9937239742688e589373136426a8e5683df07bc2cfc59f153d26ce28992048fef1fdc08c47bd8f7a216427a49af84a63d3a4b3c9b3137211244d748cd81e22332490c05703b523c609b91208d171a0c34584e691b7070c7a548b381ca3a72451c0e502a6075244cc14521891ff62cc86008fe303c408d47d19f663e9a3d5d3791d9d1bce0a58ef28b7316dc2dc8a7c8c23052c07281da8ab7156c2aa855e813301dc06c8098877f03941bec15126ed0d2e0708ed6839b036c3d541c982a24c62049c2a1244502460e6809307ca024404983dd03922bb4577409181260f740e486830d1a18340488ecd05be0be43f8409181260f740e486830d1a024417c83bf05bd02460e4809106fa184496c409181221c243798343067e0d2c04983dd0d061a3416f82e7008623c437d437f87ce0f7c4f2434b839a024c1bf83df06950dfe04983dd289d0d2e0498409039a024c1ee809103921a0c34683e707ca102c4f28a1f16e618441738b5f03820d5c59341cd869607240e68a1d05f60dfa37dc8b307b50dfe0e487d114960d2c04983dd0d061a3430881cd143a0b9c071891f1242024437d86f30f1a1e2c521837f14911f4604983dd0d061a340e4834b0c22073450e82e701221c24379920f13fa1fc43fe83431332488c0a587d115d11ff620480928fa3025c779900d14710d2e04983dd0392))) (q (q (ReplayFast.packedGroup 6 0x1c642d28c3f208a4052030c97912e2018440286a50e3a52a43c185990b8a0ef428c88df1216211c1ea8902908f00ac016816118a632740cd480580c21464484406180c24a1ca5591a30b3217141de8893250e24c48d183bd29561714017880511d21e844a780530cae52c2402c6a123460ef4015802f00624e3c5a18847100a0a0417482eb12c6245c3619240912700ac018802d1252239449f86a1219a211c3f2819c80c3250c2a4802f006200b4475871b0d36186c449886100c21664a5548eba50e355c2a4802f006200b449694ab234616641de806111d6217475d4d578a9200ac0178031005a40bc75f8599077a018442f880105020ba4a5e4d518d424332695c3010dad34963548fdf183e2dd25b7c00b16dd33be0e881d300e133ae320862a997f195c7d24cbd8eda13ec8148e8099771ce48ce46eb8dd60e8a64ec7df09f621749db4c538dbe1b74015802d02c2066c8f587dc987f13ec9db4abf86a243723e8c14703860cc2257c7d10b722afa006c00d095d14860068520983f00348594bc3801a3d1a5e0c00d26012efe006908c92eb00344ba4089801a02225dec00d1ed120660068818977700345e14439801a10e25dcc00d19dd2ede00694808637003418d4baf801a3aba5d5c00d203911660068458974b003497f416d801a05b25d1c00d23712e860069310973f00347924b9d801a46da5cdc00d22392e660068f7a972700348d94b8f801a46c25c6c00d1e412e260068ea6970f003484e4b83801a43ea5bfc00d1fe52de60068ff4884f0034213438f801a0e3a49bc00d126d2c1e0068b0696e700347c848ad801a22b25b8c00d1e5d2db60068f1e918f00344634b6b801a3ce25b4c00d1db92d960068ed2805300340144071801a01c25b0c7770eea05f21d8d2c507612c5e5b08b171bf212a46f74b17895a2c5a5b0cc271846129c60f496b89522ff21d8c96b037e0ec41d481d707f60ff485b86c30bfe478ca5583da876325ac07280e901c206fc809941107fe0fec48e83b116260b84772909f1d9925ae0df896b20260fec1be8b3c92d706fc1d481d703aa15bc85b83fa92a31bfc3b1494980ae075249cc951129224e4426896a96bf022c25144eb8e2e3a2a114c22920e2091c3b342e3801a1b0427580891e7a031434982e305ce13a417d82fd089e07447644a738e3629ca5aec78b15ad2d6e2ed8f6c841f00bc1074b598d324f8220dc5e908352d5e3b794d083eb00fc0fa4b55a7ca5282594c00b16512d4e38187b28b7316842dc4b4b8e2a424a5a3c49123d9213635c884c968b1a64a444b438d324e725a0c6992661145e1888516919f0fc4467422f845e496a41bc0e5226d183e3078836961b034c5864b3d801641b259bc00b20b10cfe005833e868b002c1a2434180160d02043c03d010d2cd60de91bc96671c6c9724b3187964132596c00b222907d60ef81f4874b1a9c1d24b2984824c0a079c76f01e52c9e3b693d6964b002c8b54b218d464ada393c5a7271110d63938434963f1dd496b4b1b87be41ea573c00d090a09447c84ae58c4225ee210924e92e7002c3198ff892db0a6494c495f835e04dc0768529000a47d24aed0c32761255600681770d0e126ca0d49458cf219fc272493b8092011428192929267354c2688d5692473dac8da8495259241047b78ee109961ad4936491fa00a13a40639132912b22548bf8ea492330b540664911829e480448887390ae524460a7922f24010a8e151829109c10eb61ed83ad0687002c1a1444b8896318c2358c5a889711a423a8c5c84fb1a9c8d4409984fa062404c40058f8a20e4059800508952416076922091df00ac06d87ac8403044c012806700de080494d93808ecb1cec3b248af801a1bf43af928504a6413a31fc0c50d920fd481544eb801a1b2439e845b0c7e5244275821d1e5e3fcc09385468f67053c5724629871a002c18b901306860f4c772462785760ae46e745a9993a323c15b8cb68a3b008401281808a2f002c1e9833e873704ec09c8e1c8267051c099433186c643fc099c00b0265018e09d811a80c3147436e851680bf3cec7568ec080bb00340388f7b04a21d82029c6a30cae4a9201cd07b1052410a01bc423249900d61b988af06e900ce38c85a5202e4c52008c6bf0c9e1b3a007c6790d120ac2006c0531232003448882eb0021003631380330d3a014c48c800f12460f841e1825f001a017c02e803900c2018c8338f7d0e2e23bc2e08f63060e0e6c48f403380a624640198037007224cc00882e905d62444482835905590046006839b0c4e003c49183c300a62464008806104460cc448f8013103e25b2007c6270eda002c029805f00ba00d40198037007201840318ea3077a0f4c48c891111de1a7c12b87b312aa16b42d489330c523df430187170efa234c4af800e8b53002c01a80371d4623bc31387b312aa0f4c488805312320ef4969880111a61e2c2d489728f67189c0058035006e3a8c1e9891111de014c48c87b312664b4c40088d321a225123d9c7b3006600e483e47b38c4e24ec3d9895d12664fdc5b6495d80a6246435e800b006a00dc75183d31222095c17586270d3e23bc5d1876d00664b4c04b848b15cd1ece02e805f03a9189e006897a887f13646f943598d26131a160c4fd0b0909fe1ef83588027097c160400d801a2574009878f12e5) (ReplayFast.packedGroup 6 0x14324c3c991130e0f344ce4ff38d6a0a5434a4eb189223ac2602c191032630127f8c183030e06146234fef8d6a0aba313c2d11d090a9e05282a700fd16e638683210ec116a631385a90b7237927f4d3e907b5343e6878c650306366a7bdd2c71b2605ec5b88f7a9f7b4b7478e4fb98996120424b40078272001a1acc68106b1125e2658021092e41927d9c49701193b067f6859699373b34760834293ff0f3c1e589fe887f10fc64d4fb184e6032a629c34118a60cf253dc3a907b516e615f8dba895f16e425785c10b5a29ea7d7c265118d3eb65cd8340828703d40a1470986820cf43848292800f0d440034041807a01027d3c06f1f4d3eae18983429f4f01ac2bb4f918902108492f49e387820f3c4f146838cf21a243418f1905591a361288ea08c4f189c2d4429f86720ab2147c28f053e1a5233dc67b0d1a0aba4ead2750149266e4ea83c313353e3623e84629f070a448354dbf84b647ca69bc6030c0a2b4a4f0c37f13c10a9669b8e0306ae36fa149c2a505253dfe33f93c693870d7c76040418082270a7bdc08309cd3db61a783571b813da62738f6389d212642304e1589b238527aec047048601c27aac03b18fd34be69784a91a613a860218ea09e97318c06b8bcc9e930d441c34f478492093c19e4c3f8e7630fa79cc04301be01c249cc249049e0d0a47ec93911f93cbe1ba8ee50c921aca792c34f21b936c633e868f099136b636393c899a3012423d8070939703c40d291f093933b047668344938700ec63d411d81da04724dbc6a71ea1269e2ea89c6932f1c0c37c848508fe14f24c7c7030df205140a98540931b05844cc498b94b60f7c520420f8282083a195c00b06561c324c4c9891bb208dc6d84989847208f46d647d183861f443bb83fa92bf08fc9f148e1859e22ae1218222800f0ae4003488f9d6a3f6a004c1c521c100067db851300020024455481b88d2133c4af47819a3633440c18bee88db4d5c386439d8a320e741878f271e5e1bdc35287810f060c8437f846c873b223c7938771061e1bfc37b8f39073a265c4c791a31036014c7c783211396272441288230ec2224432089b7060a1bdc752871b134e420c7d784fb13850e7679c898d286a1bfc37b91a306421d84320830f1332468c1de888f00a61a947938f2506260c5438483050e0a3d1c1ce8f8f04aa2384508898b13113d1e412889113a226b475289be931b3ce440d888f1e4e0c3c4e3899913a6014c4c986a50ee2096c7c7882513a21a6ca0b89b125f6512a4c5c98d177605944c54f39861e3cbc793488f864e223a797c999282a275a792cf251e4f0c444cf4f2587be0c3c4cc4f2389fa408ca354f218016183439f91709e3f2db478b4f1b89fa17742c04efb8b4a4f9c77d90149e33002ca2e4f058276149c2af48cd81e211d4466855512e91386146829d09c13bfe8ac91a09dfb054c2b94edd89f216f45704ed38b8a4022764c4f90e6a423a760c1e9044d3aee0b389e49d73282c2ea8a089bdf37bc7254eaf9b0a36242548c069d4f0fac51c4ea38c0a291a40cd2eb10313a8607180709d333a645ef80d919d93a6606d80dd17ad3a3e7478c6f17ca061c6064e8f9d1e368c0c88ce69d1f060c0c58d169d170114023804c9d0346ec0e780e100e13966023824700e1387638d8ea1267537ce33f86791f6137be2fd8e4e981f14944ba4677878a19da018c73928861d7a017c031005e00ac6074971a42e088a20dcfab083521de91992350301106e20d8ac08cef096c35086768dd73a3c43b816112e2160433a86ea9abf002c18883d52501355e048946e993b444c772888698a70c4c1024c3f80160e343b0495b8e32256a5e1c49f1785221e187838d06852106420888710ba42f25c5c0af1531233e1118245048e1d82110c6c704da0fc411090cf119e3d6c04182e6849b09341298342928b0bf405f89450da92d0e3c68ac8929f3cf41fb869316e2086c96048138c8e494a408c221129d1fb621084408007035440988110fda1efc454800301612cae01e92ab08d6403a53ac0dd09e925d609d855f10d6018a4b8c5a12571255633f8687097201fc92448ab813612a489c47f784da433c1f8863512a91abe35792a484630c3c19f40078462001c3e180b10002000c3fb40b789aa02da298c4fd115611241ab853092c70f047e6494f8d8a4acc22b80c507ee0b9c137826b063600a409293aa8aff12342d5857e92871cdc324893f8e3e1d82498c1611f5914ae39b8b090c9a111c3af85490a5524b60f38a75088a14f2494d1cb123d245e9ca932c8cdb16942478033265a19b495a490b8d4a1b3a484c78d15b9240e7ff85ca91db09049dc48eb8f1e2a62474c7730d7e1a9434a48e58f1a2a6a46fc2190ca24d423cdc6a52351127612882431715087e39f86c52792429410f879b16fe1274825479b8e7e1b149e48974807f00fc3cd822e89cb12448e080e31cea1392423c6a11002210c04b8eb8900b1dbca02419b892610a2030c06112e2066c402802f006223b44b183cf0b5a1a5c38b861b165613aa402c8470cae250c4029089121d224e32b9088833701840cd8847879e23b20cdc061033623b42df8942833723b40308943005600b40cd884711aa1f8c0ce48478e321df434e8930833700ac01688470336055c8da8952908f1c643ef885d276e13dc7b58952900b)) (q (ReplayFast.packedGroup 6 0x239651886bb15b51a2ea51868a907f26fc4cf8747133120866ae93d51b451e4e0f3909f068d16e613191db0d863962108c2dd0d86087410890248b37245456f45798e823d7a299c6a7216903ce04891af01e5135e0b08916888b0bec17e807088630f6c17fc2ff060201c2217c3e915dd0d6e281835a8843096456c435b8ba6163a178c67f0d0e1b52177c78d15810966215876a82cb1e344fc40f383ae05943bb80f30a0605cc26b893b171a4262079c16501e62a9c3c683d5156103ce0b283d501e605945c88fe304b22b445608a9314863d944108fff159a28ac541848d0d3a1fac571425981e615ac39c8569077a096449a88e484b33ffc47240f382ca0f540b28fe301e62b0424783d31722290c5688739077a283c59b83110d3e14cc0198b0902ae2b3497b835a81e705941e981650eee1ce43d98b91166e14d42998b09121203cc029876b065a1082079c6b9161217340f785491a6e42cc399878d1fc62b244be897914322b64776859b0bae123c34d871b085e10c443d8d5d1a2e380445080f3026e0bc4177825904ba1e4a1adc7eb1455059639c85790e3a16e431b87730a064aec78c856b127642743528fc51a6e05945558a77151a2aa435c848b0d320f645298305077a36fc50341658af21dcc2dc850325761ce438e86371e321a947e28d370ad624ec84e835b02ca2b345418acb0d72122c34c83d914be0c141de8dbf141d0d6ea5583d9149e29b44d883050b320ef45028b9f04b6025c0ab8b31074505962bc87730b72140c95d87390e3a18dc78c86a51f8a34dc222856b127642746d4816507b20d6a214c6c3017642c21adc6b90e721c7431b830512764aec28183bd0626205c5e18321173e2ebc7b0815708521904223908d04b60e8c412889b268a18ac3998a3882cb34dc5438ad306b61a640b2883f0c820ddc36786c3145d36a65268a6102ca19041908f60931b1a9436a45b98af252ac35283bd0b72294c5538aa30b9626fc4c68fff151926360b091d510fe3d9c9d38f43144916e62bc86a50e721dcc3d985b914be2b044c68fc7152526364e793cd10fe0f647978f67141e3e3c52145b98af21a947e294ab0e721dcc3d9898d0b963ffc54b89b11522293c3b784fb07b23cbc51d83071636208c841871b0b722a524c6c6a51b520f647e283bd1e5e26345628a0b14821ae41ef8f8f104a20348438f43145126362cd887f1ece26347a189951be72c6c50e498da74e3f344c64da98d4a3f1452d8a630b3621ec44d83d91e5e28d436b86d50c821b0c6d445798af22ac43c68aa68af315ac39c85691be61dd42818f0f07b62f0c0058ec30c6e0c842bc4df3a14243342b585691be64312866cfff218b2a6c3c68a92a1430f6c44985690a92428486289cf14be2b045658a8302c2168a862cb430b3621ec3c6884315b20d6c54550a187b6224c1de90a115a2273c52f8ac1159605842478697006542861ed88930d5217340f783bd21422d0c2cd887f0fca43143c689d8a18b05840cc808f20d91b4e89986d2a1870f84a464eed95922b6438d8eec9be71ce41de89358d8242f449a86d11be601c400583930ec142f6827867f1f8d24d649a897f183d42d68a786d496af13ac34b8b5711a542ce3c68a4aa14b0e4c0384eed89f63bb42cd50a18f1a29a26dfcb9f02ae36fa84ec6a50d82126c827909c8b73014c3b585b908411a0e22a8cba8af3174c2bc8c1f01421a0c8f1509d983e1b4278cc7391e32014a84cd1610dd916e63ae85b921313cbe39c812b071a30fc7979166a12716fc86884eb142136a66d48a1e9efb007ca3449358cae198c3208c1f1efa082449a508f84122842846ca0514060594508507fa96a29827f6c657252a307a16acfed05a941b683684c8a0f71154014506d89264e02800c2c905a61a522bcd0010af141ae6c48c4b03063402697cd2f17d941962488feca0b351842e649bda44626f40e7505781c23f6a782c31b06e525962de896494e7169453947d18ede505a1b1c3630fa138762358f048b47168c70e4b0b81162c2a827c6c123d902de06b80b6928b1b0c4a249238b86248a5cbc13722a125560728b96823b04dc08e468f8d1e2552474c60d11d132ee360900496a7159465d465f8dfa2d4a0ffc65f03fd2bd638d8af4856700b41594ba587e22e92826c25105ad3f7e3b7946c95431dbc55047eb87ca1faa5dbcfdf176d412e6a58d8d034a394a822d00f02f940ae0388b9b04992ba61f48ae89f2301fc7c8502987c6267a6cbc0e103b5342e6858d970306317a811d049248a151a80ecd0f09aa31ca80dc48124d5396672c82de9e5f0fdc1878f2f110d1a2e274868b1f8529be2d085b70b6629ba808c47d08bd403e3bb90a0a01b273c4d885d7138d400600587609a530d3c1a68d289fe74ecc7f685929f233fcc7674eb99d72283a17bc2f71ce231bc2548e649cbb28c453383eb14913846500941513f912b64e089c70bb626c2253d373095612b470842f785ee31642538c6685ef12ac2568e5c85eb0bdc17a8070934f273c4d389c08d5f035c0698c6683ff07fc3574c7398e62f3c0c18c84980b061c6024b97972e4522733d0011ccd24fe242857285430f6c15083428b73002c3ae832d1f2216e2210cf1908424c84893893ea0131234019500189b233127c2cf8505853fde38d94569feb0c74014499d8842) (q (ReplayFast.packedGroup 6 0x22761628a270dbe0b1454e8a8f1c6a29e2162c2c526fe0b14511891b144a2b2c50e889d14423dac2e186f50c02074c7e88936913b16fc38c83c90d3a1df4469889b113a28bc751c8c11c67190461f489d8c9a30fa397c25b15e90b161628d410e5e22748fd88a78b8618040e89326913b38d444e472f8d7e229c3978f6b1e8a461c4bd48a7a3f638cc38888a69c6738d45574d418f162a6244ecaaf22f62aaa3cfce3314ed0b1644e8d41058a1b7e353872f1ed612542e191b50a121324300926d2642014c14c94bc858b0f24162879f0d3a122c36f8e358e32229a36fc25f07921db471a8aab0dbe4e6441290c28f3f0f2453b8a870b7e30fc320865711822a1444b879f09d53506751873b1a823dac24a85c30dea1c2c30081d324de3f447e089369d4728ec5658a8c9a830f245368a8d187e190432b892384122a5244ec6bf1612193449194b5113a30fc6a08719114e38ca71aca77114f0f845de489d9612248c3268c3f114d0b1616287191c662ef444e83eb1d4538ce753945914710b1612f876d147a2aac53b873507d63f34105869d0589350651e8a7715520fac38b8bbc914f0f2451d8a6d151a0fac453480b901628ea5dec3c90b8245e21aac4f908921cc446988d1113621949f788c10e4a0d5432090030a5d2e4e12f8a30971f38d471985251a812b3639d90b70f66404a4e2c9c50b2d0dde75683e127da0dda565c3df28b12ad62ed8fa889832a8c2608a2890af290451d8a450b5a215c8c6496185f23dd4a3c92cf247a3b347bf48ffa0fa39d465d470f84b64e622cfc5ad09fa1cb42ed84491e2a3c8c43d889b0e962302260c3eb11fd0f4617c9240850b273c260870f286e1c3c55a84c1177a283c1888961159a4bdc515825705d64a245688f0f0b3e2b0456883d10d3e234c465889110023cec142909128d6023c0f68a9320fa014c2158acb0e2e534c9d14acd89821c3c5de896115822b4450783d102ae3bb477d8aa692c30c445688a0f012225840b991031e822a9c51590d111a620345c98a43159a1adc5c78eda959b0f948438b8112962b325c9c77707e62e4c84e4eed8b9a3bb25decad10e1e024455a84c126821bc40ab817315962b042cf86970e2e0f3c3be88cb1e760b04a35848915261b0478b470f8982469c5418ab509822b445de8a0f0e1e2b0427e83111e124bdc51592d31002234c787d0d1154d3c2650789cd1506055c3a4c74920851c3e5688a0f07a22a0c34e876d139a05cca198a9309160c448818a2b04ae4b4c35e87fb10021ea4469870e977b535c2604635801a0fd4a60863517793af62e594aa9d1b123c784946a97470454875490781ae3a34442471b82e646ec5d144c18982297a2e3d2d324e2421a260d141111e171c55a8f41154e44042608ac10e3a0f042d394ab0b96251c56686050a3242dc5078a43060e0f7c75e89070e36106c565865728e1171e8a0888f156a3d04553871d09f20f04a5585c7128e2a0c56686050a3242dc5078a4304b63af47c7871b104a2b2c4008f0e94fb1c6c53e4f0f9e1e0a1a339c7710ce53ea60b08fa88b7313f499b442987ee0be421485b8a2832b4452f9367288a2b3c8cb8ab5154e16c48a05197911e42da13fc74b0e9a3822009c27f0826004a8c8c2070e4944be27c912ea2ff27dc2c84ecf88a24fca01cc4fd007112de0548ecf229a12dc3538081098545ee3888605113945e6666889ca2e309b49aa516b89522f428a8c3e1174d450652183df27a1215e3d288d509d5191623b864510ae13d289ec311068544e63d283c6a2530f6c18981f9068507a60f488ce8e03039c14c8700863b09c418e81eaa24338346a683511ba1447665c8e0d1bce35346e8800781aa001a6dec2bb057e36f210cc2192451376e6ed911b9c1a104c6f351199ade30a40c18cf09bb7102c2048ddaa22b3be405c51058cfe1a1c36750ff883638fa87dc00b068243d637f87609e871bd437e87609e0b35fc67c8183187935c68e98f4299e728ac1f08a5e985730ac67981831ae11306560816114bd0a9e26082a7015113062608f908cf73a2c782432b8cf60cac15450f184960132876c333055142d685a90a503463202866cae92149431681c907c85af196c16b50b5834e4292859cb6924cd411e8599047254542ce36084e7254619347b1426f84de3eca852ccb91b1e06846a6504b9b4635740d1904aa14319341b8502789c6409c27446d38d4e1b4a830c5f920c1427639d8e04a1330c3c1a04faf8eb61d5c3864da98eea126c7d78da8a11b2e7c1a0504788fe13a2552c6530e6e11448234a71804e00d24e6ca71150227345524dd386a2374a841c6f90e0a0dca1f7c99513320fbc4c24ff98c3e07ec98443ed93ba27f41f68a009c0b002c8b8431b8636466a609cc3517f60d446094dc79c0a371c1a88d428b6b16d4a478ab09fdb1a5403f86169f2f0874170410f8a4a043a2a9c3e3146914b62968a9d0aa6152c5574915922a311a7afc26b298927fe1ca90a4930f261c4c889fe9e63307c3af4f2f83f20b2a78cc16b266607e45dd4f0f83da014a776d2f5083539663308fec9b7f3fe440c4da98d523cc241fc83f13ad34465198f9714d12cc66c78d0703063142577d223014e02042734ae39482505452d493b94be505452149359a0a36340c18c4e922b2a0c04b8a0e9213319c68881831b39) (ReplayFast.packedGroup 6 0x1b5c9a18303287a1d847a1806f093a499c37b81c714e105b62f286c10b862c7c0b6826525e9167e3608b470d4e17940e8916328e1153e3278ece8a8727fc3b1452f95962892218c79f144110a65208a3913fa13f489c933687a320a499b41638e7e058a0ffc73b0d8a4f240058c3f0c0e195467741639b5a20420aec28502ba07fc0b18abd153629a456485db1f5221fc7b383d11636292a1e8ca690bb63ea443f8f6710f2219443d889b02c213f436183f70a36108456f872d061e0f4450c825b07461ba42148add0d72230433b86411e8a2a2a214c1d91746431a1e8c26305f251e48ab82070e4a2b721e3c4490c0a13f478a8b5b1d1a21ec05582551136464417341638d8605740b18a5b14aa293c2d6918d0f4a235428d84eb08622984a5a8a6682c705741e4842902c214bc0b18a8f147e0c1c3368a9c82c705842d683c902c6202c2ed8ec51636150a0b1c1610b5a0f243618163231a176c3d28ec5078e2c6c42b83d113f9058e51d8163163514be214852f084238d2297c52f231a1e941e384210f163c1c50b452f88423502214c15d156610a45208acb154510a61a98421861e0fdc8b38c3f1f3647fc32b8661085232720ffc1ff14d207fc142815d14662af454d8ac9156a21fc7b3851b275907fe142815d03fe108452d8a55149e299c28d84318b5a51ac3d288d509d629848c3859f14c5108621084311c69130637386e10dd219cc2c2443182c216b41e48d410bb63b143c593ad146110860ae83538f162b1a0ffc28502ba1d140ff8a1f14b6295452786bd0b5a176c247918d10f61e94425889b11aa146c2758a610ed641045848a630c0a112446087252146136c11a82bd015a2c9c32241ff82ba0f240ff8a27151e2acc12f85ad02c20f8448b8a9c83ff0f241a981ff084216b40b085db1d8a4eb46f941ff87921cec21885ad02c2176c55a8ec50f4a23541e384eb275a246c4fd8a2d03fe195c7f38d2b126d10c639d80910792143c4ac8a2907c2440455187190b7e2ef453f86a723522b143988669060a30fc85b838d213a195c330856f0f6625ec56682a1086214ca210c3c9098229021a9c3c91522288c9d6816382c216b41e488271ece1e9446b895b151905760b18a6902ba22740b18a9b1516122c1a98a4b0b36227454583c1156216f47838a1904b63e3c3508097104a210c599842109650d4e0ae889d02c62a2c54d8abd01221b0c3ba851b15620d4c56f8f070a9a28641ed825b012e13b456c86a32826500c56e8c4508923e3462044ed8b7a10cc599885f16950d4e24586c31f962b74a5a86b915b23c1c50c895712c90b16a5a8a1082bb058c534815d02c628cc55e8a9b0b363444525825f0d7a1b7c3d3896315162b744128801101a4b4c7e486a9143105760b18a690692058c0cf87711466146c55e8a9b12f225f412f83e10d7a0b1456f872d114e2a2c55884f90b7a1534005835315b213b4412885f10ce4e9ca46935b1696057c0ae830b085610b43ca88130fa62b7490384490a5d13b6400889b25a6286484486410c8e4e921a9c4330f6a21845a542c58dbe2ac454584f90b7a30fc85b86410cae15245708ad8847741244e242038892533a0b1c7750406058c44e8a55149e294c3f48a4d0d3a16fc28d87190efa2344469889b108613e424586c30eda08ec00582c506a6298c460864123b61b3c50086a312ca29821a9c81f0c9a0b3436b42c5946a226c526848b0a36249c04886c30176298c4b0939926ba1c9450083db04aa081c1a98097290a0b9a05dc81f042e181c4a3856f126e111405d8d7084771b0c719907e82c7080c162816304061db450f8a3514aa293c4928a530a36293439a87190b7e13e434e877d11a62344465880110ba0c249698a0103e62984449906714ce10ac5a541f38e321a743be88d110ba234c421889109f2122c219820916b242a428a84b309da08ec0f9854f0fde23ba0b1c20314aa287c5278a5302c62934162c6df0fd1058e2df87190a361a743be88d310024b4c50087e90d52226c8d48a63089230fc398864102c5080e3ba83c9058a22743878a79153a1a742e087190efa232c756872f147e3e3c50491db04061904523c209156d1cbe38782c5113a29e434e85c107922a7438c877d11a62a3c3978a4715723c1c30286b9268a2822397c6c31f962ae4a5a86050d722adc9a2820929062822387c2c5113a1cbc38787911596150a387c2c5113a1cbc1e4876d25e21c642df91fb0d3a1df44698a471e0e3504245878b142e1c3c56d4a478f0e504c320820916b91cbe1e48ea31db61a742e08ceb0e321df44698eed0e5e2b2c44d8a470c0a1ae446093450c82476c4fe472f8d8619348ed94b5159627f43978a449ddb2b2c51d4ceb8d862a3451e92ef0e6a0c1c7768aab0d7211246758717296a2aa2675c80728c6281c44b8ceb23b53bb6361864d23b652d45038aa90e2e201a76dca77159628e2751c6c307923f2c1fb8ea30d3a170476d87190efa234c7768e33296a226c69b8ad30d721c949a2820728f22842776d4b5152a38ce71982089db71b0c5468aab296a181435c8aa909d6234c44d93451182520c5034ea3879229b453b8a870b7e52d454284eb11a6226c7514ea7951229dc3a38a38913b1b0c3ba86a71ed612542e18b1f0e0e4b3c264826b20a601540b642c5858a227471ac78b1575)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ccc56281ed0d7e4b8c76f8641007d07ce188876d02e64fdc38d910326820f741f982c5079e1e2c0f983090d3e434453b8a250b82122c35e825725a61df43fd86db0f510c265038a030e3216fc84b41f391a6232c4218801101a226c1e3825903e6285c51892d315110b165468a23140a084c95690d084b3289c53c92d3141107ce1e781f30d3e0b145128a210b7e122c04b89650966096451642c58d7a26e49698b8112962a1a0f9c7350eda244c50389fb14061c642df84f913720c2450981f30d7e0b121e3c9fd143a4b4c51c42878892212c44d84dd12561c92101d14f1e89057e2ed876f0d720f1a05ec15f0afd00fe3549333094645bc211863a807305cc5c68b9c802700e401f8013050a52743388a5b14a614645008a4d012e1a94a3a8b750c8209440e98b45060629840628f3d230e19647b14039807e004c14280bd28ea0f0417480390a325274504821914f100e635294750406074c5ba825105d20f0405e857b0a32527418180c51e7a13a401b81631d4e00e4708821984b64d3c3fd8f3b1d5a23620afd41f25a504962468677078a049205ec28704321a94a3a8b7504a2080c0e9815f0a3202f2101cb7504a2179410140bd817a0c0a1c7c1d1183d0a1e55182198b8a126c3529438817b03140b180bd1e79080e5ba8f532352074460f8819006e413a0afcac70e8e290201fc03f00260a145278a5514a619c452d848f0bb6169c7ac887b10f22174432815f14ce2d2ca67842b0892298c005949d1026293481e8a6082bf210c94391a3149a0ef40af8a610ed6014c21581ed108e1464500415f92ca0f64500415da3064b4a01fc0130ee60a140ae8671071e1464a4e83d107d64c5c01f8161279a21fc3f28f671636080c10c815f141239ec53c415fa79a21fc3f2887910ca05842ed815e84073a9c73d89fc82bf057c73d8a170406284a0afca8904062a1a01fd31729360f0415a87710ee6254c559948714fe2b1c396825b09161a8457187470e2a086456286050d724e643cc8e8723021f8442f87fb112e0c2c1868b4b1cf60a1c392842d02be00fa1f5c77125422a8c54e8791140e29dc7d4848f0432096c350887b27322aaa1e8ca8f15222a345028a6d02c2169ca1185b8871f19c40ae92870a320f041c783d1262e0fac0b093cd10fe1f947b38b1b085239ec2108a38885310844fe43eba50e1dc4a438a7f0f36108412d86a109162b1452093991cfd0f461e092a115462a745038161091e13f4210825b25de2e9a1c7ca91151a29b450281610842096c51d830726d90a262e291768433076496684251e410576338815d144628a451293cd02c2169c43f87e50a3252744fd8e7b14410576338949d071e08641e0815d27360f04144948684330864536438f951a2a745518ab510fe1e947b3838f293a29da1c7caa302c22a3435e825f0ee21ed45548ebf077a4e9a1bbc5a709ad0c6e2cc94b885134b4c35083770ff50866548939b1519084e50292d314d9057612f8a6d14fe29e40b084fd091e176c8a841258db61302055c47f2209004e055801314d104860c58d7e802702ac0ae828500260494090416d84d63e5a090c59b265e031427493af0ba23cf424c85e502421b24552816d19dd0496142815d0026058c99780c51e7a4ebc27484990ba20486a5b860080bb0c3c1a1401380260a140ae80ab03a20494a388fd719763ffc23f868c8027004c055859b00260a140ae80ab00ba07447d086010b860484a658b19176e071491e8e7507b626447118a8a83974934274412183a2074c24d85e50d8a1cfc8e484e3018607140e0845708a219ec6778253216501762f2805d1f4e126c36094cb1632425406194b7004e0a2446381cb2615017624d85e50d8a1cfc81d91c909c604840aa80c308ae0c6c1c74013850a0574055821300ba292c1e08a3300262b72109c2190d8a1cdc9e4821307a233ba10cc6c508a2194c9ed421383a61b1439b93c9126e195410c82132452002c46743d18caa48a412287668793002c2a142138e6e19541099228871f2ebc46342198e6e195410c416d842e195431c412594662b241e093ad157a209c3d285b9151502f601b84e881570a140ae85e50156294c28d87e9197e07442cf8d2514c2424c5268b01038e02f452d40ab82ba0a14055816d024a4cbc9d781c7093905b61e485e5147e2a74183941507be1c642df8807157628240e88d24824b04940b6859f0f160e3a0b6c3f90792179436085d1093a10c40e88d250c020f6c57784292036388c1f5852e824b05b405ed4cb017a17940e88d25183e1b5c9a18f430ece17fc74940ab82ba0f242f280ab018a4cbc9d78f3d07ee204427485d1134612649068f751cea253ca5b82e907b6049471d8e2f1c6e38fc9b78d45074312a42928a7881570a1402e8e35050a01740b683d11fae02ac3c583c9155e28c49da87190b7e0f847b883a11ffe199c40489ba82db1794a65816d01861e2c1e48091155e26a45188a890e320f8434e877d1ee2234c0ab88011b524b4c50b449d8f1600e65248ac715120f7c0b0803887a30f243c58a89158e28c49d684fd07a10e3e5248aaf1cba516202ec59f00b9071e06291e90bca07448238f53088901760e385d103a2074c30085e50e76307c2b68b750dae0e3c02e91e90dee07040e286d8838f532c05e8b190bca1cec0e88c1f1a4a) (ReplayFast.packedGroup 6 0x33f2228c14b1de61b52218c14522b510a62fa85fb1c3d108602a8920883f060c68943eba69a3bca1e3ca6707c228c21c7c5a10b662a8a1aac72d118222fc3a942c58b421baa160c5b30b6e29da12cc259141508d638f865d2059084e29185291a85081e3b58a10838f33dc61c81911c41057635286c128ea02f679a86ce815b1a8412b815c807f30046b384a91ad10036142800d0026002c01f80ad07e61c6c82a82c1017a071c7f18a1915922b745458a3303ff12340ba41c78bca2eac3bb81fe82eb1a8430282570d760572056c2850026003401f800b0bca05d405681c7017a081c5258a1915be2a2c1c08097046a084c5194235856a0bac1f28c1d285a30b205ec0ad0d8212443538cbb11fe41f4048845708a2110484f864b0179081e1fa81c70bca05d455e8a3314322b7c11a8ad9040e4bec545420784ae0f2c2768ab0838f179436083110016167c0e385d1040d02b636092231fae2bba01fc013001a02b45d587770bca00fc0ffc26d15fa031431f821b23d22eea01fc00d050a004c05681ff07e6415438d8bab079e1e2c1a98235142e28c456b85ad05821a7c12b860309d600fc47288d3100a47ea160c5e511be153c6774259812e29fa0ffc3f306221ddc7cd91130e76002c61f90b703fe091c2428dbe846b1b043058fa50d46461c32d86591f8e02f49a6868d1ec502b60068013015a084e062863f1e7a13a47739104815b02b49bf8013001a17940ba80ad0f16292450b821311a6434497842138f16285c400880d25a60c248fd947d15b5081e30081d30ada24dc1c789ff0dae44143b0893909c648b40f9c0252291071e38d81c5299502b6142800d0026071c2cf8cbf015a17940ba83cf040e234c42181f3144a288451689fb15ea19d44b24207a12629dc55485c109d507ce4218801101a226c1e382590e6a081c5018a07142229cc0f94207a5a60c2454341f39416284c9df8b1882eb4d0429086c10eee099c1e993410d523cac78c415f8ada2e6205ec4e71dbe3cda05dc7310e5a2b6a056d1a9103e193435491e9299a1b5a01fc6c11fae23fc7959222801b004c0f9800d007e2bf41fa8abd153625fc27e848f0bb60c4482a92f71432055c0b7858710f6224444d86c301762a2c3078f45005219044608add04fa191c95f8adf015a2b6205dcabd1536176c3cb40ad83da1a6c3898618807f00340f9857b00262af454d803f017651aa01fca9b14661af42ed848f09fa1dbc2bd887b10f2212c44d8865007e286405e817515b2461c56e8449015a533c558403f90f2219443d889b112228cc4bf8a9b0122002c133905507a61bc49a086a907e62b640b5816f14961cd44dc8add0d7e14ac76f8adf007e3c4c78f403f8d522a2c905947f007d02ee5aa8ab0801b07cc0098285040e003418892f725da0ef454783f520aa28240ab8212801b0c4497b816f02ae4bb41de83f520aa002c00685ad046a176c8c687a511aa13ac05d92f91df640643888aae81771b0c1fa800d0af60b0450889690d3e02ec0af8ad285831b0c35186570ed63cfc7a2841e846b16b450282350f4a23541aa423589fa0b048218489298229b2109c48f0d3e0faa103c1f300260a1410982c5040e38d4504823511a6434454e42358d3e289c12b82eb091e02443b7880102ea1f448488ab7157207b4210931e840f084c2d685db231a1e9446a842925f2081c11a4429842646343d288d5085227ec8688a248853084c8c687a511aa21ec44d85db0122002c2d68207079e13ac508842113fa26e450986070e6e18f4a178b3688430c443bb83f3187e0e3485b873b222619243d986b2858b004c109848f20aa1bc49a083f302ae0b1455b83cf0d2e0fae0198a9c858b16b48c687a511aa0fac16283cf0f1613ac56b43eb945a0f3c27542c5a31a1e9446a887910ca21ec44d85db09fa002c2d6857b079e215c2758735137214ac5694213951e0b14502821306ab43445464213951e0b144698d411446281412b82eb100242440f68213101a0fac51d830904fa2a5a184c3e50d76421a162c4fd079e16b43789341152a055c27588d31196224479d82c12086122453686b50de22a5438b869726820f4c59281ed25c6186c320842b0dae25b4263423594621c4480c4207891e16b43b7869f2032081c36e887b1e2902b62ed848f0892230439290a309b608d40568644840f406436d8e7883e7004c14281f3159205cc9fb871b07ba0fd41f9800b26822a6c5588a8b1466292c50c848b25a61af42e387fb10062b747c0884517022594103940115b107ce0098777050a0c4404881f315222acc162830915fa0fd482a8a0b154643443c58ac708421b0c307827d14823d142868ac51f5e0d52184c1f315660b145488a290612282c1758257154643444698801113642440f6878b158e1a9c8d48ac5137229041f5c3f327d6221a1e8c6a709910c2651482c5079e2564548809104ce0f4c37893410aea2b0c42b816b15462c945aa81f909d63c7c469889b13721afc56242c5879e0c4453f85c1058a0fd497b905502ae05bc505830911aa1f8c73e430981221e2c2758ac715861a8c3b5841f1e7d0b165488a7f09161a742e0876d14521af41628a0b25a6095c3fd88010f52234c36d9018858b28a453f85c1079e2a44048826707a61bc49a085751586215c0b784eb11a6224444d86a91372)) (q (ReplayFast.packedGroup 6 0x163478e8b5e84272e3c10984b2964b0a7c1ed4b1fa6b2127a58dc9c1137e26644d889850f7a274a587c73900161d8c1908636900736843a78d7c8123024440140158122005215dc09105751d4e048875284d302441344639812218e22dcc0910b7110c60488430854f024415344b7812212da566c09115992c060488da886d302441b44afd812242e257ac0911ebd2bbe04894c495c70244797428f81220a3a56dc0911c090a4e048829295a702449924acb8122400255bc0911f212ad60489044956702448074aa5812248fa54fc091266929ce0488f8294e302449b8446d812211b21b1c09106c529ae0488efe89c30244270468f81221a3a099c09102650cc604883308547024415149198122246252ac09129812576048895c8cbf024432f4911812224423d9c0910f65227e048889e93c702449454637812218da165c0910595033604880cc93b702445dd49c581223cfa4ddc091272126e6048929086cb02441b249a981222e824c8c091259d260e0488ffa866f024419b498181224a3a4bec091166d01fe048807e92f30244896433581220cd2191c091064525ce048923892db024491749698122456241ec0911079258e048915e92c302448ae495b812242b24acc0912331255e048916092a7024474d49518122441a07dc09101f5232604888c8929f024477a469581221a52386c0910e19252e39c83c891031e2c3c847bd8f7a3c2c46041298252186a251c00b0622128a388c7110e322aba279c88109e524ae46f8984924f1a0434486ce824b0584092492595c62b1a490c0971aa1127e0108027093e231a48ec49b26e9246e6508c8d06a231e247fc3cf13b50a7e354826305f20a7c48e472f957a1774564427f8e5e09fc728458382b63c6c6e28583091a29aa477c15b1d7523962f4800c91bf27042ee89c691b33a1416ac09101c60b520dbc3e7036d233e06d8198814f02a49958067014d22fe24d93de915f389426a8caa914f02443ab83368a13091c64d40a7a47a029c05482dd003e44520e5c49b222e139c8f485090d12072a44ed1e903952216048836907f5219e37b895090c30ffc7f4484593a226b410489be88df279c23789ea8c1b10cc40741cb8c1a072a237c9f3041227e204dc46f013520a60ab90b48a5b17a429646df8dfa211236ec6df0db915e609585788d8f04e4414416d8d8e05b2298c7350a610806035820090bf1c6465e485782762caa425c47f12e5211e37a88ae908b142c5d245db8bb63c8a414c2331e911ef62f08ec8813712a406d87bd01352066078874f12e9205e0e081d49023278c4c183c3130103ce2b280f2800311bc000480ba24a478c9794807918a0d0a402d3190da908661e282189007205c2e5429385263fb2290c299231d127600b805702250aee073849d113d0a9629082a5057628723e8c07108a6089a3e7c6c320491d461878eeb0ea201323dace11142d1ec651083e114991e9e8b78fab04451e8e8c3872c85e7008c089400380060bca3cfc3db1fd20c4497b8fb08f331f5c0314419a2a61f3c20c479194920f7c533477da1b62e5a3a9c6cb29851d4639f93b9068511ae23a846a8c2f185c7d58274883f31a420f8d9e84d31c140819424844b01348e18224802b007c00a801d04d22eea397c74b0e9e383a396c6d7227e1b52392cc0517b6062c66e47178daa1c3e36b86658d7e1992383c23d046e36ba306c60d0eea126c86c46f18e820dd2377cee108bd199e3338c2a800f2dec5888b8516ce001c59740318e7214fc30c8541009200c445744a396f20eea15dc2bb09451bae23a8f8709b91b9e61c8d7d030633da370c6c3088a1b5236fc7390aca42ea36ec7390e3a2c3c07987628db709b47b946d98dae1b5423f86bf08bd1ace3a7855e8cbb33e46bf81871c510a9632e82a51a7e0d446e145b3a3a616ca34bcd49196a38246e680071bc51a3688e85f30bea391a32dc65b1c4119b6a0586bf0cd919ee2b28fdc8cdb19b433bc6811f1519d636091e90da919ce56385d7153119b636b86a90a66495415646698e82186496885410e061c1c31c46678cce06240c78cda8ccf2f640c28c028cbb0a941a7834d1a4d0dc631983708cb7332c7008d5d000e375232acf6d1a5234ea329c2670ffd192e68b818f18dd182e3058d7a8c93381c6bd8189186d1916281853f0a821cf445e42bb856e0aea290ce030a42377231fc2dd28f2488a31ec049083a2eba31dc53f0a821cf422f46398e822e449b8431f8a0e0c7c08345e58bca41ec274461b8a7e01245c146198dde1bd42a0460f81ae13544424499988e12646c1460b9a3e32146b680071ac5181e98d86070316061c5ec46079806064466d45b384c616cc15645c79bca32dc7058d4b000e373a2dcc5371f8515fe73384cf09aa330223cc75127f111ce2bf84791cde11cc72d457f88ea15fa2d9d0b11dee0b722bac4750ae9167e4058a4e8a571d04295458789aa133c64c457f88de11dc731446b88d611c472b447988e211e472f457588e238b22a7c56b0ad201c22a1c3f9039d14be90a91ca8a5704ac87b87a28a473604622818319f514866558d3f000e370a15dc2bb191509be10d826f16fd13b623a87b089bb11d42af44db80d2519226bc53f0ed2150423f91688983381c2038dde896738f42938d46894736e4649449d81ce2a7c8a644998306) (ReplayFast.packedGroup 6 0x99635a82650d2902d62ea80b48a67394c6ea82b71c0100563548775002a2c02290c49b29961b044f18fc68a1b0f8c52643b586220f541da44c381e62c3a25ccbbb0a7641e2092c5ab024907fe3b781fe87231cec8d186a50cae3f9c3118f6101e60e442b9449d8d3a402207ec0fd20d1108e4c289c70bbe26c21d2d23101e63ad21acc3290e190cee29285f111990c067cc855a85ab004ca27800c854b008421189d4851f25e49c24233a55e14d438642138d520052105c25316c9057e0af8ca91c36134470b415f82be328c2678ca482bf135470a41339266320205ac1610b424792051c5bb21a501ce2b2933880372dbc00d8072808727a430689f28037198400d864d16a6443445e804301fa028c22f8021004e2c840bc40a3a21a006ca65814501c2307a039c565002e01cc38e8eb680e7010c00b86610036198c32687390aca143c3008b070ba251d485b81328087006c330866319dd006e2b28bb680331ccc105401780e6198c3308017003215945db8cee8033005c03986610cc64a1c47288f319dd005e287804300e6005c37e87390eaa01fc3ab86ff0032195c13e928701ca02d460f815f003501fe35384910d823ffc03f828f2389006e87180e5107a4a0c30084b9003649b4051401ba5063c1c00d83ff1bb5057e35384950676170c2cb924f24da450c78383ff20a902d602180e51291005e00b804301ca01cc3308ed100ae0f22051c8c9269a414c430945107fe0ed486682a480371b2c147401780e61a9c2b78017092a0cec2e191bf1cb1005e02180730cc6198400c87590a1e2eec92c92871fc6010c03986630cc215bc79c85650c8209f4287801b002e429c47e850d2506255c18285ff127a364c05188210ef625344b7884d174e2502051c8fb11ea23e447b86050e62217a021c01900e6198433186570c8209f428783a50b86028c05a804319de355c099821302be2c6a109c14b22924c64012924f0a6504ce3b48133028a04b4434887482bf0ffc2878d570cc2198c32b928302be493c4bd80271e3a2cc45aa897d06224d043ab880682bf143c6ab928307fe0d6429980e9115a0c0c433815f20aa05f20afc3bb16aa2cc2021c0730cae0e9494385c3014617a400d8057214e2edc92785330086003498c4043976e12740248043095a239c01a88e2816b1b0ca0582fd014601cc05a8031176e051460f40b580e6195c1d28ee925f6028c361940b05fa0ad42e180190cc2198c320874504fa01843539287094a143c2f4846302be239494182d526323b5c8718135029608d410983db04da271464d82e7096a0ea44848fbf0d5e02d460b8c3918c230346358bff04660d4442b40b580ea0c0423a84f510a6213c43787bf0ac200d405a43019a2a060c6d042139c7a084c6248e39195e034c3754235877a314a0afc8f319de2c6a051c0730cae17fc1d24019803217fc85b4019803201cc33086570d4e41b200cc73b00e6198433180e5003224dc1e440479986354c0d08d98806b203c68685131cd1006601a8019281601cc32b801b216e17fc9279328806b03942878ee91191006639d80730cc2198c13e85e901462c1c0228019008e057c2b2924b1d1600d418b83fd172e23ca0afc73b00e6028c365850f0ec626d4147868f0c01028e03986cb0a1e1d6415d860080e71b5c882807307a21a9c36786c30146039c29040a38dae1a9c367910500e60f4407382350016057c37f84c30602028c14d8021254e497a0afc75f02be1d82180c2350dae441403983d101ce0cfc12789370c0108d636b910500e60f4435384c300b6006c11a92a5088108d602b805900b61c02039c5ff0ece05445b786d718020c0494385e900e62764098c00d03a901ce36b85ff18020c043b385c30d4e1b3c361910528e209f494385e91dae239447982ff00e612b473a8465243a131c012829b0532044c589819f270a04c41fc81c30692267c1e18e3119fe351c4d98e3c8263073c61f813080e708d423384ad132a1d9c76b82770b32129424384bd16ae1f0406581c500e6415442883e1133d2146725885118a12d5e1be90551a6e146c4d889c713a22d5c4cf47c1833e30fc9a08b5507f231447e787c11971300636b86a70d9e1b0c4da900682cf059c52d4bbd8bd217fc29f801321ae0032105c6bb04163c425ddc9691f452a967ec8aa48efb1df44584bb7808a3f825d5c3e11f0a430a52bcc3f202642dc33091648c131af43044a518e7218da2d2ca510b4a295a304c7710c112e3e5c7800c927f0c3c85b8c3f1f3624fa5d3c6050e6244bc4604ba5829642620fcc31303f12e8e02682dd16a92e867ab8986973b3c145aad13b16a90a964c382a4972f004c1878f92971f357c009400581ae134400248ef82ce267c4778a5a971b19dc1704b8592720c0a5b3d1c909d21b14a5b49438eee0e3418b873b001630fc5b38887154a250c7fc4b2b87be2caa5c1c99f07be26625bdc6c11ed12d9e18b873b00160e343148aa506e92d7e4e389b113a627042edc4490bb52ad68648ab496bb002c96d4b5b8d460b5c3674b5996e245f40144b55943a0f7c50f4b4b804e089a59bc86706812cb67278e410a26341a0fcc1f9067d2c8639c8b7f12f90f5e1eb8b2c8c4b18944c9473f8e461cfc5904b3387c616ba596c3d522963afc59690d696570f0c9e84b279b3234842938da08967))) (q (q (ReplayFast.packedGroup 6 0x71427640b181c2054c76b9137038a17a449a8b8f06ae158c5b48d6280eb0734084808f030631cc1218075025a347c058881a825b070c1b140b1826e060c084808f00ea0d2463980d3007607343e187d51162147c0588b71083d02c6084808f031e12640c1802d1a1e02c4074933d097e1d745b993e31b4902c676b8469226d01d6084808f048631cc0e681830c0e04b45d68d1f00ea02c43e187d5027a22c420f851f1fb611a62f48b8e816304240478e8f18e6073480e924280eb060c04781090c0e090c0968bad1a3e31cc03a80d3039a0d240ea8153083e04f43e180b1056a0ffa09ec18306a2358c069803b039a0d240478109005a1f5494f88b1120a18ca096c08f0212181c09e818f0932090c639807501a600ec0e68349030600b4074855f097e343c2f481d316e61e746b1860b0572438c586851f0f8604b43d7841f08d214e4685479d8212023c0c1818f09320d245b98d0f027a31cc069803b039a00b44b887c30f7e1ebc4af87b70f3a11a46d28d1f083e342c29c8ee692e3023c639881ba48640746d147b7827a034c01d81cd0692060c0478109005a1f543d7895f116211a4319cb791b49157e04781091a1e03a40338607027a090c639807501a600ec0e68349030600b40eb8e8f0386407468f860b0166206c64d87c31a16257c3198da4848704240478183126a1edc3038243069e347c0a2855f03b51ede0478109126a0d240c181510f6e075489b85e9081635b4991801b171d1ede04780e9081612fa121c08f021224d463986070486157e0748407097d090e084808f0306181c1a78d1f028a0d346b1813d039a17a4069803b069200b40ea84071ada3d7412184670f4e0ad49ee8b0d00261f0c28f856310de1ebc20f83830abd073604781090f6e31cc06981cc8f6f067c084808f030613b6070834924ba075476b81450c0e347c1a8834f1ac624d416c8970839b067c1a48183169e04240478c73039a107c74781af1a3e002c25c41cd8212023c0c18349170e17a4639807500762dfc0cf8b89025a2dbc68f412d8212023c98e813f030600b40a28363025a4c6430380251a1e12fc11e8479039a13b46d287b70a26315c21e9127094a487c6b04b8987ce24d25c3c19f03ad2dfe28f8349033e045c8718d1e96f3342c28f8ee696e708f411b8607065a35825b8c5251b452dbe0d78da296db035c908400588d200125b5c1a506752d6e23e8b5b296d0d8e1b180671dad0cfe18a833e8523187c46241cd827e00b423a81cc83cb079414888c4849309243804b5b8e6e1cf42bb4b598a3e012242fc25110bd2d5e121870081fb06ec07e4b539a0e339c0d18cd6964f0b3c94b4adb9c1a06bc650492999a6060c5f94787a14a0bd617a81a9034a31e217acc83035e3472155c2f504c61ad47f782ab014207f402b44258bc227020ecc97d15b60fea0b1cf210f0e07644948163084a4b2a590c0f1181d2c7e2858028817b1b0435380bd1ffd2c3e17c826311051c3e00b870f28152c1e973812b1d56030430d45a789f6169c9fa4b01a37e076a573d34d263129960578c9e8c97192c71f49458bba2c9a05fc8f9017e25147738b8c850f0f24036897684ab1ae49cc8255050d27fe1cc8ae9283920d60a88ed7263203848fc883493b7213c4db4241848243c2118c38903fa08c24dbc74115b5215e2a7885686b7140c47b835a92b71a948d180f3161e512a494c12b27551ba65d588090dd23a1a10bc6bf0ca2085c84240e388b6038a0bcc929136d04c6098895a808b01140bc453b808a14ea00ac045002927560228b589367011459049af808a2d6a370c0450dc126a60228b1e893f011424f499b808a42324a5c0451295128e02284a2879301141e447d1808a1f42137c04504dd153e022854e8073011401c497f808a33ba16bc04505ad25de0228f3092df01144ff4445808a111217fc04505fd0bd602282f4929b01148154949808a4c1a4a0c0451f5924f602289ae926f011469242e3808a0b8a423c045108d24ce022925891fb011457348fb808a413247cc045183d23de0228bc291eb01145e048f3808a2efa044c0450111239e022927891c701144ed4439808a10e2463c045177122f60228bae8dbf011436f48ad808a26a243bc045173d21d60228b9a90d301145cc4861808a3ed23e6c0450f99217e0228f4e90af01145c44851808a2e1a427c04516fd1f060228b78884f0114213477b808a24da3bcc045160d1c060228b728d5f01144564421808a2dc2098c04516d901c602288c680b301145b54029808a00a202bc04500e101565ff81a117a1011602a88f300ae10842f480450ef2016400d81308bef06b4690405b8f660d0202cc5f70089012614289f0808b25fc02280551291011602294b90b8a1082022c00b22ee015402b8059234e016c43b88f300ae01540248045177a076a311cd5b03423322306ce451a9a149c72745f78ef225dc3c5897e8aff1b0c5c645678a4e3322271c5f71be905e60818ff502f1091e2bf90aa8293177c56440e38e7a1b1479690c12792091c24281490ace01c427484e301c60bc20a4c60d28e605248608f6525611836860860d0c9a4ac2306c5350dea1b14a4a8fd309c6426c33f8ffd251117de64f84d11bf517ae4cd83cf078229922adcdf90ab637ea2ddc5f10bee38022adc5eb1bed14ee0058b9b0e19) (ReplayFast.packedGroup 6 0xa6c03d883d1766102c5be407b8486012c063819f016248f49708265023236346a58e5300f62e3c2f481dc80f7024c6da8e531a962ecc911819f00f6037c098819d03bb08fc724419d8a3e0a6c6f282371a9603c47298bb3176241541b78a590016067c1de8277011e074414981dd0e1a1ca439c873d052a0a94084832f033a382c3ef87e50272235c08d87d90fde22a40fb81e1116a13ac45b857d15910a961508d05238e22c46e787d90fde43ca14ac023257a044c59483970541077628f8bb3039a213c68281dd1162447c4544131a5ce276a08cc265018a02c4025923d25c2488c063905506de0a6c14a807b01be04642f481d1171e0a4c09882a5059e2da42b1861b0436074427042cf80164af416f884f0d0a1c32152c7410e720e5c122863e8263012c06f807b0162031c911829b06de415491e92e104ca031408c85e9171e0a4c00580930af20d0c193884f02621c3439c88810b3504c60988b7c85271bfc3858875045e151a08cd13103b644dc0a582a122521bfc30d841b02310996058804b2446415491e86b501be47dc132829303b644dc931814b0ea22d52149c5e903a23d445c78b55061e462c2a2838916d23344240853e84cb02c40259223018e0a5491e8bb3130108fe898833b1c9908be20e82a48263101c5ca40c78096488c05890e9018e20f43ba88ef169d031e063804b244602c48748131047e08bc5aa8bb2847f012c09886c123ed08be91e91f70922488c00590e90d6a01ec06f8265052608bc2f481d11ea240145c78cd113aa14bc19f422f83b644dc0a5870882631b0c025922306de031c05890e9080a090c911923d0d6a08bc131836f0016037c0988315047e052c07d81db055617a40378b8f0e7a1ce41138b5d05320b7a11fc3150682041c89b850711c908be82882cf2579031e12180b10096488c117883d2406031c41a9082845f012c911807b01be08bc0ed9137174908be118830f0bd225fc5c787410ac6150430d870315c502c602580b1038a20f4061c7770eea23ba058c04b169e071441e404b809603840a581db0162012c11f8c0b0bd22e3c1ab8d6d045e03845a791ff038a36340a5800b039a26dc1a78d1f007a0c9c5aa88e121020f549a08d6306720cbc181879f1ac235ec360822d04a2030c4ea81df0272366c6d280eb228e11dc8a2422f81c22d3c8ff81c51b1a052c00581cd136e0d3c28f8d1f033e0ad41678d632292258c0758739023e4c8c3ec8d7b0ff210041178d83067235821abc04b047e02c40e284031b190d3e68f814b069e0d5c6bd8d6309c32da446e85630061100e20184071b060cbc6bd423f847e012c070814b038a075223cc6f90e061502234cdcf0caa352c1a88e0a847f08fc0258c4f23fe352c0c48e29065e382c23c834906a2373c025814b08d20bcc4704479847e012c62791ff1a960624714832f1c160ce46da823901e202c40cf92130e9e1d347268e5511fa11a62098de4883f1ce40798762847f012c070814b0162070400581db0bd22e3c1b1823f1722462c3a0832f066e1e14202c51b175108fe0a5800b027a0704193823e86c7159401843278046452211fc409080a102c11f832f1a7637644708f6d148229240b0878b146a357c525423f9c0e4c8c6ef41cd8dfa0cd209ec7750b221bf44b1407580ea2ff208cce01080e3882058caf1009501d60c48d448097012c070824300ea0d2408c80f10162067c0e28935069e0d5c3038151226e17a45c7851f026e2da4233856311ba107c3a28974826f30540c18ce881633a3c070804b0486046403a80b11a1d046666a818317f902c60ea8153083e11d40eb85e91dae181c0d28381164101d602580e100ea24d40e28bad03aa3b5c0eb81530c0e17a420f874f0232060c5fe80b118be4aac4358e1c8163038403a8935009604640c18afb1fe2071476b860724ba02c208cc0e100ea24d40e281d5026a2eb40258cd501e204dc08c81a51a2d04de0258be3031212640708075126a2eb466a8b1d038a3b5c30381d502a6107c3a781d70bd249743ed88731c3a342c058c1cd21de1384313407581c202c409b81db03aa17a45c78409081633d403a84be816302c409bc1510812181a058c04b030603840ed81d50bd22e3c204840b0c0e309c03ac6af0ac61802025c0e118162d3c6728075016204f42f481d5033e0704747800b1a3e00f409b804b240e107c3eb87db10562e3c687851f0ac6036c2f38057099a133c1168d0b1f7616e429b8c5706260c548118347092e11620c7c513269104f66cb80b182a2181c6728c0b031e1264005813d1ac202c40e6c413097d04f60a28d1f02a6107c0a88ce5181601d40f683430dfe1c2c1878da30a4a150451f40b1852e0c9c9a691770df5012e09f8109011e038403a818f0932060c0cf81c5240e24d474787d90a4a20743be804b02a207443038555080e0e1c3638d6d0472358c6b082972999012e084808f00ea481c3e987c922a6315c3ec881d0fae00f409f818f0932060c01681db0bd2012c303832d127a35846d290d501b6366a025c4071ada217c6d2823f009611e203ac109011e060c1a481cd00ea038409e89350162107c1b18d1f01da0d3c1ab86071ac6054489b8b690bd2119c46e8e8f0e8a303a1b1c075048703840e0933e816303840a980b1102e347a058c13d126a02c41a78606827b)) (q (ReplayFast.packedGroup 6 0x2fd4922843d0c1a2fda313cbd90a2630bc922843d0c1a30c230dc4750e9e0d3a306c41724f5181e2f48bff103230e22ebcc3318aa11c40a045958e9e30ba2c7c4090dcd160e26a84cf196102be057878b171628c2057ca33015e2a6a2bfcec3134515f668d84131a310d4e1a98ac885eb0bd40d881b3035631da2b5c74121ee0dca2b3c1b3036231fa2afc4cd08be091a2aacc85035e347a298c01b21c511b688c84130dcd06463258cff03223122235cae913fe2792221ce53035e32da1dfd3410ca641541df8429a58a2cf220cc5fb0852374c6ad410f81da043a1f6c33d068a0c3c92842c38d4e131a15ec72f13f1071e51485d5144d01ee53c85e114d9019e8fd8a8a808f2b6c69c40378036003c3b386610cc625fc8718657002e45d4326864110ce143c07493190d961b340a5889f0a120d0c1a081ed03ca0ef414b8753269a437c01b806700f60ec41fd895107aa2dec237804715622b6450c87a1151501ee00f8f5b15fa4b1c89188ef00f6361c7578d851a3a337c20c8d8a80f70dfc1f68a4514721e8451e4067803e26140338f5b15fa448c814807a80cf25445bd8b1a801f006c007806701d2038482340678d82054447c81d5220a3cf40e3400f8c02006c0a8800f03aa010c4e0801711f21b5c357910524e606744df80610b8a165c4ec8173133e2cac1c6899880c317444858519254d010e00d80418bd2239429891a2801f005c00d80e903a6038436b94bd0c9a44d4007917513d6010c4f3400f88da03a4070860100ce15fc36b875b03a6006c2878757154a1d143268061226a1904a5e80d1001e005c15e8041250610942f085c5157a0f3c2214041808239a4099813b05850bb623a8870858717a47349175006a11ac54e8a251f1211241768df4857b11b430280e901c21804033857f0dae1904a5e81d3033a005c00d8a2313622a3c5368a950d761cc434c83e90aaa4a0c548876f0b06056c246887b0586228444d82bd0c5915562e28a9b079e1192243c567190111b607480e100ce15fc36b875b03a6006c2878757154a193489a89f5152e28bc93e8ab880cf180407486d70eb6074c00d850f0eae2a9432691350c8252f4070806700d205440078017138611b41c68229139235c437083bd07621dfc237804715622b7455e8a9b0f7a292a023c44308ca011c2f0803515551196546892314d9110e53c8a471539011e22485e1008d0fbe09b8d62829b00f47aa400f829a143c00b801b12aa229c3908113065e45cc1998947004a003c22186d7220a1abc4da9319090e3cf4232400f8aaa003c0e342b18d520ac21beceef06fa0ee2049c98507de26544cc8093136106760ce859929562ac40ce80170a6626fa0cec7fd033a15b42b785992956005c0e988f913461b5c49388f304922d5c35781dd03d506763fe819d0a5f15bc98c419d802e1664a5589a300361ff428786d705e2492c3aa858f0e16016c00b85992956067427bd41913b1071e36b86cf0d5226d20cec56f263206740e385ff0ade006c36b82f111f2164c07090472505071e00d86d70eb21d5455a856f03aa03842ff8fbd0dae193400d924d0c820bc400b93530ed652ac2a4858f163213dc0e3852f0a6717042df8a76838f091c5368a8d15c22a520cec56b038e157c2b789370aaa407c00d92250ada0bfc3548fc508c617fca55801727a64b7436b82f10cee220c9a9924b0eaa163c47682f70e160dd453b8a8b07fe16fc0ce8533048e286a2afc56f0ada071c17f856b0bfe157c28787b30cbe1d543768594838f15f42b793190ade143c3aa896d0036195c00b9175249615ac2ff94ab05e2164c9e982f7038e29ec53b8a8b0b7e1024729456b8ada15bc2b585d7088a1b5c2b6856f088a1b0c92080170bfe52ac4d1850f00361d6492587550c9a198c55a896d009615fc77283db1d060d0a2ebc56b0bfe52ac2b7850f003615f43ac924b0eaa195c55a896d07b60c444a1834307fe07947f4457d8ade4c6436b456b8bfe15b42b7850f00360bfc36b87590eaa2ad44b6855f91463a3a2aac6c323b6478c47c453985fe4a7229bd283095a14c61ea80128a5f2a2c5588abd1dba2b62094c01d00461d0409445218256462a22dc3fd07f61b249bd83751ed20b6616c921880ff143c03f40e388b6038c27482430a7d13b63c689ce858741dc8d6425f84be1ba4161416397f2318c2938c5a81534cac054945f0dae01a4033866481132a245268a0314fe505412d8161147202240b18a7714da2a1c98b8aa089c31264025441d8e76107225bc7b3216d12660de81d688ef45d436b4469801625cc84c441da16e1ecc64e4405880a03549324405992603645e444038f664262200cdd11bce0ae465c436f86de392c2f98e4686df17ec2fa8e4e86af1bdc87a428780160a1a0f4c6f703d10d3e0d28b20867f006c4ad433b8eea14820e5ce9103950cc600b866c82830504359432796c22b4a167c04b18e5073637a81cc854b14dc5ad4163861e058a14ac65f12f9048e39c856b00da048ca20410d827e0614086429380964072132c5d70a6108fe92087a2846f2adc54f41f796c225720a3c14706610786629865721f5077643386f70dfe23f43b0419d8caa11a208cd053096d037e47e8600818f1c9424c40b198a22f2c0d78bf2812702bc48d407b8a7e24ac30689c08097012c91180b1018e) (q (ReplayFast.packedGroup 6 0x10ee26292448873087401444079ce617ec73843c5878a0b121c4c5d914f10e0e427853c869f19cc56741218242363462781891c5104860908c3d031a301a090c19502410d36857805c864f29845548a8502c24e6c27d9337145a21fc78387e51cf62842180d4ab0e3a1cec2ff800f0ec5003600991a700190b960f38981068d006612b8018838f3ae417581c685bb08145ae42b79b7a324415b8c9e84e71ddc471827300510b3637882bf87120e2c02b424582a241bc991831124ba091497b83f522aa0b72159c6c3135d0ac64ca83e513310a7647c86d6851323fc4c2426b8a92065a11cc6a30d862dda0efc5cb297101f6964807c820b13e445d84490a96212203ec49b0eea170c35691b51ed63d4448f84c925ba01f4082843b12c210e4771826b2405065e00787668223498438740ef81de1d3c3a58c3a81df30d43a68c6c816f04440a9814517f601b45f3813500ca01ac0cb819f037a07445ff8bc501de0c0c15a8551050a147c5fc8475060202da077c19703a2051408881510296054c0ef829717fe2fec077834283bf05140cb81d1029605440a983410dfe1c2c2a085510509065e0a8814517de065c2078bf082070d0459e8c5302061a8c19341978222075c0a8814517de01b45f3814b00d6065c00581df075219b20efc17d05120f6a0cbcbef04ee0a5c14e851717d20d0c7be935904720c3c0818045064e020c1fd8ef9178a2fcc5f582bf03be43cc1a69382822305143328bec81df1bfc385854101af17cc142406d809e05140a5815301ae0744077806d0aa2273a077c0d703a218cc0a5815301de2f8432a8bde81df035c0e8804f0296054c15982b1026a054c0a58151028a18cc02780d703a2065c032811101de3144792834e856304d40a9814b02a20514319804f01ae07440cb806500d60f741a782b3139e044407782b118ce194c3e18b6d21ba2afc15a83490f4e305a159c1570565065e0ab82cd05ca0f740cb82b3830a148c6218b6b1891065e166834f01e2065c0778c67185211d406e82b30bf10d3e0ab834e85cb0b340ab82e5069f30d433380ef18710b961728407081a30f2172cc1b183a061479242cd97b22f5c2068bda85631f2c3ea912b0a961fc2088cc3517c23c9486e8c4d0692044460940d781ae075a0cbcc35184a10346224111859a21f4163916f056103be29288f081af013c3198157028a05440a581530bd22614333806d01ae2f845ef863f01662f9206bc157030a148c621861b189102ce23a834e80db2f4c0c28bf0809f18cc0a281510296054c09a806b00da03bc0cb85e903a217bc0278bd317f62fbc5fc8bff08ea1d3c0888bc500f2035c26a80b3120e1f0c252883310de18342b04111819a19b2027c15302a2051407781970bd20e0c2f781d100d618cc0a58135009e2be45f08c6b005a044428f852918ba12ec172891909be2362172cc63186a00f45e68f4b089613543e182e512be0d246098ee718d912ee0e8815102a619fc340877f0ea61d9c6e5411182ae22c43eb87db0f8a20ac22580cd02221a0414e877f1fd1112e6318bcd1e961354913411195f2236426685e6809f03c40a98151028a03bc0cb85e9070617bc0e8806d0c66052c0278bd915d630cc61c84750a4a0d3c4e580630a261f5c2ca883b1072189c25284bb096a13c448c8bc6809f03c40a88145032e17a4319814b026a013c6338be508ea1d3c303851f0a4e31842258561022221b2225c51318b239d48c391ca809f03c40a98151028a03bc0cb85e9070617bc319814b026a01ac29280630fb21f6c40e88730dce2bcc2eb874f0282013c2258409239649141c386c718961ab425a834918222b2c3d346e78c6603c429280630fb621cc0cb85e90d6711d40a045ef97da309460c8c230c3630a20cbc1450bde065c5fc466d88122fca0cbc1450bde065c319815300ca2ffc2f8804900623d022f7c1970c6605140a881530caa17ba0cbc63302a6318c0a58be1028a2fec33681d70f1e065a336c15300ca01b463585f50092252c56742b38a3e0acc2a582848ccb05440a2841317dd19562fd86548bf300f461c8be5047a00b49d040ef8bf218cc0a281510296054c036841317b230d45f780ef08ea17ec61c85251396018c3eb883b107229d425286268cab2d644664197850a065c28f877c8bf305442098c328bdf318c619874f03ae319c2f98285159e186420f455197f617cc5ff42b3847a00f428f8525050a2f94329855101aa0aca1c1c38303a217bc2fc8655139e17cc63746558bf205145fe85ef0caa149463746558706052c2fc8157028a2ff42f781d10c6619542f98e8e8cab055c4668d0e8bf30e0c0e881570bf20a1477881ef29563d022fcc5f90bdd194e5e881c518a117be1c181d10296054c6348be1030e273c2f78c6a870718cc0a581530ca618cc4c2865518ca18cc1c185fb13e10e0e32a8c650296055c1678be301de00b40a28bfd02a230dc31981350bd231bc06b8475007a1354292834f05ca0e0c9d0465582a6180431985f913e1194e6348be1030e261231fc74f17b118ce0a2863f033e05140a8806b0ca62fbc5e28bff03562fcc06686328ca706940d18652819b2ce406690ee8ca7067c0a8806b18722f44628865521de194a32acaff019a194e2098c28819b0b4435480cc8c7f06840d48bfe8c67104c5f6460d8a26) (ReplayFast.packedGroup 6 0x527428c805f130a267c4d6810f137d017e28c94b9015215ec1eb86a517421664a4e8079064e05745038a0313ba28049cd805f13f622343618f4d1d490576054857b29720f5c47785190d4a2e842cc949d0ee605745268a7713ce096c1f1893106ee209c53687a528ea1b042d3848913c64b520aec57b024a09fc52940a9815219c428c94b9293a166455183d71416271c53f816704fd047e9418dda81bf0bc406f91048217129c70c8e12815319c40cf80790bd21dcc56191a714b6271c009800b0a32527428f8a7f04b22a8c0e884330d4a010c0548ac7124a50543a0812b066a24b45ee8c5917ea042c2f190fd023d00dea5c85c50602010c01b84a080f340bc076815d00f23afc35591a50a320ef42e285c90bd2083400981d102d2097c0ba8a21149a29fc1f0825706ee05245364175a05e17a403c86ab234a083400981d104be17242e2851902ba03b40b4918703fe1dc40928ac5145205d40a4848b152107fe52d8a6303fe287a12fc6ab0d8648ac15941699d7e1aac8d287730f6a521c5008a03136e4e6c28289fb02d210d2106d02f01da461c0ae80791d7e1aac8d28519077a17142e4859911de097c50b94871402243c4898a031426277438a941509f60f8c02f939b0e564d849c59397105a216c4fd830b061a225c33782610d861b5436782e90c821054316874f070a083428a87f3085a1e5212fd02f0b8a1aac8d288ef02ba01e42cc825f04ff09fc52d8b3313dd09fe27d874884bf40bc2e286ab234a23bc0ae80791d7e0ef42e485990e46279c5268a7f0a1a096c02f837720c61fec536882728ea2dd436087a505d2432c2d3837b0cd64f3a0b4c32d0af1057603c86ab234a146481785c50b9229dc5518a53140e049610c812505d21adc36a407980f226fa0a4c1d302b901e635591a5133e05244c2807907c209fc4ca4079a05e461c4e986050d5646944cf85191326096c2e489ad0d4217144e3848d0ee23afc0a48985077a184c158899505d61aec12f8fdf28b61ea403c816910121fec5c0828303da07d420b843485631aac13fc6c30daa242c17d865912fd052635591a50a3240bc2e285c9133e26b4087c625138d03b632b85ff032d033e0cf85e903ad032e1299250801327e40a48a9a8003000400485c9233d0026000867705e20024474919e8013043c4d880ed0ba21a9436a86c3132a0024065898508462992065c10f136200241d0838101da174435286d90a0a009401086d50d86033c8d381810195033e09582b1038615046f040cb839e17fc45c827f07f1002607685d1135a1a9436a86c3021e26c4067867705e21b5c91e800908e2032a004c43f1bf612b421184a900123782254c99505620f845c8899e887f12a461484cf184103b600080ec87430e84271410f8002043a067c001021e0004067843f248a1b5c1788677136237ac26a8c9708e2032c36186d50d4a467a238c47f0042020c965845f11d23a242e8443f936210fc6f584cf1bd110fe4d883a10dae11dc30e8483087a1b5401086c301950e862c3843e819f0bc436b8df108ee491430e8483087a3ccc36a80210d8626c427180cb8196074c067410fa8ea467a076c5c5233d000617885e90e8a17fc00794bd0036005c94284770942165c9e992c5113213344d68d2f000237b429289c0800300046fb84a918490006238800119da34c4289810e800300045eb83a1199d00060008fb701da2fb2266cdff1bf637c4614800119e112862ff86d70cc619844bf80170036003c2e8892b06021a9436a94111bb50e0689a86d685471cc42ed427f84fe469c8cf427f83a6074414e410390620062058c5ad02b6405c78d40aba0c6011e28c8a16803319c400c8047037e07448aa92c902e6055c00d94cb0b36146c033919f0f1629242e0869d0f22299c54c8ccd0b5e122c50b8f750c1228c2023c0470a063bc42cb80b10bfe02ac29f40478032006c0e88503024e070c0dd88f5093e165c76991ff094200a417893232252266a00cc01b0032140c07e85970cfe1a1c0a288048033006498e804701633bc42ff8644808f0ffc783925d07f60914a0892c520ba040a00cc019008e02c476186870cfe4b74281931d24ba1b54380863a816317146e54047a996006428180931f2a372a00cc5030032011c0498f9507ce29243c58a4a812703848058ec0808f006402384cd0a060f8c1f383e9146a287447a81770db61b0c136931d24ba1c047ad863b26ca2d2a023c3e7299628ea00cd2c90a0615842ff931d24ba4d9430c853f21f21914837924527a61634962827f201618ec05880271352089c0238343105e0f4c10286a31d3e271432080930546025c54393ff1472006451042a3942e0e044fe427f8bfe4c74322858d0b8a4b2498e8645258a14fc92e906f21f2140c9b28775068620bc0f683bd29960cec36082a30d021a8c396875304fe019c8cf859525e2424c469889121522b5a2cacaad142a1e8456a45618a063b0c74a92dd24ba4c7431d85630e020bc22a8cc51189617c46264455a33a11542818e9102e214ea200c7410c6d0ade15b84008a834d2c64a453590521e1c2fb8c8683d70cb483881ea8a5306940d48c7e8a470c4441745179952068469e44f188ea4aa2264c6890cf23e72119c535136d03d607a823286b3002c1ac44bb8cbe27da119c2330285112e00583210e19))))) (q (q (q (ReplayFast.packedGroup 6 0x13442434085810a00dc7ed80370072468c04280bd015202fc20d8167050a0f5435290b70daa1b0c5aa83f91bdd02f639c80f3050d02a604281670a3200e401b87730152106c05e80cf269a1b0c464839500d601e404291a307aa146401c94b5020a07fc0a58343040a1fd42c78b30820b00dc7ed40cf806e076a05ec08502ce02f48d183d50d4a0fe436180cf11f21b3a067c08502ce02a43cd91a307aa02f401b83f90d4a1dcc5658e770a3201e446482d11d9600e420d8285072a3f6c5d6814b076224242fd84191cd228ea05ec00b0a323f445b181b68153146405e934d01520fdc0db40c580ca01a41ee80ce810b01948d183d529561a9401c80370b960e9485b81ff018a3bcc1068fc7131a1b5ca5e897b0d8602145aa83f9083637ba067cb550d861114a3340c5a34600dc1d290b7295601e401c85cb02ce0f541de804714be2b045218aa704b60f7c1bb807f152502fea558039006e240a05ec6a51ea61b0401b877312de015c47c87670da20d5c4888938815352ac3528519007200dc3b980c5017a019446480a8817b3d4c3608445017e3c0a054c5cb1d624314a38407f8d8214649978b470179011e0238519019e285a023d4b9234e04142cc80a90a3200dc0238a0f23460ef43cd8519007200dc28f8eb90d4a01e40ef8731140e28042a582c50546218c5028eb30d8201fc2488fff28e2111ca159375269a139442f41df8a32284a082c519008e2824352800b0f0600dc3b987390dba03cc7f3844b072a1d7c143897b041902a628c8039141501e64df8079020a1ac438e878301521dcc8d389c10e7203cc36e875f216e112c2838fe7170625ec0ef420d9de60bc483941df8e3a1ac43c180f30e721d7c3308fe70f361dcc36e8337006e146401c92fb201a1da446d8b2c820b00dc01c81de819f00e401b8ebc815300dc4e7827901520f740db83dd289e2e0a054c039138e01e408286a5015200dc4e7851f0a3252ac3cd80cf0b3226144c989d3036e26647c78825104e20343d283090b3a51ac4ca89ad1362031403f94711d6240e4a1541b78a321dcc0b1cc3f0cae1072082c99f289e02a601c89c700f204140b181570a3e1e6c4e9873121ae52ac2cc879b007200dc1fc90b70a922d7c2e584910151058e28c8105132600dc0ab89cf0baa00e40b1899f11de0fdc4cc87351f1e208c41388650f4a16744d694b90b3226fca358eb31362111c8878eb082c70fd41f883b4820b0c6c27e8037139e175428c858110fe3d9c082899320c6267a082c037139e175427e858110fe1f9c082899510f6203428c899302ce0fcc4cc830913a61e6c13c410587ea0fc44c281b7133102ee234882e810b1dcc38e87390e1900e60428039006e297c01b808502ce0e6414292bb106224ec19f8ace810b058c04289b1137e50d44d691a70176266441f879b13a61ccc082833f13810416a5d81048177058c0429435135a26fc4d8803710622704a5d903f13a21cfc1c889d3017604120bac1750ab507c60a591ff258a3a020bac5bb1bfa17b46ff416382c6468ca1a816303e205d20ffc32110cd07c601b84db09863bf485b4175810a059c1ec803702c6130c26d8efd041a43941ea8175093e10f422e81ff14da29dc53c81f10bb2152c0e28e6883ff025c0ff84ef0f361dac5468a8f1476293c54a8d371fed08365038a05041a280a0bad0e50582055c0df81f102ea281c502820d941213bc2ec903283e329b453b8a4d14f228e42ec854b206105d604b8e7d0aa21f844218ea914760f7c5274163810a00dc0ba827702c64aec4189493007207c42cf809709de509c0ffcc670be6318a0b1c175079609dc0058085006e15c429681630f12439471e8c45012e0e245364163810a23ac01b85710a5a50d40b383d502ea09dc042877309b643940b184631ede3c840f8809709de318a0b1c27721ca07fc0e0878f15122aec04b84ef02c507fe734878f0bb22aea01cc03902cd05d63c7804682d350541ef8a890b6e16ba0a4c37f0291059e01b81d682bb1cec5524085806e02140eb41498aa62782092c73908a9043e1d28fda81531cec01b87730d4a1b0452b94b50d2a30fc85b81e50f66221a042c08500730f5401c40858a321b0424d904f0d4a1dcc34a8085037a139a042c49b222e142c79e80a9010a139a054c037229244dc30b40959f9e160c65984d91c85022635f80570ca214e203cc0370ab101863c78f4080bf074c4bf8b29059900de02f94b900c217fc01b40618a3202244c991a7133e096c00586a50f060e7405494b9137e13eca4e89ad00f2274402f85990af617a43b989d7107e01844e0903d0a9a14dca3d8ae080c326fc27d89ad091a274434c8603033e1664005876f0af617a428f81d10e8226dc49683350a0a01843208895168a2b847528a7d012a155c44684f309a61ea2030c9ad137e10cc36b86cf16ea018449c86bf1362117c750880e8113017ca5c8599293a146405480790112043c2468043234e0c9c5338a0114a6259427d8840821f0224a4e91a714990226a4e8519021e280c12d8079150a1a6ca5c8a770bd2017c1cc8013015205841e085990af61dcc021808902921ec448b8a6c821f17a402f8399002602a40b094b90b32527428c80790d4a010c19381250f6a281c095874127362d042d189fb03da15243618669160d017e054857b07ae) (ReplayFast.packedGroup 6 0x16b455143cf8bd20f3a16ac73b05a90f3e081800c879b2e44006420786e61e3497c8a0f0036005c5048a03140e028c468885d079a065c2a4905f085610cc10343cd8c82195c84743c392fa0c021b9c373079e0f0c1de8f27079a4d0482d83b107490f361e783cd13250dce1e781dc85f70f742358b55106224fa148c6d705221b5214ac8210a521552048c3110eee002c85b8c3f0e760e3414a80910cae18a41ba425989da0ac2104c9a9249a24720eec2b1074a1e344e7899f03ba006c39d820913810416287800b020a42dc1c6841f0805077615884ed002e077408582fa83bb0b540ee89d08217002c1ab810a83bb267c1e181dd002e006c4e0819d09d6234c44d800b06ae042c3b089a10c82193412c4357801e0c863ae83930ada1c0436b410b85aa005c74b87630ec217fc33187cd11fa042a0eec2d5033a143c4cf83c313a213ac4658ead03ba0c044c98f8f159a26620eec6c1003627044cf89371e0e495c0a8814503a20ff40ee837304110b5638f80170a1e1dac02986571fce12043b0904906450ab61ea89be80ff0ab416a807f050a07440e983a511f21b5c3b38357017e24e43bd42d5855a229416a85e920aa0c449ee93e907d61a04344808f0da211449208806855b0ab416a85e915ee0bbe33b93e8855b0ab403fc5e900fd0ab60a8828503a60e9447c892727d10a9600783a484d719dc79a89268333025c0cc42599182274a104c999137e0ac4595819d064106e64e3804f80c22b04067801b00c22b04067804f141606e455193e50e320f3ca4d801714fe224c0518ac311a210cc104885d0a2a1904135404f83720bbc0dc83cd04ee006c0218017033a27bc53f90e504b22a8c0989015188e234c46a830110021f8c96990e71cfa28a40848157009e08e486782cf263211dc87181a101f335544b58d4e817f03e40748069029615dc05f87550dad02fe28780be840319f434882ad060103e68fe840701f2005c4aa40f9a3fa101c962877b0ada17fc1f085490296197c39091490b22009407c896f04020c2406f88f90ec21ca439b82a51e662d7a085cb170826042a100c65f099636c4100895724bd101e1f083a485ef0f6c17b43f595061e340fb437f86fe0e0201bd237006d0f8674e8fdb258a17a42ff8b8e87b7033c0cf80090bbe35020aac48502aa015a143c3f507c21ce41ed812b0376070c00584a30ec6143c143894701ca031419b8e4d20c224d44e743f580360f86300808e87b70f6c1f085e9011d0f861ed86011e810f6e1f08cd507b614fa1f0c7391676052c4b643db86c61ce41ed436383a60d8a1edcd591fce472c6a78513154e17cc6ae43d98eea2c7c29d4037806e12ea004c03700110af601b82bc80cf00dc03343d7806e15fa144c03705110f5601b84f686b700dc1ad43cb806e2c921e2c0371ef10f0601b85ea876b00dc23743ad806e1cba1d2c037233d0e8e01b8810874300dc82c439d806e3e821ccc03723990e4601b8f9e871300dc8944385806e45fa1c0c03713990dfe01b85b4854300dc150437b806e3fa21a9c037130d0d3e01b8a7a867f00dc2574327806e0eb2190c0370b6107be01b81ee863700dc75b4319806e5182186c03713490c2e01b8fe2861300dc4d14305806e2b62180c03707b50bee01b89aa85d700dc2e642d1806e2ac2162c03715a10ace01b89f8856300dc4ec42a3806e292a13fc03714b909e601b8ade84eb00dc540426f806e28ca130c0371579097e01b8a6884b700dc56e420d806e2a6a0fbc0371515077e01b8a18838300dc48641b9806e2b220dbc0370ba5066601b8a3682d300dc2e7416785fe111413a40058a4e00120b2c425136104c601b85d0820b04c40b2830f03ae05147cd83f7020904c685b8165071a04c484c82970aba15ca098c73b026242da0b2d0b7071a0c3c1a1873b0263143c3d94105861e1cec1c683750016041447690a10d7e2c243b2813121320a5c94e413188fa4592097c0371419041618c93ba81f700dc6e54005800a1f1c3cc40af806e02ba067c03706a502fe8a4800b01f502d601b859a815700dc0dc40a98106002c0fb40858ac6113ca5781c10a7d01fe03f8ef3028a02a40e280848153498c074917115ee0eec0ee808e810b073c1fa9341269901fe04286d700fe023a042c67727d20bc40e292d503860c441dc86d709b60214047864d01e61da2047c0372511021601b928926824f740e283eb208e002c042808f0dad02464b4812e811f00dc20d8285011e1d540f78406811f00dc142841b0cc24d041f5897d05e23bf44238407237e2692042d26309b616442c986fd0ef20bc203fc0370b9a01e42c4905909b63bf42e986a7108e41cc57280530fd901e601b89f680c300dc5a14047806e05944f840399b4234540c18c6a806f00e43a2803700c100e601b81d700f200e40428ac7234e299c0b0803729722b3c02380a9011e01fc0b480911491023e0548047010a469c533825b00f200e45638161006e2b3c3528f572972166400587830ee62a641a791d50f2e21fc54487e51ece06649d380ab0746023c51883dd0f220c1436189b70af2151431c832d04de260c09840a9808e02148d38a6704b601e401c8ac702c200dc56786a51eae52e42cc8abb0baa02d41e2879710fe218c4448a891ece01fc1d1852d155e15c454c86e51b4217f478084990376)) (q (ReplayFast.packedGroup 6 0x3d6c224835506ce0854618854923a203ba030c7771e0e0ed4110825b04da1b0c02980cf258e018452a8f451302109c3208199136e21341304061819e0e9413c825b0e56055c03380610f2e08341f082bc81631ddc029878b14623c1c86783b502ae0e940ef80cf258e02c455d89b70156109c24e8a5500cd02c634f87110161077e867815704da1e2c07d8aef0d46019c56b85c11cfa2154275416394921e2c151409180920244029415f8e76459c85b82331549024600d819d002e057c0ab809107ce10bc4cc82a314723c1c36182071cfa1f9446b84eb296a29120afc15f029210bc1db826d1e0e0dea0afc01b0123057c048846a82bf0b542878f070839029e12f826f219e0a8a024c15f014e0124021816303b9070658189be82c7006c03f415f814e01240af86c327ba070452f83df02c6290a0e0c6c30f1a097c1c88163a96a1cec28781050839057e053815f03ea2e4449f40a7811e01240b183a527ba029a0b1c04902c607043c583c701820e920e0c1630092070415880c18bd2003418785211d56151406580c10436213c45c40498566055c02481df04b2005c0dc82b1135a12744df41f583821e3467941df80920e920b1c8810169012610c877720aa0124053808f02c6057e1cc878d14560f9452140a78bd2010c1e683990f164c4a024c21902de0acc0ab840b081201242f48043001a033c053821708a625fa053c0430bd200341718199079a1b0c0538f452816094417e81d1072e2d940de815e814f415402183b50bd200341718199091e0f340ab80a700ce077c2d58e7d0dc64da43ee41df8086019c2f483cd02ae0ed403085ad1cfa025c3cb87e1108606f412284b109aa2f1a030c48f04b61ae40fb85ab1cfa025c3cb86a10fc21f749b588431002226c79d825d096224841408585099e140427f862f0c5618540fa40498d86067c0478269043a0124361808f04d2415418580610b421e340ef82a304c209542ea91e70e6e1e5c43c825b07ea21941328a550922083210ec6c325da002c20f89b3017a0cb418e821d05fa519a12ad0550f1a077c04786c3296a0c1434d897d0b4209b413085d523ce1e5c43d83f514aa503413e8489041a095412d4269a0aa1ddca5a841c84330acc1658f0706020864047850f04d21e3412f8acd072109a610c808f0a1e0c0416586c30016003439c8acd051e29c44c582c50d4e16b40b4891484330c0416586c30fea002c20585e9008600341d180cf076a086403386a71e8a502c134825105fa074402b88fb132e18e416e42cb83821e343c5800d19e6006c1e342b382e607742058409037a0f3c26d9263011e0bec7ba8301053a375c37981e0853b1abc6b842418ea2090402e410d8bc2098204cc0990f760432133c6bf2815094e32e8d05030a3632127cecd03c61cf422c8382810f090c04341999a8208320aac1f70b7a0b42065c0cb033205540748869049e07242b6829c8197094c06583bf04ce03a4188837c84a7032c0cc85e902aa03a4434856307a6077400681c882ab055436b417b8bd225fc2b1800c82ab032c47e82530f9a055426491e28197066419080cb04960cb4199819902f60d4c14e815303aa039498e85ff074a014c06f8289032215dc76183da853b17a44bf83a50ac6004a0bdc0cb049641bc0cc817b172210020bdc0cb0496054c196906f03320ccc2ff834b03aa4c740728777061e002c2bb88310e8221444a985b90d16452c4bc817b084e125c1eb8247074a27a41ed864a819706642ff81530196158c14e874105ee0d741b082b30eee0fcc18e836524ba0d2c430800b12fa2c4c3e0884f0752037c04642b381960a7417b835d0332158c3a086af06a60c0436b825312fe0acc16542f78332032c2b28563053a1d0435782f706a60c0436b825312fe002c1f682b312c50bde0cc87410ac615942ff81530eee2e4418b834b1da2128c005883112fa08cc4bc92c702f616e43458427092e0f5c811824713d20bdc033429d833215940a98563267a1abc14e40cb8332032c1c6839d039210062f4800d07490e7692586d6819706640a980cb01d2093c3bd93228197066436b840701950a7636b829d019507061ce825e8333023c89b875d01d21b5a06cc6850d2248ea05bc02b016e34b46e380d90e0e09ec2ba81c1102902de0cc89fc808b067c19d86a30d52532c58c819f01061dd459a92c51132497498e834b22aa054c05b86010b1601140138205064e0cf2022c19f008a11849bd84010c9a065a200c00b0e1a18c40778abb022e29221dac20703bd0e8e3f4825e85d343e420042b38eee1dd45b088ef16910a2607480e10ce90a0e2d5806683db117404a40fb8fee2712054c0190a06532c74887410151014e02980fa81470a5c1a140538146014c297819681471b5c029c053002e190432b83a30769014e0298407014607b407488f904af052c59e41ed81460efc02984070146005c0ce828903da17fc09888670cee231c1d883b283db377c2098e0680a7065c36b82b306e6014a051c2b3082a0ef400b8053032e190432b83b480a7005c4f3869d003627b4174819d0a9215bc2b689eb05fe111438c80a309f2081c4ef88d311a2095c400885d050614540f6843300a627ca20ac6d70cae19041de80170769101e3ae800e8807110c6a5403181c200c21f0c7411ef6141c4be43d58b7e) (ReplayFast.packedGroup 6 0xb40eb85e90c020a943b3801701da026c8ba8e60805b00fc0168e6c80bb0024061804700a2356c01c81a115e2332201fd31d0012075c023802d007d014692e931d008e218441e81450c4500fe1d2815b02b2033c1d191b503c6095c0338e6121ca40d2016c00903ae011c2ff83a502b6037c2c980ce8013075c98e925d001200fc0168da10bfe24cc6d18d9d181a12ac033803b81be0f42016c02d007e02aa016c0870a9200fc004931d0186075c023805d00f600ec0168ce70a22144c6d18d95074a078c401813102a20d2c6ab86a70dc209d2016c07b00ba021c01d854d0a9200fc004802d24ba47fc8a480511a4203ac497834920de200a043c009027e04ec67391ff1a4101ee004931d03ae03440ea814b19ce14442898da31b2a078c6ce813101b612f4606405d801211d46ce403b8a9200fc004931d0186075c2f480470076014467385110a2601746d18d9510a6078c4378d9d019e04c426e8d570a3e09fc820894480a300fc00480c3008e052c8ff8af12632075410e827d047a01ea01dc03f001200b401d931d0186075c2f480470f5a0144438881d10b20174673814b23fe2bc40ea8d2104fa045c1c3807b9afa0d9499e405d8bd214442898da31b2a078c6ce84f5094a04c2016c02d0056339c4598c0c807700ec0438c86807f002406181d71b3a067400b8da30bfe03b40cb800f1b4235f401f93190d96052c15d8ce7181a45d40c78d94807f104c6b74009807e002498e81d7008e0174071827d07f60ffc00d8107118e0ef40f1849f236a006c0ce94cb04720a540b2845d0bfe3c1c0cb800f21ca190494285970cfe1b840a5807b021b0434106407ba99646d42f4820700f6119404b85e1101e30245ea851304b9041e02388df250606c43648fd502620a52071c53103ad017601f800903ae011c02e814521c64c6400c80dd8cea0f6a02ec009007e030c0eb804704fa0fec0058311074a01740a0801907b61a2c00c83db0c023f5c098403fa4ba4c7406181d7008e038412181d502a6041c06e803f03c606cc1ed853f01c61b046ab84df0e5a079c351891883c746d411d40dd83ae041c07081d502a60d2c1219285006203640d9403f8012030c0eb8107008e00fc00c80dd07b500fe92e8009018620f41a581d7020e06cc8da83a500ce058c02383e71d5e0fec0668257007e0ed42098097180506ce02382bd037217743c58abb035f005c098410781c207540a9860103ad00f60708ff3008e041c0d8804a8013002412180c303ae0474300823304fd0026004803d023b075c2ff90b7008e0e9402e811d07b6040c0a0cabb0f16098208ec0c3299603766ab813080bb011c2f085dd0332532c027403d83ae00242ff90b7061e01741a4925d018617a4023883d01c22bc41a580cd03aa0d0c09a83a50dae00f428f85e10bba0664027911716321bf44258374807b15f401e80dd1d322f5466c8cdb19c2338c01581ae81bb03746b584131af1037608e87d30f921f6c43987d71076454c06e8d690d66359206ec0dd082635da06ec47501ba13d40a084a5222235d2004c05d24ba4c74023800901c23fcc0d981070846086c10f82d8836703840ea81531fe6030c41e804b036214fc12a9065098906c61ea82bc8013011c14a8009008e041c41883091fae108a083c8df27660592004c0c303ae09548da83d5061e002c02383ad00121a2c300405d808e09f41a580e103aa054c2b5804d15e2030c187909900ba090477581e3219e0b6c37e830101b2041c5398421250506be11e874f05d9036688b80928187030c5a881b10eea1c1437c8777263a497406c8065131e05140a8845b250503663bb83fb0e06011c98c81d501c2036458281af164506c602381b1176a2d440d381a3162a090c59f41b1808e06c40d581a9034a2cbc1218b108363011c5a681b103662c8c1218b0484ff438c8d08101001622640a2931904fe1ddc1b482ee84ff05140ea82432632438c8d0810111324ba40ee827f01b3002c442836b01b109fe072827f05120bc42cb928284ff2cc46b8846a84fb0bd429a427981fa52948344275819e056c0578c8684df0a0c067425787a6535c1df81c904ae4c62134c6a90e2d051e3bb814723fe2cf2132c275033a019a119c00b046612e207dc69101f5097e76c84570871097654e8019154d022631d845c80231aa40088088835b100c2b38ccb035a357212dd19d068e0b0c0db4259833a0a520e5c1cb0ebd095615681558a660552020c25504de1e34515801b0082265212ad37f04dd09161608380843b34d46b781a1193d04963ba812484370c3c16642198b4a09fa10ac3cd172d0846174801881830fdc06040a78dfe029a059c5f1016507de2f4800c80a74c34108404780a6011a0fac1a90c1d07a60cf877c839b1c0c0e641df87ba2e8a0bcc12b0cd105de39c885682bf1ce426b40fb86b20caa077c10306b5004e2f4801280fb170c03e81788163018404a40a786be07a2048c00b02bd01260248061011e011c1f183e907ce024436180a704be09a415140a7811e011c1f480910d860f9c1f1878d14be09a4521409194561e3413740618092102c204805307c60fa41f380910746058c058826f014e3c1c1da822104b6408413686c304f2014c1d2800b00c226ec0bb80fb0dbe2bbc97982610d462acc0338305012e1c4c32180450332))) (q (q (ReplayFast.packedGroup 6 0xf3c004801926b2472427486890d8a22742308069206d00f600081730e36464c9d981c50dea1bf42ff81ca803315942ff92dd003100e60b981dc8033054c8aa8b668003000403e800927a6011c01e801900ce02a402280970769006601e800100124b1419d86a324ba532c1a5823522aa054c0418b3504862c6403e93d3263a011c00d8767008a1934366924d041200940138205064e408412f80390032348c696827b040d00063ba8d570676532c14486a324ba0e941a5877b0ece180432086cd00020ac42088844807b1aa419d4019a4ba22fc070877b258a4c7492e8019008e01f487286c901fa0a8c15a9155069604d43b3891d24d63b9c65f833b008a193411a86810d9a493416f802720ba081405b8d2280733c1c0b182a3040e00e40ce80171472266400481571cfa1f9446b90d1147900e6151878d148500c6328864f00ad00b6962942907110056004801306de0a12009c013001200541b183a0802b00240e780e1002a147c009808f0bfe074429f861921f208441d280cf0b3204c405584a5005a0e8c0b08d891b1600c41e087270fba347409d88cf0dd500c63a5874f1b22082c6b9402da9ae18d413583ba802b004c2f483a08027005402381cf005a004c01c85e9011e00c42f4808f019603cc706840f1c5500e60098ef1002a011c28f802d1b1e353472981cf01c200f40a980cb1c1a04e43f887d9103a00fc0478745007203cc2b4854f061a0864715822d06e6103409783871bce0aac0fc82311156448201fc0130aca00fa01ec0130a3e00b46a68d8f01e2394c00a8e4f00c61f4c3e491091a0e052c01e803f039a01ca01ec013009e023a009c02d1b1e394c00a8047039e038401e818b030e314468389bd0296095c00981da807b005402a8046805b0054023802d0bd200f4006805580fe077201ec015008e00b40e881cf0a3e00fc3a2856502fe1ce44b6803d00aa077402e927f1a39017602e8cdf1a0602cc680405d830e49dc0f440559a96012c4788d04807f005402381cf007e015402581dc80ab00fc0ee8015008e073c778803f00aa14fc070805d0612014415f80c1010a11eca07405d839e3bc402a852b00a10156065918b03ba012c028c3d5016900fe00a8047039e038412b93e904da09aa016c08f002a011c0e7802d007e00c2027c015008e00c40e7403f802a011c82b81ce807b186487c87c1077500e639c84a2805b00540238039005a4b841bf402d805a0a1201cc015008e073c27089a7008e1c6c0ee402d871e269a00ac19f001300540278047001200b40d281a9007a00fc98c82f10b2600e201fc14502960a546388187074900f600a804f008e002401681a50352030c01e9319028a052c13e8c71023a504415d806d03060e9201ec1d7002a013c0048047007e09f401e827e807f4c7492e804f0dae19dc1788015008e002401f82670c8e09a4872808d00a20ffc0b680710071014600a811d005900fe98e925d009e0054016872d023a504200ac0470012013c0eb8015007b040c01c4015818620f400480e103aa01b41a58af10486013c92e931d008e00b40d2803f007a21dc06c899b06861624028833b002a1a0418093e9019a0e943c081830826333a028c83d008e06ac0d2816521c2032449486c31322007c066823f0409013e92e931d008e002401681a50352075c00d804f00aa014407080d90ef6211a028c1e30ed6127c00d94cb08ba014202ac00b018605740714051803604341b9819d002e0a5463d85ff18fa065c267864108c9013e00d803f808e237c0ad804e80730e940ad80ce805b014401f8039028a4c648ff802d0a92011c98e925d0486218402a8fbf0cea017486790b7015d015602a81d7005a15241d2801706350176121925d028a4c64871906907fe008c07f810104da51dc12b83b9044e1cf41e1405583ae00fc01c814503aa0144463810321c646841b68023003a040403883c30d0e478a028c1dd007247fc01f931d028a4974430812d263211b201fc039048600fc01c814523fe00240238051034e3b445984051807e00e48ff81451da23efa01fc1dd0072051498c8677277a09e201cc051008e00fc0eb803900aa412a01cc051007e011c01c827c80a3011c004803f018609f441e805103062bc45a9405197fe068c628403f805a002406181d724ba00fc028883d01c22bc41a580cd03aa01b40c4805d0132000402a8e0080bb33dc2068cf080a300fc004804700ba06140c4805080bb00fc01685490012075c02382a5081e145a01fd31d005a152400481d7008e00fc02e8077054a0e9428b867b0ece005c076864d16f644d44d881330342104c6618c9f01d245d44b38e9d006901de0eb8047052a01560ce83a480a30154459805080bb00fc92e931d0012030c023805d00aa039445988611dae014428b8187052a1a3c03d8d47054e01dc209821c80f71a3c07281a1195e0a9c2098c9f00ef0b4c14d934c80bb00fc92e802d0a92002406181d7008e060c028814b2632087400584130a2e0ccc197832506ca003c885405198ea068466b403fa4ba030c41e8af106960334236802d0a92075c3008039805a15240eb834b074a4a1406c81ae805b00b492e931d0186075c02380390bfe1dec2b2870101c21b5c3aa875914d6096201cc0090186014401f805d23fe00e201fce6d0012030c0288c6b00ee) (ReplayFast.packedGroup 6 0xca419c814b000a07dc0e6804300be016c00c898900560d6439e806106024bdc020806306f6070c03682f3045501b600c806d1a6636ec6ec835102c501b6036807304f62f3c15c8c1480e7322415c8daa80db00644fe806d191e31fc1a88ca680db0ae42098dc080c70e9ca4f85a880c3067c00c827729ae0a7c44183f916aa527c6da8cb71bca16a406a800280571ddc100400580be052c7798005039a023c39c802b06720f0c1ac8691110500ae0a581cd0e7225f403083530055018607d87fe80571ce40a5800b17520cd2002c08f00b60a140a58ef300c2017c0cf8005208e106c87f8c6f0312368a002c0bf0032050c0a58ef306720cbc4c481db02ea411c068841b18de35747388e73199636dc015827b09e200143dc8e6b013a1e4c7324061801604f202fc00b027a29bc0dc85ad0b56099202dc1550095013632e8253031a064c66f401387f22d54009403d8032222a011d08106a5006600c81d700be4b1402f80610032008c5b0803d069e024201ed013004700640118008806b192c0c88193032a2f92011c01900024b1c78e8023062e2d84030803507520fc401e925d24da2cd40a392c5001600640308ae70dae19d417890bf263a4974023846906820d1437e8ed7040a187c57288130db241cca209283033202bc033880f22d6331a01ec023006a0ea418b801916c21804065909900b61d0405f4035803200049638023006a497498e803d0c02054c38080cb22aa35c4112403d80322d8401e8600806b008c00c800100c201b485f931d24ba000478e806304421b0c39681c9088a15ac026814b08c22c9c1a684e90d464a0c0cc89c5096612d401a80aa80c700040238b3515ce19d433b80dd015e46240318cb880db00640ab8047022a051412181d526323f9414480cf01ba02bc0558ed520ea06d2030c01900c200640eb406184ae017202fc0190011008e02e801980c217a4006812b00020c3c01189b70a0e01b429f805f08fe11ec3008131040601842f4800d025614fc18789b70a0e017c23f8019079a0c0414d86d680db01842f4800d004626dc283812b061e158c02f4023803201842f4800d079a0c04011812b0e820c3c33e86850e06151c036834327523e4c14b86d107120dc2036c0610bd2003409584790ac61a1400c83cd0602478c15f402382561d04187800b065e01b49d48f9312c61a1423c814f0ac6044c01183710a7101c641b82a080c301841f9871b17221ddc0058071011e1cec1c689590ed6253c4ce40718032018404783f307a61ddc20e406180320c04047873b020900660309013011e0c3c0308341019617a4006812b0a7e11e41e68001061e01841a2834104960e2c00581d30032334492980710cf21aa43538353040a046409887f5018d01c62f4800d025614fc1878061068a0d04125838b03a6334403886c302f20302038c12b0a7e092c4bf844f03a6006445c850500021b3c36c860126860a648a7813080c301842f4800d00e204a48a4407180c217a40068741025601b43d9814f246e19f434281130182008c065821506e21b3a036c53f0cbe151a030c06100d3143c0474061811e1cec25b405d8072002201ec233244900ce9ee83ca805b00cc01684db1dfa075c142819f24c61dd404790b700ba1c6c030858b1132126401e86ff0e6e01a4036913706820d0c64d829703be1a32036cefd216e039407485b305f60dba034c353060201a201ec00b07921d8c01e877901ca0c8c154835300d317d42fd8e3c80c33bf485b800b0eea0e1437e8847086203840e7405d83ae136c24a81bf093e0e1437e884701ca3f9c22082c2806712548a480250296498c26d88611de6023c16186d7297a493a016c495008a00b428181d724c6136c74492d1037e06ec0f890f9267220ba016c503092a075c93184db00663a2496881bf037607c418090f9267214fc35a9429005a18f415084c6808b043c0658503092a075c7448171037600dc4a094272262009c39c85470c7a0b0a01ec00b03fe1c3200bc017056100ce00081730631005e27683a503ba00f4a6b8777002e0fcc16a841c802f005c4d6803d0002271c24681dd29ae081c34f8373133201144ca93dd02ae00cc4df4045802e26b401e8001138e12340ee94d7040e1a7c3b687eb13a61cdc085403d86e60e940008017135a006c4e3892b038100e6000817c80330544105400180021dd402285c30bfe0064076801b001e065c94288670c821984326866308c625fc023800901264b142c683b106860d040f283bd0ea6018404a911b08ca043200cc03d00724c74022858b258a00048058775020600640cc805d00da0c44034852280db4d640a481ec80d30ef401e803924ba1dd4022800120164b142c581030032066402e906f00164c742c6870d06861d0c35f918714e60814013845d01610176022803902060004805931d0b164b143ba830f1e42118c04a805d00c70ef4030405da63a011c1a0829d039219dc1d98ae88033076437f80190175015649c824d0dad0116022803901be164a027c1ad074a019c2de80aa808b0004004900b263a011c08188990c02054c2bb819d076206b201fc0a3105d00661a783a91e0e0ff2000c019000200e61e780388033006401ec009079e0e9200cc03d03ba0f3c00493591efa126c00c80e10106409c1ec931d2459006601e810303ba)) (q (ReplayFast.packedGroup 6 0x141758023003a075ca6b84db003e1aa400c9195092a0fe45aa8efd005641cc00a81da8057006400e81d729ae007c5aa83f9000a008c0168003097a41aa002c02325c200ac011801d000a00bc01d8379065a00ca01dc02f003a075ca6b800300e2023c89881fe806700bc0028069004626040eb800b003a535c00f80030032023c20f83f916aa106c598402f80560074354800500060abc0729131011e44dc59b402b80062bdc8d7802b0682219c047402ba35e2bdc00e8003052e0d0c0ff808e802b051400a4023836e008c00e81d729ae007c001801907f22d541228934804700740eb94d724c6136c00f801910c248f40a28542803f007417c806905e2264200ec00900560c0418892f7000a0dec00580230086136c0e183eb003a03cc05e8947217a1da200ec0090046010c26d8efd001200ac180831125ee008c02183eb000a0dec0e2800b003a000c00c8947003e44dc0f590bd05e2023402c82eb08363a3a00fc0230012010c142802b06020c4497b83eb003a000c942838505d607bc74781c7097d00760049223004600ac00280030032067c021802f006643940729247106e1a9c010801f003a0204180837b24c6076c5d6831125ee09cc93787a7103e048c20d81ef0cb500ce015800301ce0f1418892f7170900be001802b0046010c8729247106e12f400f876b0602498c102913c804700ac002800306020dec3bb8311006643940729247004604644648981175a2e1401080810d7e00ec017808e80771a9c00186ef011e07dc29f805502f500ce047802b06020c44002837b00060024000819f03ee4bdc0e181c503a6074418f8041170a00bc019830909960f447d986d30906124c4a64033800612fc16782b900662ca41f740338006006483787a7026e182a017c1d103a6000c5de805516ca1b5a015c02b0006498c017803301ca44c489b834118a6195c9ec4033800a422c02486c3005e00ac931800b000a000c00c81e101962bdc89b894701c22724170402f811e00ae002908b06a6002402185e9033e000c00c81d3105e1c14017922321ca232425283f916aa01342ff802a805f00240218019000620bc18981d103a60014845835303ee012406386c30bfe43e40e182431ee60b9c7a387d080471ddc00c80e528220462002c005000600240218023005e00cc33b402f805e008e00280090086008c00180050012010c01d86768093000c00c83f906a62e7201dcaf707d646bc1a0833d11864f62019caf7051500be146867680470c0413683eb0ced00163498691003200bc0028033011e008c0e980088047000c0118301075609b45c282710012074401d824d1fd500ee00c906f00ae3fac1a186591189008e01d802f0006008c063804901d219da024c00900060064417870b0dfe1a24340808f0daa07dc2ff81d11e8e249c5b2853c80770394829403384ae26445aa402f8006006401785230d121a0400c83f905921b52017c019074e0fe41318300800b023c0048003000a013434986890d221a0400081d3046e24d41e8826e800b1a4c34486910d021b5400082bb124e00240e881d310be0b0c0984003803204240018599000a00040048043005e00cc01d8677124e09440749170806700bc00180050012010c000859902120064019803b96aa00641d18163019e0c1c0b0941507820e7a01bc30106a6439471180668067001400481d303a2535c3d58005000600cc00494d727d2070c5de81c506220ee419c81f703a207344be873d005e01043bb81d30016010c000803b06060944882926925aa0b94161830b019e0664033848f0d7a00da01dc005000600245de81d1039a1b5c33a847f03e6022201bc3b51a6e02b2019c0050bfe000a017c003000a3c1c00493dd008600042cc810900320d4c1d18163019e0c1c0b0839f07ba0122002c005064a002c017803300d21c32019c703066d00be00186fd00f10016002802f0dfa0e12017c00510ee000c01b800b1e1a4a14047400585d6000e0018611000600144aa402b9c4e38ac6558e251afe11d44578906800b00142f4800d000603940a5801901be239c36191ff0f56535c00940059166000e001803b00061a9c89984508007002402d819f0032052c02f8005008607dc0e9851f005600cc0178061080a311c6568e3f1bbe018c19988dd072e2da46d9822d1b9209ec00140639b0632b40cf8649098204840e1807502721fc43eb87c503ea38da030c14b00da32146b680611ada006419288dd21da2da41a980631ac501b600c8189184e2f3c030832511ba43b45b48353182a018e97b82b900810186206864880672ea45a7818915f500be00281f7005600640a58043264618040058563049245b44b1402b800a074c0fb804300be052c02d800b06720ca4197802b00c200cc0318777005e16e43458247033100be02f805b000a052c0fb81d300560184019800b06720ca419780630eee535c0e6897d0606094403681c3029a49a4116806f0e7a147c2f4819f0a7e079c017847322920094075855f00e60e6c08d93a10fae1f1403b924301b6331203bcc0b179e31bc0fa8c6480e7347c63f8d5501f2241a036c1f70652002c00c81cf022a03d4143406380320c041fc8b55002609dc17f8bb3196e382c6278dcf1b6a03d423380d3041e3932030c019058e3d742298ecb1d8e3dd41bd402b865e) (q (ReplayFast.packedGroup 5 0x52008c6c3000e001400186a7002226e45778af50daa3ddc0b34015803a0024009800b000600544bc86c3000e001407783b11de6076c05c8180803b00240068013003a075c00380050006007c01a83b109323bcc0ed918500a623cc20d401f801206da00ec301065a2c3a009c01907f22d54004800d03ae001c002800b002a004c00e8a510a06130c18980a711ee23cc40f801f12ee049412d81b7005a02841a98e24803f0024065800c803b0024006801907f22d540eb828501960dba00ac009001a001c00287571de61b5a009c00b000625e40c0808b01064b5400a86a7002500560028009001a0e4c00c80030fea088c40f83f916aa0cfc0b48e53083603f426d80cb2881004e0048003001625e414787f505d62522008c0050016000c6d38a70801b00340eb8007000a000c00c80fd076212649318ef303b600447ee82848023067c002801900220d049ec864d0a120314346401180320c041c48f7515da2d54346400d83ae001400680f3111d00361a08313000e00140018019033e003407e83b1093246bc93188f305e235c45808b550f4e0cfc2e3400d86820c540018b0b06261c2c00382eb036e22f468480450ae5001e002806b072a001c180814b03c1001e0a98005000e0e54433814b06860a5c1a04007800a0024003864d273d00260028003008600e2003c005072a01940358003003203f41d88153029612640eb8c9b033e077c00392bd0012057c1098176801300141ca819f03be1a5c06b911c800b023c002800302a6455400c80fd001617fc000805d01be14740df81d303ee05ec96a923700aa1c1437f870b10ea0a3c2a38fb9202210ec10b801116aa00da002c003258a006400180fd011e17a402e800d03a2074c29f90f9105e0c0402a906f16ca00fc36b4003803a4d0400f80050032002400081f703a2074c00180111e0e004c1218127002a3b1c95e8029013e04c200ac005001200640fb801d26823c1c009824307f22d54010801f0d523f1c36c8022800700749a0801900063c1c1fc400380060064002801d26820084000805100963dd45aa804d126a0a6c1de803d0d523f1c00a4021800a010c004401f80120014000801f02620082011c09503310086002804303ee000400f81d300420294137804b00063a3c01380250526179400280430331007e00281d3000207dc021801d2682009c01286a900321a0c028801f129208bc02582470b3d007e00281d1003a007c25e843705fe0cc200fc00503ee1a0c010801d1e0e4d0401380430002000c01e884f03a2419c0cd844d12fe0bfc0fe8111067a0ef400ac01916aa058c1d18199019e1d1c5c98376800b) (ReplayFast.packedGroup 4 0xb8005000600040df83a9001210a2000c00500060064003800d001e03a4000849903ae498ca6b917106060c441a186c305ce3b348c38ee48003003c074800d000e0014001801904ae0c4459e8b85068601541d786c3000205bc0b581bd03ee05ec12782e6800300140018007001a095c59e83af062201541a1800f01d22e14005931902a60004361800504ae1ddc00c9123040a1a8c8c38f290d2a0b9c832831a801f0034003800500061b5c0078011002652f41889055002a0d0a009c00504ae004400786d7001a001c00183110686004c00ac8c500024b1a009c007001a001418883430016004c008867700321a8c0fd91871f8e1d0c456811e8027004492e8047001e1b5c00680070032000c07e80050002006c891825724da0c441a1820505221884361914f166a04c40274011801e1b5c00680070032000c07e800503a2074c02181f7062200c416b834300aa47bc480853e801f0bc40068007000a000c00c849903ae498c96a8d7102e601043d3800b167a0adc047841f083500360038019000603f4002815101960024005831122aa05cc02a906f06ae251c26d8ef30f9e19d402082290ed2106c15b4009819600640eb925d001e41ba003d2c500050016001800501ee001c0894005800a143c004800d0006004c36180111016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31797 : (runProg 6 (evenMask 217) (s31797,get4 s31797 0) p31797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h32 h63 h64 h78 h80 h90 h96 h104 h106 h111 h120 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31797 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z905 90),(R (R Z5114 u63 63) u127 127),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u32 Z1607 32),Z6767,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z7682 u111 111),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3750,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1097,Z5691,Z1097,Z1097⟩,⟨(R u68 Z1859 68),(R Z6914 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z4120 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),Z6022,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2102 57),(R Z7139 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z650 u78 78),(R Z4737 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1401 32),Z6496,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2318,Z7357,Z2318,Z2318⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R Z5257 u63 63) u127 127),Z961,Z961⟩,⟨(R u65 Z1694 65),Z6822,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z7727 u111 111),Z2602,Z2602⟩⟩,⟨⟨Z270,Z3799,Z270,Z270⟩,⟨Z1119,(R Z5766 u106 106),Z1119,Z1119⟩,⟨(R u117 Z1917 117),Z6983,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2763 53)⟩,⟨⟨Z525,(R (R Z4368 u63 63) u127 127),Z525,Z525⟩,⟨(R u90 Z1315 90),Z6170,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2193,(R Z7185 u111 111),Z2193,Z2193⟩,(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨Z716,(R Z4838 u78 78),Z716,Z716⟩,⟨Z1471,(R Z6546 u104 104),Z1471,Z1471⟩,⟨Z2352,(R Z7389 u111 111),Z2352,Z2352⟩,Z3333⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3674,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5487 u63 63) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1762 u106 106),Z6841,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2666,(R Z7773 u111 111),Z2666,Z2666⟩⟩,⟨⟨Z321,Z3860,Z321,Z321⟩,⟨Z1151,(R (R Z5822 u63 63) u127 127),Z1151,Z1151⟩,⟨Z1970,Z7018,Z1970,Z1970⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u4 Z566 4),(R Z4560 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u90 Z1337 90),Z6226,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2238 u111 111),Z7250,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u80 Z736 80),(R (R (R Z4875 u63 63) u78 78) u127 127),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨(R u32 Z1503 32),Z6636,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2368,Z7584,Z2368,Z2368⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3713,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),(R (R Z5576 u63 63) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1815,(R Z6866 u111 111),Z1815,Z1815⟩,⟨(R u120 Z2709 120),(R Z7809 u111 111),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z3980 u78 78),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1178,Z5927,Z1178,Z1178⟩,⟨Z2022,(R Z7062 u104 104),Z2022,Z2022⟩,(R u57 Z2920 57)⟩,⟨⟨Z609,(R (R Z4672 u63 63) u127 127),Z609,Z609⟩,⟨Z1372,Z6410,Z1372,Z1372⟩,⟨Z2268,Z7316,Z2268,Z2268⟩,(R Z3100 u128 128)⟩,⟨⟨(R u1 Z819 1),(R (R Z4965 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1555 32),Z6743,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2419,(R Z7654 u104 104),Z2419,Z2419⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3538,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R (R Z5164 u63 63) u127 127),Z926,Z926⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6774,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7700,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3759,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1102,(R (R Z5706 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1871,Z6955,Z1871,Z1871⟩,(R u117 Z2745 117)⟩,⟨⟨Z440,(R Z4149 u106 106),Z440,Z440⟩,⟨(R u57 Z1250 57),Z6058,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),Z7148,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2943 121)⟩,⟨⟨Z660,(R Z4756 u78 78),Z660,Z660⟩,⟨(R u90 Z1422 90),Z6506,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2326,(R Z7364 u104 104),Z2326,Z2326⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,(R (R Z5291 u63 63) u127 127),Z968,Z968⟩,⟨Z1706,(R Z6826 u111 111),Z1706,Z1706⟩,⟨Z2611,Z7737,Z2611,Z2611⟩⟩,⟨⟨(R Z280 u78 78),Z3806,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1123,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1123,Z1123⟩,⟨Z1937,(R Z6989 u111 111),Z1937,Z1937⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z535,(R Z4473 u106 106),Z535,Z535⟩,⟨(R u90 Z1320 90),Z6194,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2207,Z7223,Z2207,Z2207⟩,Z2999⟩,⟨⟨Z720,(R Z4846 u78 78),Z720,Z720⟩,⟨Z1476,Z6556,Z1476,Z1476⟩,⟨Z2356,Z7492,Z2356,Z2356⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5507 u63 63) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,(R Z6845 u111 111),Z1782,Z1782⟩,⟨Z2694,(R Z7783 u104 104),Z2694,Z2694⟩⟩,⟨⟨Z329,Z3868,Z329,Z329⟩,⟨Z1157,(R (R Z5837 u63 63) u127 127),Z1157,Z1157⟩,⟨(R Z1974 u104 104),(R Z7028 u111 111),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z581 68),Z4616,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1341,Z6256,Z1341,Z1341⟩,⟨Z2242,Z7260,Z2242,Z2242⟩,(R u64 Z3058 64)⟩,⟨⟨Z743,(R Z4883 u78 78),Z743,Z743⟩,⟨Z1510,Z6721,Z1510,Z1510⟩,⟨Z2388,Z7593,Z2388,Z2388⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3722,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R (R Z5586 u63 63) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),Z6874,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),(R Z7824 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R Z4017 u78 78),(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1182,Z5986,Z1182,Z1182⟩,⟨(R (R Z2028 u104 104) u111 111),Z7103,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u57 Z2927 57)⟩,⟨⟨Z618,(R (R Z4692 u63 63) u127 127),Z618,Z618⟩,⟨Z1379,Z6418,Z1379,Z1379⟩,⟨Z2276,(R Z7337 u104 104),Z2276,Z2276⟩,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z851 65),(R (R Z5011 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1561 32),Z6750,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2454,Z7660,Z2454,Z2454⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z944,(R (R Z5182 u63 63) u127 127),Z944,Z944⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z6812 u104 104),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7706 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z236,Z3780,Z236,Z236⟩,⟨Z1107,(R (R Z5731 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u117 Z1900 117),(R Z6968 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2750 117)⟩,⟨⟨(R Z464 u26 26),(R (R Z4186 u63 63) u127 127),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6068,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2149,(R (R Z7160 u104 104) u111 111),Z2149,Z2149⟩,(R u57 Z2947 57)⟩,⟨⟨Z670,(R Z4766 u78 78),Z670,Z670⟩,⟨Z1430,Z6513,Z1430,Z1430⟩,⟨(R Z2344 u111 111),Z7368,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3619,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5311 u63 63) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1726,Z6832,Z1726,Z1726⟩,⟨Z2647,(R Z7745 u111 111),Z2647,Z2647⟩⟩,⟨⟨Z302,Z3830,Z302,Z302⟩,⟨Z1127,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1127,Z1127⟩,⟨Z1948,Z7002,Z1948,Z1948⟩,(R u117 Z2787 117)⟩,⟨⟨Z543,(R (R Z4509 u63 63) u127 127),Z543,Z543⟩,⟨(R u90 Z1327 90),Z6202,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2215,(R Z7232 u104 104),Z2215,Z2215⟩,(R u57 Z3013 57)⟩,⟨⟨Z724,(R (R (R Z4858 u63 63) u78 78) u127 127),Z724,Z724⟩,⟨Z1487,Z6585,Z1487,Z1487⟩,⟨Z2360,Z7518,Z2360,Z2360⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3690,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),(R Z5544 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1797,(R Z6853 u111 111),Z1797,Z1797⟩,⟨(R u120 Z2699 120),Z7789,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z334,Z3876,Z334,Z334⟩,⟨Z1163,(R (R Z5852 u63 63) u127 127),Z1163,Z1163⟩,⟨Z1984,Z7042,Z1984,Z1984⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u80 (R u68 Z589 68) 80),Z4644,(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨Z1349,(R Z6284 u111 111),Z1349,Z1349⟩,⟨Z2247,(R Z7269 u111 111),Z2247,Z2247⟩,Z3072⟩,⟨⟨(R u80 Z791 80),(R (R (R Z4893 u63 63) u78 78) u127 127),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1520,(R Z6728 u111 111),Z1520,Z1520⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7602 u111 111),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3729,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R Z5665 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),Z6884,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),(R (R Z7837 u104 104) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4047 u63 63) u78 78) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1196 32),Z6002,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2052,(R Z7115 u111 111),Z2052,Z2052⟩,(R u121 Z2931 121)⟩,⟨⟨Z640,(R (R Z4725 u63 63) u127 127),Z640,Z640⟩,⟨Z1389,Z6442,Z1389,Z1389⟩,⟨(R Z2289 u106 106),Z7343,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z877,(R (R Z5041 u63 63) u127 127),Z877,Z877⟩,⟨Z1590,Z6754,Z1590,Z1590⟩,⟨Z2459,(R Z7664 u111 111),Z2459,Z2459⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,(R (R Z5192 u63 63) u127 127),Z952,Z952⟩,⟨(R u1 Z1663 1),Z6818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z7719 u104 104),Z2582,Z2582⟩⟩,⟨⟨Z249,Z3787,Z249,Z249⟩,⟨Z1114,(R (R Z5751 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u117 Z1909 117),Z6975,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2759 53)⟩,⟨⟨Z514,(R (R Z4250 u63 63) u127 127),Z514,Z514⟩,⟨(R u121 Z1276 121),Z6130,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2159,Z7176,Z2159,Z2159⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z676 u16 16),(R (R (R Z4812 u63 63) u78 78) u127 127),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1447,Z6534,Z1447,Z1447⟩,⟨Z2348,(R Z7380 u111 111),Z2348,Z2348⟩,Z3323⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5453 u63 63) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1744,(R Z6836 u111 111),Z1744,Z1744⟩,⟨Z2661,(R (R Z7756 u104 104) u111 111),Z2661,Z2661⟩⟩,⟨⟨Z310,Z3839,Z310,Z310⟩,⟨Z1135,(R (R Z5810 u63 63) u127 127),Z1135,Z1135⟩,⟨Z1959,(R Z7006 u111 111),Z1959,Z1959⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z554 4),Z4548,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u90 Z1331 90),(R Z6212 u104 104),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2224,Z7239,Z2224,Z2224⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z729 u16 16),(R (R Z4863 u78 78) u106 106),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1498,Z6602,Z1498,Z1498⟩,⟨Z2364,Z7568,Z2364,Z2364⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3696,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1030 53),Z5564,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1805,(R Z6860 u111 111),Z1805,Z1805⟩,⟨(R u120 Z2704 120),(R Z7800 u111 111),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3881,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1172,(R (R Z5862 u63 63) u127 127),Z1172,Z1172⟩,⟨Z1995,Z7056,Z1995,Z1995⟩,(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨⟨Z602,(R (R Z4648 u63 63) u127 127),Z602,Z602⟩,⟨Z1363,Z6370,Z1363,Z1363⟩,⟨Z2258,Z7283,Z2258,Z2258⟩,Z3092⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R (R Z4903 u63 63) u78 78) u127 127),(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R u80 (R Z808 u78 78) 80) u96 96)⟩,⟨(R u90 Z1544 90),Z6737,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2406,Z7639,Z2406,Z2406⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3737,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1082,(R (R Z5679 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u4 Z1838 4),Z6908,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z421 65),Z4092,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1212 120),Z6012,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2086 57),Z7128,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z646 u78 78),(R (R Z4729 u63 63) u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1393,Z6458,Z1393,Z1393⟩,⟨(R Z2294 u106 106),Z7348,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3158⟩,⟨⟨(R u90 Z895 90),(R (R Z5056 u63 63) u127 127),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6758 u104 104),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u64 Z2466 64),(R Z7674 u104 104),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3533,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z908 90),(R (R Z5137 u63 63) u127 127),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u32 Z1608 32),Z6768,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7688,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3753,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1098,(R (R Z5692 u63 63) u127 127),Z1098,Z1098⟩,⟨(R u68 Z1860 68),Z6923,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2742 117)⟩,⟨⟨(R u65 Z430 65),Z4133,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1229 u96 96),Z6036,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2121 121),Z7140,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z657,(R Z4749 u78 78),Z657,Z657⟩,⟨Z1403,Z6498,Z1403,Z1403⟩,⟨Z2319,Z7358,Z2319,Z2319⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,(R (R Z5267 u63 63) u127 127),Z964,Z964⟩,⟨(R u65 Z1698 65),(R Z6823 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z7733,Z2607,Z2607⟩⟩,⟨⟨(R Z275 u78 78),Z3801,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1120,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1120,Z1120⟩,⟨Z1919,Z6985,Z1919,Z1919⟩,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z526,(R (R Z4418 u63 63) u127 127),Z526,Z526⟩,⟨(R u90 Z1316 90),Z6172,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2194,Z7205,Z2194,Z2194⟩,(R u121 Z2977 121)⟩,⟨⟨Z717,(R (R Z4839 u78 78) u106 106),Z717,Z717⟩,⟨Z1472,(R Z6548 u104 104),Z1472,Z1472⟩,⟨Z2353,(R Z7392 u111 111),Z2353,Z2353⟩,Z3335⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3675,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5493 u63 63) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1763 u106 106),(R Z6842 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2668,(R Z7776 u104 104),Z2668,Z2668⟩⟩,⟨⟨Z322,Z3861,Z322,Z322⟩,⟨Z1153,(R (R Z5827 u63 63) u127 127),Z1153,Z1153⟩,⟨(R Z1971 u104 104),(R Z7019 u111 111),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4585 u63 63) u106 106) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u90 Z1338 90),Z6242,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2239,Z7252,Z2239,Z2239⟩,(R Z3050 u127 127)⟩,⟨⟨(R u80 Z737 80),(R Z4876 u78 78),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨(R u32 Z1504 32),Z6682,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2376,Z7588,Z2376,Z2376⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3718,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),(R (R Z5580 u63 63) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1816,(R Z6869 u104 104),Z1816,Z1816⟩,⟨(R u120 Z2710 120),Z7810,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4008 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1179,Z5958,Z1179,Z1179⟩,⟨(R (R Z2024 u104 104) u111 111),Z7063,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u57 Z2921 57)⟩,⟨⟨Z611,(R (R Z4689 u63 63) u127 127),Z611,Z611⟩,⟨Z1373,Z6412,Z1373,Z1373⟩,⟨Z2273,Z7328,Z2273,Z2273⟩,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z840 65),Z4977,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1556 32),Z6744,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2424 u63 63),Z7655,(R Z2424 u63 63),(R Z2424 u63 63)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R Z5171 u63 63) u127 127),Z935,Z935⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6775,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7701,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3763,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1103,(R (R Z5707 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u53 Z1874 53),Z6961,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2747 117)⟩,⟨⟨Z447,Z4157,Z447,Z447⟩,⟨(R u57 Z1253 57),Z6060,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),Z7154,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2944 121)⟩,⟨⟨Z661,(R Z4757 u78 78),Z661,Z661⟩,⟨(R u90 Z1423 90),Z6508,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2328,Z7365,Z2328,Z2328⟩,(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z969,(R (R Z5297 u63 63) u127 127),Z969,Z969⟩,⟨Z1712,Z6829,Z1712,Z1712⟩,⟨Z2634,(R Z7738 u111 111),Z2634,Z2634⟩⟩,⟨⟨Z281,Z3808,Z281,Z281⟩,⟨Z1124,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1124,Z1124⟩,⟨Z1939,Z6992,Z1939,Z1939⟩,(R u117 Z2784 117)⟩,⟨⟨Z538,(R Z4476 u106 106),Z538,Z538⟩,⟨(R u90 Z1322 90),Z6196,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2210,(R Z7224 u111 111),Z2210,Z2210⟩,(R u57 Z3001 57)⟩,⟨⟨Z721,(R Z4847 u78 78),Z721,Z721⟩,⟨Z1478,Z6562,Z1478,Z1478⟩,⟨Z2357,Z7497,Z2357,Z2357⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3684,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R (R Z5508 u63 63) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,(R Z6850 u104 104),Z1787,Z1787⟩,⟨Z2696,(R (R Z7784 u104 104) u111 111),Z2696,Z2696⟩⟩,⟨⟨Z330,Z3873,Z330,Z330⟩,⟨Z1158,(R (R Z5842 u63 63) u127 127),Z1158,Z1158⟩,⟨(R Z1976 u104 104),(R Z7031 u111 111),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u120 Z2892 120)⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R (R Z4618 u63 63) u127 127),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1343,Z6258,Z1343,Z1343⟩,⟨Z2243,Z7261,Z2243,Z2243⟩,(R u64 Z3069 64)⟩,⟨⟨Z745,(R Z4884 u78 78),Z745,Z745⟩,⟨(R u32 Z1514 32),Z6722,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7597,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3725,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),Z5654,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),(R Z6875 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R Z7827 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,(R Z4025 u78 78),Z387,Z387⟩,⟨(R u32 Z1184 32),Z5988,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2029 u111 111),Z7110,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z2928 57)⟩,⟨⟨Z637,Z4704,Z637,Z637⟩,⟨Z1384,Z6422,Z1384,Z1384⟩,⟨Z2278,Z7338,Z2278,Z2278⟩,Z3105⟩,⟨⟨Z859,(R (R (R Z5020 u63 63) u106 106) u127 127),Z859,Z859⟩,⟨Z1564,Z6751,Z1564,Z1564⟩,⟨Z2455,(R Z7661 u104 104),Z2455,Z2455⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z947,(R (R Z5186 u63 63) u127 127),Z947,Z947⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6813,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2560,Z7708,Z2560,Z2560⟩⟩,⟨⟨Z242,Z3782,Z242,Z242⟩,⟨Z1108,(R (R Z5737 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u117 Z1903 117),Z6972,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2751 117)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4187 u63 63) u127 127),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6074,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2151,Z7163,Z2151,Z2151⟩,(R u57 Z2948 57)⟩,⟨⟨Z671,(R (R (R Z4767 u63 63) u78 78) u127 127),Z671,Z671⟩,⟨(R u90 Z1435 90),Z6514,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2345 u111 111),Z7373,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5312 u63 63) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1729,(R Z6833 u104 104),Z1729,Z1729⟩,⟨Z2649,Z7749,Z2649,Z2649⟩⟩,⟨⟨Z303,Z3833,Z303,Z303⟩,⟨Z1128,(R (R Z5795 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1949,(R Z7003 u104 104),Z1949,Z1949⟩,(R u117 Z2788 117)⟩,⟨⟨Z544,(R (R Z4510 u63 63) u127 127),Z544,Z544⟩,⟨(R u90 Z1328 90),Z6206,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2217,Z7234,Z2217,Z2217⟩,(R u57 Z3014 57)⟩,⟨⟨Z725,(R (R Z4859 u78 78) u106 106),Z725,Z725⟩,⟨Z1495,Z6588,Z1495,Z1495⟩,⟨Z2361,Z7527,Z2361,Z2361⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3691,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1799,Z6856,Z1799,Z1799⟩,⟨Z2700,(R Z7791 u111 111),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z335 4),Z3877,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1164,(R (R Z5856 u63 63) u127 127),Z1164,Z1164⟩,⟨Z1985,Z7044,Z1985,Z1985⟩,(R u120 (R Z2908 u104 104) 120)⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R Z4645 u63 63) u127 127),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1352,Z6286,Z1352,Z1352⟩,⟨Z2248,(R Z7275 u111 111),Z2248,Z2248⟩,Z3076⟩,⟨⟨(R u80 Z793 80),(R (R (R Z4897 u63 63) u78 78) u127 127),(R u80 Z793 80),(R u80 Z793 80)⟩,⟨(R u90 Z1531 90),Z6731,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7624 u111 111),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3424⟩⟩,⟨⟨⟨Z175,Z3732,Z175,Z175⟩,⟨(R u117 Z1069 117),(R Z5669 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),Z6897,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),(R Z7843 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4048 u63 63) u78 78) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1205 u56 56),(R Z6008 u104 104),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2055 u56 56),Z7118,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2932 121)⟩,⟨⟨Z641,(R (R Z4726 u63 63) u127 127),Z641,Z641⟩,⟨Z1390,Z6450,Z1390,Z1390⟩,⟨(R Z2290 u106 106),Z7344,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z885 u26 26),(R (R Z5046 u63 63) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1591,Z6755,Z1591,Z1591⟩,⟨(R u64 Z2460 64),(R Z7667 u104 104),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z5211,Z954,Z954⟩,⟨Z1680,Z6819,Z1680,Z1680⟩,⟨Z2585,(R (R Z7720 u104 104) u111 111),Z2585,Z2585⟩⟩,⟨⟨Z250,Z3789,Z250,Z250⟩,⟨Z1116,(R (R Z5752 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u117 Z1911 117),(R Z6976 u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2760 53)⟩,⟨⟨Z515,(R (R Z4252 u63 63) u127 127),Z515,Z515⟩,⟨(R u121 Z1277 121),Z6134,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2161,Z7177,Z2161,Z2161⟩,(R u57 Z2954 57)⟩,⟨⟨Z677,(R Z4823 u78 78),Z677,Z677⟩,⟨Z1458,Z6538,Z1458,Z1458⟩,⟨Z2349,(R Z7384 u104 104),Z2349,Z2349⟩,Z3325⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3647,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5463 u63 63) u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1750,Z6837,Z1750,Z1750⟩,⟨Z2662,Z7759,Z2662,Z2662⟩⟩,⟨⟨Z315,Z3840,Z315,Z315⟩,⟨Z1137,(R (R Z5815 u63 63) u127 127),Z1137,Z1137⟩,⟨Z1967,Z7009,Z1967,Z1967⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z555 4),(R (R Z4550 u63 63) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u90 Z1332 90),Z6220,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2225,Z7244,Z2225,Z2225⟩,(R u121 Z3029 121)⟩,⟨⟨(R u80 Z732 80),(R (R Z4865 u78 78) u106 106),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1499,(R Z6630 u104 104),Z1499,Z1499⟩,⟨Z2365,Z7574,Z2365,Z2365⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3707,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R (R Z5565 u63 63) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1808,(R Z6863 u104 104),Z1808,Z1808⟩,⟨(R u120 Z2705 120),(R Z7803 u104 104),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3889,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1174,(R (R Z5867 u63 63) u127 127),Z1174,Z1174⟩,⟨Z1998,Z7057,Z1998,Z1998⟩,(R u57 Z2916 57)⟩,⟨⟨Z603,(R (R Z4669 u63 63) u127 127),Z603,Z603⟩,⟨Z1364,Z6394,Z1364,Z1364⟩,⟨Z2264,(R Z7284 u111 111),Z2264,Z2264⟩,Z3093⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u96 96),Z4919,(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R u80 (R Z810 u78 78) 80) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6738,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2412,(R Z7640 u111 111),Z2412,Z2412⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3738,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1088,Z5680,Z1088,Z1088⟩,⟨(R u68 Z1848 68),Z6910,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u65 Z422 65),Z4104,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1215 120),Z6016,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u57 Z2089 57),Z7132,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z647 u78 78),(R (R Z4730 u63 63) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1394,Z6460,Z1394,Z1394⟩,⟨Z2295,Z7349,Z2295,Z2295⟩,(R u64 Z3170 64)⟩,⟨⟨(R u90 Z899 90),(R (R Z5072 u63 63) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6759,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u64 Z2471 64),(R (R Z7675 u104 104) u111 111),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3534,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z913,(R (R Z5147 u63 63) u127 127),Z913,Z913⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6769,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7692,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3756,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1100,(R (R Z5697 u63 63) u127 127),Z1100,Z1100⟩,⟨(R u68 Z1864 68),Z6928,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u65 Z431 65),Z4142,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z6040,Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z7141,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2941 121)⟩,⟨⟨Z658,(R (R (R Z4750 u63 63) u78 78) u127 127),Z658,Z658⟩,⟨(R u32 Z1412 32),Z6500,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2320,Z7362,Z2320,Z2320⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R (R (R Z5276 u63 63) u106 106) u127 127),Z966,Z966⟩,⟨(R u65 Z1700 65),Z6824,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,(R Z7735 u104 104),Z2608,Z2608⟩⟩,⟨⟨(R Z276 u78 78),Z3803,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1121,(R Z5772 u106 106),Z1121,Z1121⟩,⟨Z1924,(R Z6986 u104 104),Z1924,Z1924⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨Z531,(R (R Z4419 u63 63) u127 127),Z531,Z531⟩,⟨(R u90 Z1317 90),Z6186,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2196,(R Z7212 u111 111),Z2196,Z2196⟩,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨Z718,(R Z4841 u78 78),Z718,Z718⟩,⟨Z1473,Z6550,Z1473,Z1473⟩,⟨Z2354,Z7393,Z2354,Z2354⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5498 u63 63) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1764 u106 106),Z6843,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2692 u56 56),(R Z7779 u111 111),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z327,Z3862,Z327,Z327⟩,⟨Z1155,(R (R Z5831 u63 63) u127 127),Z1155,Z1155⟩,⟨(R Z1972 u104 104),(R Z7023 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R (R Z4586 u63 63) u106 106) u127 127),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨(R u90 Z1339 90),Z6250,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2240 u111 111),Z7253,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3052⟩,⟨⟨(R u80 Z739 80),(R Z4881 u78 78),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1508,Z6714,Z1508,Z1508⟩,⟨Z2377,Z7589,Z2377,Z2377⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3719,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),Z5584,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,(R Z6870 u104 104),Z1817,Z1817⟩,⟨Z2716,(R Z7812 u111 111),Z2716,Z2716⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R (R Z4009 u78 78) u106 106),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1180,Z5962,Z1180,Z1180⟩,⟨(R Z2026 u104 104),Z7064,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u57 Z2922 57)⟩,⟨⟨Z613,(R (R Z4690 u63 63) u127 127),Z613,Z613⟩,⟨Z1374,Z6414,Z1374,Z1374⟩,⟨Z2274,Z7332,Z2274,Z2274⟩,Z3102⟩,⟨⟨(R u65 Z843 65),(R (R Z4978 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1558 32),(R Z6745 u111 111),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2425 u63 63),Z7656,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,Z5176,Z938,Z938⟩,⟨(R u32 Z1617 32),(R Z6776 u111 111),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7702 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z225,Z3775,Z225,Z225⟩,⟨Z1104,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1104,Z1104⟩,⟨(R u53 Z1879 53),Z6962,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2748 117)⟩,⟨⟨(R Z461 u26 26),Z4183,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u57 Z1254 57),Z6064,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u106 106),(R Z7155 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2945 121)⟩,⟨⟨Z662,(R (R Z4758 u78 78) u106 106),Z662,Z662⟩,⟨(R u90 Z1424 90),(R Z6510 u104 104),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2330,Z7366,Z2330,Z2330⟩,(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3614,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R (R Z5302 u63 63) u127 127),Z970,Z970⟩,⟨Z1717,Z6830,Z1717,Z1717⟩,⟨Z2635,(R Z7742 u104 104),Z2635,Z2635⟩⟩,⟨⟨Z291,Z3809,Z291,Z291⟩,⟨Z1125,(R Z5786 u106 106),Z1125,Z1125⟩,⟨Z1942,Z6997,Z1942,Z1942⟩,(R u117 Z2785 117)⟩,⟨⟨Z540,Z4489,Z540,Z540⟩,⟨(R u90 Z1325 90),Z6198,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2212,Z7228,Z2212,Z2212⟩,(R u57 Z3002 57)⟩,⟨⟨Z722,(R (R (R Z4848 u63 63) u78 78) u127 127),Z722,Z722⟩,⟨Z1479,Z6570,Z1479,Z1479⟩,⟨Z2358,Z7508,Z2358,Z2358⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3686,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R (R Z5531 u63 63) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1793,Z6851,Z1793,Z1793⟩,⟨(R u120 Z2697 120),Z7787,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z332,Z3874,Z332,Z332⟩,⟨Z1160,(R (R Z5846 u63 63) u127 127),Z1160,Z1160⟩,⟨Z1977,(R Z7034 u111 111),Z1977,Z1977⟩,(R u120 Z2898 120)⟩,⟨⟨(R u68 Z586 68),(R (R Z4620 u63 63) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1346,Z6260,Z1346,Z1346⟩,⟨Z2245,(R Z7262 u111 111),Z2245,Z2245⟩,(R u64 Z3070 64)⟩,⟨⟨Z748,(R Z4887 u78 78),Z748,Z748⟩,⟨(R u32 Z1515 32),Z6726,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2397 u78 78) u106 106),Z7600,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3726,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),(R (R Z5662 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),Z6876,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R (R Z7834 u104 104) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4045 u63 63) u78 78) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1187 32),Z5990,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2031,(R Z7112 u104 104),Z2031,Z2031⟩,(R u57 Z2929 57)⟩,⟨⟨Z638,(R (R Z4706 u63 63) u127 127),Z638,Z638⟩,⟨Z1386,Z6424,Z1386,Z1386⟩,⟨Z2285,Z7339,Z2285,Z2285⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z864,(R (R Z5028 u63 63) u127 127),Z864,Z864⟩,⟨Z1565,Z6752,Z1565,Z1565⟩,⟨Z2456,Z7662,Z2456,Z2456⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z948,Z5190,Z948,Z948⟩,⟨(R u32 (R Z1627 u16 16) 32),Z6814,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2576,(R Z7712 u104 104),Z2576,Z2576⟩⟩,⟨⟨Z244,Z3784,Z244,Z244⟩,⟨Z1110,(R (R Z5742 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u117 Z1905 117),Z6973,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2752 117)⟩,⟨⟨Z493,(R (R Z4188 u63 63) u127 127),Z493,Z493⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6092 u111 111),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2157,(R Z7164 u111 111),Z2157,Z2157⟩,(R u57 Z2949 57)⟩,⟨⟨Z672,(R (R (R Z4783 u63 63) u78 78) u127 127),Z672,Z672⟩,⟨(R u90 Z1436 90),Z6520,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2346,(R Z7374 u111 111),Z2346,Z2346⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3629,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5430 u63 63) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1734,Z6834,Z1734,Z1734⟩,⟨Z2658,(R Z7751 u111 111),Z2658,Z2658⟩⟩,⟨⟨Z304,Z3835,Z304,Z304⟩,⟨Z1129,(R (R Z5801 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1955,Z7004,Z1955,Z1955⟩,(R u117 Z2789 117)⟩,⟨⟨Z546,(R (R Z4512 u63 63) u127 127),Z546,Z546⟩,⟨(R u90 Z1329 90),Z6208,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2219,(R Z7235 u111 111),Z2219,Z2219⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z727 u16 16),(R (R Z4860 u78 78) u106 106),(R Z727 u16 16),(R Z727 u16 16)⟩,⟨Z1496,(R Z6592 u111 111),Z1496,Z1496⟩,⟨Z2362,Z7535,Z2362,Z2362⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3692,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1023,(R (R Z5558 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1802,(R Z6857 u104 104),Z1802,Z1802⟩,⟨Z2701,Z7792,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z340 4),Z3878,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1165,Z5860,Z1165,Z1165⟩,⟨Z1986,Z7049,Z1986,Z1986⟩,(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,⟨⟨(R u68 Z592 68),(R (R Z4646 u63 63) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1355,Z6350,Z1355,Z1355⟩,⟨Z2254,(R Z7279 u104 104),Z2254,Z2254⟩,Z3086⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R Z4901 u78 78),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨(R u90 Z1533 90),Z6732,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2402,(R Z7627 u111 111),Z2402,Z2402⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3733,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1070,(R Z5670 u106 106),Z1070,Z1070⟩,⟨(R u4 Z1836 4),(R Z6898 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z415 65),(R Z4084 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1209,Z6009,Z1209,Z1209⟩,⟨(R Z2056 u56 56),Z7124,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z2933 121)⟩,⟨⟨Z644,(R (R Z4727 u63 63) u127 127),Z644,Z644⟩,⟨Z1391,Z6452,Z1391,Z1391⟩,⟨(R Z2291 u106 106),Z7345,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z888 u26 26),(R (R Z5050 u63 63) u127 127),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1593,Z6756,Z1593,Z1593⟩,⟨(R u64 Z2462 64),(R Z7670 u111 111),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3586,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R (R Z5221 u63 63) u127 127),Z956,Z956⟩,⟨(R u65 Z1689 65),Z6820,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z7723,Z2598,Z2598⟩⟩,⟨⟨Z251,Z3791,Z251,Z251⟩,⟨Z1117,(R (R (R Z5760 u63 63) u106 106) u127 127),Z1117,Z1117⟩,⟨(R u117 Z1913 117),Z6978,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2761 53)⟩,⟨⟨Z517,Z4328,Z517,Z517⟩,⟨(R u121 Z1279 121),Z6156,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2162,Z7179,Z2162,Z2162⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z678 u16 16),(R Z4824 u78 78),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1469,Z6542,Z1469,Z1469⟩,⟨Z2350,(R (R Z7385 u104 104) u111 111),Z2350,Z2350⟩,Z3327⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1760 u106 106),Z6839,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2663,(R Z7760 u111 111),Z2663,Z2663⟩⟩,⟨⟨Z316,Z3854,Z316,Z316⟩,⟨Z1141,(R (R Z5816 u63 63) u127 127),Z1141,Z1141⟩,⟨Z1968,(R Z7010 u104 104),Z1968,Z1968⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z560 4),(R (R Z4552 u63 63) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u90 Z1335 90),(R Z6222 u111 111),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2236 u111 111),(R Z7245 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u80 Z733 80),(R (R Z4866 u78 78) u106 106),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1500,(R Z6632 u104 104),Z1500,Z1500⟩,⟨Z2366,(R Z7575 u111 111),Z2366,Z2366⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3710,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1033 53),Z5570,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1813,Z6864,Z1813,Z1813⟩,⟨Z2706,(R (R Z7805 u104 104) u111 111),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3970 u63 63) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1176,(R (R Z5868 u63 63) u127 127),Z1176,Z1176⟩,⟨Z2003,Z7058,Z2003,Z2003⟩,(R u57 Z2917 57)⟩,⟨⟨Z605,(R (R Z4670 u63 63) u127 127),Z605,Z605⟩,⟨Z1368,Z6402,Z1368,Z1368⟩,⟨Z2266,(R Z7287 u111 111),Z2266,Z2266⟩,Z3098⟩,⟨⟨Z811,(R (R Z4920 u63 63) u127 127),Z811,Z811⟩,⟨Z1553,Z6740,Z1553,Z1553⟩,⟨Z2414,Z7643,Z2414,Z2414⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3739,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1090,Z5685,Z1090,Z1090⟩,⟨(R u68 Z1853 68),(R Z6911 u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u65 Z424 65),Z4116,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1218 120),(R Z6018 u111 111),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u57 Z2095 57),Z7133,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z648 u78 78),(R (R Z4731 u63 63) u127 127),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u32 Z1399 32),Z6480,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2308,(R Z7350 u111 111),Z2308,Z2308⟩,Z3183⟩,⟨⟨(R u90 Z901 90),(R (R Z5101 u63 63) u127 127),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6760,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2476 u16 16),Z7678,(R Z2476 u16 16),(R Z2476 u16 16)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3536,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R (R Z5156 u63 63) u106 106) u127 127),Z917,Z917⟩,⟨(R u32 Z1611 32),Z6770,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7693,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3757,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1101,(R (R Z5701 u63 63) u127 127),Z1101,Z1101⟩,⟨(R Z1865 u104 104),(R Z6929 u111 111),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u117 Z2744 117)⟩,⟨⟨Z436,Z4143,Z436,Z436⟩,⟨(R u57 Z1248 57),Z6052,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),(R Z7142 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z659,(R Z4754 u78 78),Z659,Z659⟩,⟨(R Z1418 u26 26),Z6502,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2321,Z7363,Z2321,Z2321⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z967,(R (R Z5284 u63 63) u127 127),Z967,Z967⟩,⟨(R u65 Z1703 65),Z6825,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2610,Z7736,Z2610,Z2610⟩⟩,⟨⟨(R Z279 u78 78),Z3805,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1122,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1122,Z1122⟩,⟨Z1935,Z6988,Z1935,Z1935⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z532,(R (R Z4420 u63 63) u127 127),Z532,Z532⟩,⟨(R u90 Z1319 90),Z6190,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2198,Z7217,Z2198,Z2198⟩,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨Z719,(R Z4842 u78 78),Z719,Z719⟩,⟨Z1475,Z6552,Z1475,Z1475⟩,⟨Z2355,Z7491,Z2355,Z2355⟩,Z3339⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3679,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5502 u63 63) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,Z6844,Z1765,Z1765⟩,⟨(R u120 Z2693 120),(R Z7782 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z328,Z3866,Z328,Z328⟩,⟨Z1156,(R (R Z5836 u63 63) u127 127),Z1156,Z1156⟩,⟨(R Z1973 u104 104),(R (R Z7024 u104 104) u111 111),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4588 u63 63) u106 106) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u90 Z1340 90),Z6254,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2241 u111 111),(R Z7254 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u64 Z3057 64)⟩,⟨⟨Z742,(R (R (R Z4882 u63 63) u78 78) u127 127),Z742,Z742⟩,⟨Z1509,Z6720,Z1509,Z1509⟩,⟨Z2382,Z7592,Z2382,Z2382⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3721,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),(R (R Z5585 u63 63) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,(R (R Z6871 u104 104) u111 111),Z1818,Z1818⟩,⟨(R u53 Z2721 53),(R Z7819 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4012 u78 78) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1181,Z5981,Z1181,Z1181⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z7065 u111 111),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u57 Z2926 57)⟩,⟨⟨Z615,(R (R Z4691 u63 63) u127 127),Z615,Z615⟩,⟨Z1376,Z6416,Z1376,Z1376⟩,⟨Z2275,Z7335,Z2275,Z2275⟩,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z849 65),(R (R Z5001 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1559 32),Z6748,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2426 u63 63),(R Z7657 u111 111),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5177 u63 63) u127 127),Z943,Z943⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6798,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7703,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z228,Z3778,Z228,Z228⟩,⟨Z1105,(R (R Z5724 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u53 Z1885 53),Z6967,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2749 117)⟩,⟨⟨Z462,(R (R Z4185 u63 63) u127 127),Z462,Z462⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6066,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2147,(R Z7159 u104 104),Z2147,Z2147⟩,Z2946⟩,⟨⟨Z669,(R Z4761 u78 78),Z669,Z669⟩,⟨Z1429,(R Z6512 u104 104),Z1429,Z1429⟩,⟨(R Z2342 u111 111),(R Z7367 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3617,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5306 u63 63) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1720,Z6831,Z1720,Z1720⟩,⟨Z2639,Z7744,Z2639,Z2639⟩⟩,⟨⟨Z301,Z3823,Z301,Z301⟩,⟨Z1126,(R (R (R Z5787 u63 63) u106 106) u127 127),Z1126,Z1126⟩,⟨Z1945,(R Z6998 u111 111),Z1945,Z1945⟩,(R u117 Z2786 117)⟩,⟨⟨Z541,Z4491,Z541,Z541⟩,⟨(R u90 Z1326 90),Z6200,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2213,Z7230,Z2213,Z2213⟩,(R u57 Z3003 57)⟩,⟨⟨Z723,(R (R Z4849 u78 78) u106 106),Z723,Z723⟩,⟨Z1481,Z6582,Z1481,Z1481⟩,⟨Z2359,Z7512,Z2359,Z2359⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3689,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R (R Z5541 u63 63) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1796,Z6852,Z1796,Z1796⟩,⟨(R u120 Z2698 120),(R Z7788 u111 111),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,⟨Z1161,(R (R Z5851 u63 63) u127 127),Z1161,Z1161⟩,⟨Z1982,Z7041,Z1982,Z1982⟩,(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩,⟨⟨(R u68 Z587 68),Z4625,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1347,Z6280,Z1347,Z1347⟩,⟨Z2246,Z7268,Z2246,Z2246⟩,(R u64 Z3071 64)⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4888 u63 63) u78 78) u127 127),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1516 32),Z6727,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2398 u78 78),Z7601,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3727,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),(R Z5664 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),(R Z6878 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R Z7835 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4046 u63 63) u78 78) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1193 32),Z5998,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2032,Z7114,Z2032,Z2032⟩,(R u121 Z2930 121)⟩,⟨⟨Z639,(R (R Z4708 u63 63) u127 127),Z639,Z639⟩,⟨Z1388,(R Z6428 u104 104),Z1388,Z1388⟩,⟨Z2287,(R Z7340 u111 111),Z2287,Z2287⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z871,(R (R Z5035 u63 63) u127 127),Z871,Z871⟩,⟨Z1570,Z6753,Z1570,Z1570⟩,⟨(R u64 Z2457 64),Z7663,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,(R (R Z5191 u63 63) u127 127),Z950,Z950⟩,⟨Z1659,(R Z6815 u111 111),Z1659,Z1659⟩,⟨Z2581,(R Z7715 u111 111),Z2581,Z2581⟩⟩,⟨⟨Z248,Z3786,Z248,Z248⟩,⟨Z1113,(R (R Z5746 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u117 Z1907 117),Z6974,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2758 53)⟩,⟨⟨Z512,(R (R Z4249 u63 63) u127 127),Z512,Z512⟩,⟨(R u121 Z1274 121),Z6094,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2158,(R Z7167 u111 111),Z2158,Z2158⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z675 u16 16),(R Z4806 u78 78),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R Z1445 u96 96),Z6526,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2347 u111 111),Z7379,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3321⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3641,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),Z5452,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1739,Z6835,Z1739,Z1739⟩,⟨Z2660,(R Z7755 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z306,Z3837,Z306,Z306⟩,⟨Z1134,(R (R Z5806 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1957,Z7005,Z1957,Z1957⟩,Z2806⟩,⟨⟨(R u4 Z548 4),Z4520,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u90 Z1330 90),(R Z6210 u104 104),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2223,Z7238,Z2223,Z2223⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z728 u16 16),(R (R Z4861 u78 78) u106 106),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1497,Z6594,Z1497,Z1497⟩,⟨Z2363,(R Z7561 u111 111),Z2363,Z2363⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3694,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),Z5559,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1803,Z6859,Z1803,Z1803⟩,⟨(R u120 Z2703 120),(R Z7797 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3879,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1167,(R (R Z5861 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1990,(R Z7050 u111 111),Z1990,Z1990⟩,(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩,⟨⟨Z599,(R (R Z4647 u63 63) u127 127),Z599,Z599⟩,⟨Z1358,Z6358,Z1358,Z1358⟩,⟨Z2256,(R (R Z7280 u104 104) u111 111),Z2256,Z2256⟩,Z3087⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R (R Z4902 u63 63) u78 78) u127 127),(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R u80 (R Z807 u78 78) 80) u96 96)⟩,⟨Z1535,Z6736,Z1535,Z1535⟩,⟨Z2403,Z7633,Z2403,Z2403⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3735,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1076,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1076,Z1076⟩,⟨(R u4 Z1837 4),Z6901,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z418 65),Z4088,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1211,Z6010,Z1211,Z1211⟩,⟨Z2083,(R Z7125 u111 111),Z2083,Z2083⟩,(R u121 Z2934 121)⟩,⟨⟨Z645,(R (R Z4728 u63 63) u127 127),Z645,Z645⟩,⟨Z1392,Z6456,Z1392,Z1392⟩,⟨(R Z2292 u106 106),(R Z7347 u104 104),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z890 u26 26),(R (R Z5055 u63 63) u127 127),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1596,Z6757,Z1596,Z1596⟩,⟨Z2465,(R Z7673 u104 104),Z2465,Z2465⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R Z5234 u63 63) u127 127),Z958,Z958⟩,⟨(R u65 Z1692 65),Z6821,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,(R Z7724 u111 111),Z2599,Z2599⟩⟩,⟨⟨Z264,Z3792,Z264,Z264⟩,⟨Z1118,(R Z5761 u106 106),Z1118,Z1118⟩,⟨(R u117 Z1914 117),(R Z6979 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2762 53)⟩,⟨⟨Z519,(R (R Z4366 u63 63) u127 127),Z519,Z519⟩,⟨(R u121 Z1280 121),Z6162,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z7184,Z2189,Z2189⟩,(R u121 Z2974 121)⟩,⟨⟨Z705,(R (R (R Z4825 u63 63) u78 78) u127 127),Z705,Z705⟩,⟨Z1470,Z6544,Z1470,Z1470⟩,⟨Z2351,Z7388,Z2351,Z2351⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3671,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5480 u63 63) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1761,Z6840,Z1761,Z1761⟩,⟨Z2665,(R Z7763 u111 111),Z2665,Z2665⟩⟩,⟨⟨Z317,Z3858,Z317,Z317⟩,⟨Z1146,Z5821,Z1146,Z1146⟩,⟨Z1969,(R Z7013 u111 111),Z1969,Z1969⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u4 Z561 4),(R Z4557 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1336 90),(R Z6224 u111 111),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2237 u111 111),Z7248,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u80 Z734 80),(R (R (R (R Z4867 u63 63) u78 78) u106 106) u127 127),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨(R u32 Z1502 32),Z6634,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2367,Z7578,Z2367,Z2367⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3712,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R (R Z5571 u63 63) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1814,Z6865,Z1814,Z1814⟩,⟨Z2707,(R Z7806 u104 104),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z361 68),(R Z3977 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1177,(R (R Z5872 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2016,Z7059,Z2016,Z2016⟩,(R u57 Z2918 57)⟩,⟨⟨Z607,(R (R Z4671 u63 63) u127 127),Z607,Z607⟩,⟨Z1369,Z6406,Z1369,Z1369⟩,⟨Z2267,(R Z7290 u111 111),Z2267,Z2267⟩,(R Z3099 u128 128)⟩,⟨⟨(R u1 Z814 1),(R (R Z4936 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1554 32),(R Z6742 u104 104),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2416,Z7648,Z2416,Z2416⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3741,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1093,(R (R Z5686 u63 63) u127 127),Z1093,Z1093⟩,⟨(R u68 Z1854 68),Z6913,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z427 65),(R (R Z4118 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1221 120),(R Z6020 u111 111),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u57 Z2100 57),(R Z7134 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z649 u78 78),(R (R Z4732 u63 63) u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u32 Z1400 32),Z6494,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2316,Z7353,Z2316,Z2316⟩,Z3204⟩,⟨⟨Z903,Z5113,Z903,Z903⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6761 u111 111),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u80 Z2493 80),(R Z7679 u111 111),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31797 ok31797)
