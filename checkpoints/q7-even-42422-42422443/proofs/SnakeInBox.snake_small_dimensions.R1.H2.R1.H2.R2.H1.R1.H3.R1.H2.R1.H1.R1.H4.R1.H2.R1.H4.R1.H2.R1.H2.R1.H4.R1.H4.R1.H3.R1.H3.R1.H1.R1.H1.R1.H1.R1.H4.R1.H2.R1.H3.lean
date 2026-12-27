import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s32995 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 8117540278809540624454) (lf 90117)) (node (lf 12013887651) (lf 1117012562409111580) (lf 12013887651) (lf 12013887651)) (node (lf 118211393167559) (lf 9371873843126332932172) (lf 118211393167559) (lf 118211393167559)) (node (lf 909411) (lf 7305631310497920057364) (lf 909411) (lf 909411))) (node (node (lf 1646761) (lf 1089564) (lf 1646761) (lf 1646761)) (node (lf 33538124898317) (lf 9372026940224896368670) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523139655) (lf 1130524465097834552) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419363505) (lf 8117423158830949711894) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879587985) (lf 1026922978548154426) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914660876304) (lf 7896134300734210031662) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118211661586583) (lf 6494001588452941152268) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058409375531192) (lf 140751985131608) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 120409073868939) (lf 1135039056419192944) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559963) (lf 139650460008506) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364353055) (lf 140747824283662) (lf 69825364353055) (lf 69825364353055)) (node (lf 3211535) (lf 8117414165925346115632) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8855220868584682405918) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 9298122896727891165262) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 7969840197942238478356) (lf 1663147) (lf 1663147))) (node (node (lf 42333143932939) (lf 1080950781048127518) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460059277) (lf 9150422824656682041388) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523155985) (lf 6936615359831718608908) (lf 44535523155985) (lf 44535523155985)) (node (lf 974931) (lf 1153049058022850582) (lf 974931) (lf 974931))) (node (node (lf 10182728842672787832836) (lf 16107044871) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959840803) (lf 9150611976940543574062) (lf 3959840803) (lf 3959840803)) (node (lf 16711885015) (lf 1153024868095590412) (lf 16711885015) (lf 16711885015)) (node (lf 141304224522429) (lf 1153018272367902752) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569869) (lf 1116987273641295900) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 9371909862027747311674) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598382910851810972958756) (lf 1153012773601722382) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522847) (lf 1153042462697816112) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 7046832169) (lf 112160789856286) (lf 7046832169) (lf 7046832169)) (node (lf 13893214411) (lf 9298276023513268551766) (lf 13893214411) (lf 13893214411)) (node (lf 16175177901) (lf 1044916484390502420) (lf 16175177901) (lf 16175177901))) (node (node (lf 81605370651179753903570950) (lf 1135001673023848492) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 8043744281021662281772) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 1153002877862707212) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 140748629688358) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 1026932874152804428) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12684927125) (lf 16643981366) (lf 12684927125) (lf 12684927125)) (node (lf 12765696389844703002698) (lf 1153049057351761932) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1153061709118619838) (lf 891800692518862880) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10551960982613844549654) (lf 981886979388424220) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 69823216672799) (lf 139651667968076) (lf 69823216672799) (lf 69823216672799)) (node (lf 135255904026822) (lf 990869989521752078) (lf 135255904026822) (lf 135255904026822)) (node (lf 3408175) (lf 103360401899580) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 3959808043) (lf 8043708244528061857822) (lf 3959808043) (lf 3959808043)) (node (lf 100344827885064449117683724) (lf 1130506870495608852) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114734831) (lf 7010483406417541988374) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187857) (lf 1089590) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 9297996778346138517550) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960373522580) (lf 972862191303327756) (lf 120960373522580) (lf 120960373522580)) (node (lf 13872496543863466164280) (lf 990895282450038844) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780631) (lf 981902375437156438) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136297) (lf 1135024762163740726) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 6936651389728249266190) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 846766896207855652) (lf 3293443) (lf 3293443))) (node (node (lf 855771350710796430) (lf 1117004865827602460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14161600707) (lf 138553095848026) (lf 14161600707) (lf 14161600707)) (node (lf 16712081641) (lf 720660612706992148) (lf 16712081641) (lf 16712081641)) (node (lf 3522875) (lf 972881979425620030) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3211609) (lf 140750776680518) (lf 548871)) (node (lf 55528357437477) (lf 1135039055815114780) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893165251) (lf 9150548943038434689100) (lf 13893165251) (lf 13893165251)) (node (lf 811051) (lf 720657310548230164) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 125351036682247) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 95669054717996) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232104501263) (lf 104460249186366) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419314353) (lf 8117459187627968741398) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5570224147) (lf 1144016568389681159) (lf 5570224147) (lf 5570224147)) (node (lf 132503030849705) (lf 9371873826633658515502) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108004270019068054) (lf 7010555458514021908492) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1007675) (lf 127553684439134) (lf 1007675) (lf 1007675))) (node (node (lf 981886983952621706) (lf 783713199668314140) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911276715) (lf 9150503897146556252218) (lf 105015911276715) (lf 105015911276715)) (node (lf 17248788641) (lf 7010483402019495477262) (lf 17248788641) (lf 17248788641)) (node (lf 3178773) (lf 855780692532379696) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 837756396002263070) (lf 11342766243) (lf 11342766243)) (node (lf 14564270279) (lf 9298140911126400680014) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 1153024868632461332) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017446539126980612) (lf 783720902088310828) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 117659287601196) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396576851988690042896) (lf 639588119208902668) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 846764701211131936) (lf 679987) (lf 679987))) (node (node (lf 1220755) (lf 16644104312) (lf 1220755) (lf 1220755)) (node (lf 1466515) (lf 9372026949020989390894) (lf 1466515) (lf 1466515)) (node (lf 1777865) (lf 882782499087351820) (lf 1777865) (lf 1777865)) (node (lf 1139548160517701820) (lf 8560118000500578123808) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 85837127663781805736230924) (lf 1080959575597105180) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021037) (lf 9150611983537613340730) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474179749) (lf 828740403070435342) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178789) (lf 8117423177522647384120) (lf 3178789) (lf 3178789)))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 12416524455) (lf 125354929586206) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 9298239996915272777818) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 792718206879268886) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938927759) (lf 837765192095219719) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994319) (lf 9298276000423524368428) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564352197) (lf 7010438364923710062604) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 972874286870757424) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 1080976068271767559) (lf 1253401) (lf 1253401)) (node (lf 103366039732372) (lf 963882476215304246) (lf 103366039732372) (lf 103366039732372)) (node (lf 1126020867820241098) (lf 6124985643284297842702) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249067261) (lf 990879885126402080) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014166282395) (lf 14362001436) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551866527) (lf 136353267253326) (lf 140200551866527) (lf 140200551866527)) (node (lf 135255903748262) (lf 990869989656068110) (lf 135255903748262) (lf 135255903748262)) (node (lf 3244337) (lf 990895278423507004) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253511) (lf 3539325) (lf 1253511) (lf 1253511)) (node (lf 11611234467) (lf 8043744273325080887326) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 137999447965728) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958095) (lf 720658410059857942) (lf 1958095) (lf 1958095))) (node (node (lf 5435957263) (lf 117656670355510) (lf 5435957263) (lf 5435957263)) (node (lf 131404458745999) (lf 119858445107246) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232775721031) (lf 6493974566855176880140) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956300009) (lf 972881983452151870) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416393365) (lf 1117010364258517078) (lf 12416393365) (lf 12416393365)) (node (lf 1405189058262794264) (lf 1144034160575987766) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2072797) (lf 8117243010447808053262) (lf 2072797) (lf 2072797)) (node (lf 3178761) (lf 972867685774458916) (lf 3178761) (lf 3178761))) (node (node (lf 1297054836638023696) (lf 981897974504865820) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55530505150531) (lf 138553766936676) (lf 55530505150531) (lf 55530505150531)) (node (lf 16712016041) (lf 846761402273595412) (lf 16712016041) (lf 16712016041)) (node (lf 3227973) (lf 140750239809598) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 140752253059152) (lf 286739)) (node (lf 11611185315) (lf 6420241643651337650206) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 9150566957436944203852) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 7010510426915794632724) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 10604290078) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 9297942734051098345516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 113813078204559) (lf 17181925456) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837104) (lf 140747555340310) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161191059) (lf 13825531982) (lf 14161191059) (lf 14161191059)) (node (lf 797232803100295312) (lf 9298122879135705120814) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526426882073) (lf 792710506539778060) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056379) (lf 8560027928508030550048) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477269) (lf 963857187447488540) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150620029082) (lf 8043708259921224646714) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752254075040) (lf 8117288046444081840142) (lf 140752254075040) (lf 140752254075040)) (node (lf 3293461) (lf 1153029268558086192) (lf 3293461) (lf 3293461)))) (node (node (node (lf 106501) (lf 3359083) (lf 106501) (lf 106501)) (node (lf 1384489) (lf 1116979577059983390) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 9372062995410194464846) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 8117459186528457113620) (lf 7315693645) (lf 7315693645))) (node (node (lf 918813498284261508) (lf 11543830572) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739076749) (lf 136350985551916) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 6936642381429482881036) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 990879889287249952) (lf 2023603) (lf 2023603))) (node (node (lf 47830836371475) (lf 17046683653) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416606373) (lf 981886979388424246) (lf 12416606373) (lf 12416606373)) (node (lf 16711885001) (lf 990868890010124300) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902398014) (lf 7969840204539308245024) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 52229017165847) (lf 117653515976732) (lf 52229017165847) (lf 52229017165847)) (node (lf 34638576148527) (lf 9372062984415078187066) (lf 34638576148527) (lf 34638576148527)) (node (lf 1062977070777794724) (lf 7305766415188206534670) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3162407) (lf 990893079400251448) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 15637749925) (lf 139648580960286) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 9372081028500401651824) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 84672462323734) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 963865986695086126) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169870) (lf 963865983540707374) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14161584277) (lf 1153003977374351372) (lf 14161584277) (lf 14161584277)) (node (lf 2040055) (lf 101165405175864) (lf 2040055) (lf 2040055))) (node (node (lf 5972893719) (lf 1135019265209892940) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930775) (lf 963883575726948406) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126020317460381850) (lf 666610815545278478) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224751857) (lf 990879885260718112) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 87421577519247) (lf 16643981340) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650796044446) (lf 125358687682646) (lf 139650796044446) (lf 139650796044446)) (node (lf 66527500738633) (lf 5903633724897170210836) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227961) (lf 1153049060572987452) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253509) (lf 3441023) (lf 1253509) (lf 1253509)) (node (lf 12550791339) (lf 9371909846634584522782) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 138003474497628) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040714415) (lf 8117315072439892623382) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288604689) (lf 131948911968263) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 138550143057966) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151174) (lf 720652911562194956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456441) (lf 990899680496549956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14564139161) (lf 1117012563281772634) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 112162668904506) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 720660612304338958) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 1153018272770555942) (lf 3293449) (lf 3293449))) (node (node (lf 88521290481808) (lf 1144027563506122780) (lf 88521290481808) (lf 88521290481808)) (node (lf 15369543875) (lf 139654083887216) (lf 15369543875) (lf 15369543875)) (node (lf 136904835899561) (lf 990876590349713428) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375437) (lf 1044942872669454404) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1044956066809102428) (lf 1204357)) (node (lf 125905692598437) (lf 9371720695450234617886) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028807) (lf 9372062994310682837068) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 1153018271562596372) (lf 1958091) (lf 1958091))) (node (node (lf 13624369291) (lf 927828393717252126) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511147) (lf 1144008871808253996) (lf 103915728511147) (lf 103915728511147)) (node (lf 130855776895118) (lf 5534662810227242549260) (lf 130855776895118) (lf 130855776895118)) (node (lf 958563) (lf 990874387702579222) (lf 958563) (lf 958563))) (node (node (lf 12013756563) (lf 14630838362) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026295952) (lf 9150566940944269787182) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12691900403601495359512) (lf 7969840193544191967244) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050675347516) (lf 792721500716531744) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 51131384602653) (lf 783720896249823260) (lf 51131384602653) (lf 51131384602653)) (node (lf 1548349) (lf 8043744288718243676218) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 6125057700878335901710) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 972874282844225584) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 7896044219945569435678) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 9150566962934502342742) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 140747421122580) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 981879285692973100) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 9150503889449974857772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794259) (lf 666609716033650700) (lf 1794259) (lf 1794259)) (node (lf 137455463973042) (lf 990882088310505508) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 84023517546404981246148614) (lf 927853682350473292) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12013838485) (lf 14362001462) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608357357961290) (lf 990868890144440332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304358953151) (lf 1153024869437767712) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 34636696838159) (lf 138546787041308) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705583) (lf 125358016593996) (lf 69823216705583) (lf 69823216705583)) (node (lf 16577798311) (lf 1153025967741452302) (lf 16577798311) (lf 16577798311)) (node (lf 3391789) (lf 1153025970828460092) (lf 3391789) (lf 3391789)))) (node (node (node (lf 598023) (lf 3187075) (lf 598023) (lf 598023)) (node (lf 1400875) (lf 9150503881753393463326) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 76972458491916) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 140747824349206) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600770206283894702214) (lf 1080959577006932014) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524477583) (lf 102266258800686) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832672917) (lf 828747003227209740) (lf 14832672917) (lf 14832672917)) (node (lf 2023639) (lf 140749837647928) (lf 2023639) (lf 2023639))) (node (node (lf 3825475609) (lf 1080977169327194190) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 981902372551442486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 5903633721598635327502) (lf 68725718605853) (lf 68725718605853)) (node (lf 1157564759124410608) (lf 7010555471708161441828) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 720663361889681550) (lf 963882476215304220) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5570601027) (lf 139652339056726) (lf 5570601027) (lf 5570601027)) (node (lf 13282196222757233557544) (lf 7969669061156398088212) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391803) (lf 990896377800818750) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384593) (lf 131950321729543) (lf 1384593) (lf 1384593)) (node (lf 6862972516324592599178) (lf 9371927861033094037534) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062970472097464460) (lf 1130524463755657252) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13577312605488510992464) (lf 828744801116946454) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715087) (lf 139646432886791) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688749) (lf 8855355985369596788782) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 1153009474932572172) (lf 119311441748119) (lf 119311441748119)) (node (lf 136904835801273) (lf 10335535184) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102815008776331) (lf 1117018060839911524) (lf 102815008776331) (lf 102815008776331)) (node (lf 11585104750433446281258) (lf 125356808634426) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 69825364451359) (lf 855768601125699598) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260685) (lf 1153025969352065062) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 1117010363385823260) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 7896134317226884448332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 6493974571253223391252) (lf 909421) (lf 909421)) (node (lf 3178833) (lf 1153042464039993412) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 972886377472131142) (lf 90119)) (node (lf 801734203301724323) (lf 1135026961187029020) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13893181639) (lf 8043744298613848326220) (lf 13893181639) (lf 13893181639)) (node (lf 909387) (lf 720657309608706068) (lf 909387) (lf 909387))) (node (node (lf 7379454317793767374980) (lf 229383) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 9372062969021915398174) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232238784583) (lf 1130524465366270012) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419347177) (lf 855766398881218582) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 792721505079378060) (lf 1080966174076698682) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 97318524526761) (lf 8043708253324154880046) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804116066455) (lf 7010510422517748121612) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 120956614590556) (lf 1024123) (lf 1024123))) (node (node (lf 837756402512576650) (lf 1144046255204073479) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648939) (lf 7896125300132025040954) (lf 103916399648939) (lf 103916399648939)) (node (lf 12913288357382309134366) (lf 6493974567954688507918) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244303) (lf 846773493277622320) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 9150368773764572102686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 9371909873022863589454) (lf 7047094345) (lf 7047094345)) (node (lf 1126030764565676202) (lf 8117414150532183326740) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 42334217805837) (lf 1134993976576671774) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511141) (lf 9371783753541599313964) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434513) (lf 7010402336126691033100) (lf 62127843434513) (lf 62127843434513)) (node (lf 974899) (lf 747685509408800800) (lf 974899) (lf 974899))) (node (node (lf 10182728842672787832836) (lf 16107233392) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959840787) (lf 9298185929530488422446) (lf 3959840787) (lf 3959840787)) (node (lf 14564384969) (lf 8117423153333391573004) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606910172) (lf 828750297735561248) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10478164998020239958036) (lf 95661135872028) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1423171021246398492) (lf 8855419042361449857082) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 107598678076771388835266596) (lf 8117360104038119899150) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 140749300285488) (lf 3211553) (lf 3211553)))) (node (node (node (lf 122887) (lf 3482023) (lf 122887) (lf 122887)) (node (lf 7046897705) (lf 113260301500446) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 9372062999808240975958) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 140747421237268) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723237347941498886) (lf 95666437537838) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189349391) (lf 8855419034664868462636) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134419) (lf 693636815382560780) (lf 14430134419) (lf 14430134419)) (node (lf 8523817079) (lf 846773497304154160) (lf 8523817079) (lf 8523817079))) (node (node (lf 963853893275631750) (lf 1026932871938015239) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103366442500260) (lf 16912449590) (lf 103366442500260) (lf 103366442500260)) (node (lf 121510733439131) (lf 5534689832924518449166) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061709118554302) (lf 8117459193125526880288) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10551960982613777367054) (lf 1026922976333217820) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216607263) (lf 117661569302606) (lf 69823216607263) (lf 69823216607263)) (node (lf 135255904026790) (lf 78071634460686) (lf 135255904026790) (lf 135255904026790)) (node (lf 3457327) (lf 140750105477180) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 8855364983772758523934) (lf 3959775267) (lf 3959775267)) (node (lf 100344827939109294114947084) (lf 1130524462681915412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194319) (lf 720658409120333846) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973581) (lf 442375) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904783) (lf 112161863598126) (lf 105015105904783) (lf 105015105904783)) (node (lf 120960776175764) (lf 990876589812842508) (lf 120960776175764) (lf 120960776175764)) (node (lf 13872496543863466033208) (lf 103364428546108) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393367) (lf 981902372551442439) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 1144031961552699446) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853197) (lf 7010438366023221690382) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 1153024869706203172) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 1135019264605519900) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 139652607492186) (lf 14161633475) (lf 14161633475)) (node (lf 16175145161) (lf 747682210471264276) (lf 16175145161) (lf 16175145161)) (node (lf 3195197) (lf 1153040264614051902) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 118753564754000) (lf 155659)) (node (lf 10773096719422698307588) (lf 1144046255204073500) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14430036163) (lf 9298122895628379537484) (lf 14430036163) (lf 14430036163)) (node (lf 614443) (lf 8560009907512451268628) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 131948911755271) (lf 10403029131) (lf 10403029131)) (node (lf 33538124849165) (lf 8043564137036567134252) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465414) (lf 138001460740158) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1153054011731837160) (lf 891795195900248086) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10134659219) (lf 13691297868) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849681) (lf 8043744282121173909550) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108004270018969750) (lf 7231916387398939181068) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072827) (lf 17181130846) (lf 2072827) (lf 2072827))) (node (node (lf 981886983751221386) (lf 10603446300) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276699) (lf 9298077849736501100602) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248755873) (lf 7305631307199385174030) (lf 17248755873) (lf 17248755873)) (node (lf 3195157) (lf 1153025970023153712) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 10603642910) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 9371927887421373104206) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 8117423157731438084116) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552835723) (lf 837764097616855084) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577741) (lf 119858310889516) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226540187664) (lf 693635715870916620) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 111830139851395718072385586) (lf 855771900465889312) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253525) (lf 16912449541) (lf 1253525) (lf 1253525)) (node (lf 12550824099) (lf 9298276001523035996206) (lf 12550824099) (lf 12550824099)) (node (lf 2040025) (lf 1153029266142167052) (lf 2040025) (lf 2040025)) (node (lf 2089087) (lf 1153022670414479392) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1135002771930857500) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 9371972912422530613306) (lf 16980091053) (lf 16980091053)) (node (lf 130307497435301) (lf 1153022669206519822) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195173) (lf 855785090578890808) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171591) (lf 3424627) (lf 1171591) (lf 1171591)) (node (lf 15637749927) (lf 131951999451166) (lf 15637749927) (lf 15637749927)) (node (lf 14698537163) (lf 9298276025712291807322) (lf 14698537163) (lf 14698537163)) (node (lf 16980484269) (lf 828747003898298390) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124972175) (lf 11677319173) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770711055) (lf 9372062976718496792620) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564352149) (lf 675616915288408076) (lf 14564352149) (lf 14564352149)) (node (lf 8523800631) (lf 990888685380272176) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910037) (lf 1080976069815566412) (lf 1677910037) (lf 1677910037)) (node (lf 103366442385556) (lf 981896874993221686) (lf 103366442385556) (lf 103366442385556)) (node (lf 1126020867820241050) (lf 6493920524759159963662) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304358969585) (lf 87967239110688) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 88521357582479) (lf 14630469660) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551768223) (lf 138552290541646) (lf 140200551768223) (lf 140200551768223)) (node (lf 1908841) (lf 1153042460416114702) (lf 1908841) (lf 1908841)) (node (lf 3260721) (lf 1153042463503122492) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384583) (lf 3359103) (lf 1384583) (lf 1384583)) (node (lf 12550774955) (lf 8855401012569777553438) (lf 12550774955) (lf 12550774955)) (node (lf 130306960629957) (lf 104463940214846) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958063) (lf 8560009908611962896406) (lf 1958063) (lf 1958063))) (node (node (lf 2214731789) (lf 119855693643830) (lf 2214731789) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 125356003328046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775720983) (lf 6936696424625011425292) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956299993) (lf 990896381961666622) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14563877013) (lf 1135024762768031830) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 1144046255204073526) (lf 16711622825) (lf 16711622825)) (node (lf 16980353229) (lf 675618015739559950) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 990882084283973668) (lf 3211529) (lf 3211529))) (node (node (lf 1297054836503805968) (lf 1080977167783411740) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55530505183301) (lf 139653278580836) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803301) (lf 855768601528352788) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260741) (lf 1153049060707205182) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 17180639312) (lf 548883)) (node (lf 125905692565667) (lf 94568603549726) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 9371927886321861476428) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 747678908312502292) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 10603446279) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 9371729710346070769708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405532684431) (lf 138003205570648) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731804336) (lf 8117540252421261557782) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10403111059) (lf 14362386518) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328744) (lf 9371909855430677545006) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1549304248486510664) (lf 1153018271025725452) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2072701) (lf 747685505382268960) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521685) (lf 981871586225405980) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227824150619963546) (lf 9150512904345811009594) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17181671584) (lf 720654012013346830) (lf 17181671584) (lf 17181671584)) (node (lf 3162391) (lf 1153030368069730352) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3391851) (lf 172037) (lf 172037)) (node (lf 2751782949) (lf 1144001175226859550) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 891794096388620308) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046280383705464964) (lf 918828890909671468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 138550008840236) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107586627) (lf 7010429357724455305228) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 87971265757216) (lf 2056403) (lf 2056403))) (node (node (lf 47832447049751) (lf 17046741118) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416606357) (lf 1144016568389681206) (lf 12416606357) (lf 12416606357)) (node (lf 16711884953) (lf 76972122832908) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544365527102) (lf 8117414157129253093408) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 34636831121423) (lf 119852807667740) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576148511) (lf 9372080998813587701818) (lf 34638576148511) (lf 34638576148511)) (node (lf 127558718357668) (lf 855761999895183374) (lf 127558718357668) (lf 127558718357668)) (node (lf 3227943) (lf 140749837156408) (lf 3227943) (lf 3227943)))) (node (node (node (lf 139271) (lf 3424633) (lf 139271) (lf 139271)) (node (lf 12416589993) (lf 7896125284738862252062) (lf 12416589993) (lf 12416589993)) (node (lf 8043708269824413548682) (lf 9372081032898448162936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523751535) (lf 990876590483931158) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198697611) (lf 981880385204600878) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155307) (lf 981880382318624814) (lf 105015240155307) (lf 105015240155307)) (node (lf 14832836805) (lf 720660612170121228) (lf 14832836805) (lf 14832836805)) (node (lf 16712130775) (lf 972878684917268536) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214797333) (lf 1135019265344110668) (lf 2214797333) (lf 2214797333)) (node (lf 31339772698647) (lf 1080977167783411766) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 8117234003248553295886) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 1153042461624074272) (lf 17249050873) (lf 17249050873))) (node (node (lf 105014032031895) (lf 16912449564) (lf 105014032031895) (lf 105014032031895)) (node (lf 1144019321196232862) (lf 131955757547606) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738601) (lf 6936651393026784149524) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277113) (lf 891817185193279550) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384581) (lf 3473791) (lf 1384581) (lf 1384581)) (node (lf 11745452171) (lf 8855419026968287068190) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097464516) (lf 16845586526) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 747680007824130070) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 131950455947318) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 139649654702126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151126) (lf 8117288045344570212364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185305) (lf 990900780008177734) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7969822190145161576596) (lf 1135026961791287386) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550665770) (lf 113262180548666) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909938719) (lf 792718206342397966) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326217) (lf 1153024869840420902) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 981902372551442460) (lf 1335331) (lf 1335331)) (node (lf 13758963909) (lf 138555109113976) (lf 13758963909) (lf 13758963909)) (node (lf 136905372803273) (lf 84672328220692) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391821) (lf 140750642348100) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 140752253075548) (lf 1335429)) (node (lf 15369314469) (lf 95668115193886) (lf 15369314469) (lf 15369314469)) (node (lf 5436416069) (lf 9372081008709192351820) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 7969822183543728963604) (lf 1958059) (lf 1958059))) (node (node (lf 7453250302387237781643) (lf 963857190736281630) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 102266124582956) (lf 97318390292621) (lf 97318390292621)) (node (lf 130855776862350) (lf 5903597691702104670220) (lf 130855776862350) (lf 130855776862350)) (node (lf 958547) (lf 1153042460952985622) (lf 958547) (lf 958547))) (node (node (lf 14161240211) (lf 15301910628) (lf 14161240211) (lf 14161240211)) (node (lf 1080961228892078224) (lf 9298140893534214635566) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1549304248486395928) (lf 8117414146134136815628) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 14020088513050675216444) (lf 8117360113933724549152) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 33537050976269) (lf 94561624227868) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 8412679170193105797178) (lf 33539064438813) (lf 33539064438813)) (node (lf 57731139018789) (lf 6936714440123032567822) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473693) (lf 1153040263674527792) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1220741) (lf 3375473) (lf 1220741) (lf 1220741)) (node (lf 3825541157) (lf 8855274911780210950174) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 9298140915524447191126) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 972858889681436692) (lf 16175177957) (lf 16175177957))) (node (node (lf 43432789811215) (lf 1026915281966759980) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709976289488486540) (lf 9371864818334892130348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 8117234002149041668108) (lf 1728707) (lf 1728707)) (node (lf 8389599349) (lf 140748495470628) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517546408279848181766) (lf 927853682484691020) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685090981) (lf 14630469686) (lf 12685090981) (lf 12685090981)) (node (lf 12765696389844770185298) (lf 8560280119092047478796) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 141304358887615) (lf 8117423164328507850784) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52228882882575) (lf 139646432886812) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216705567) (lf 131955086458956) (lf 69823216705567) (lf 69823216705567)) (node (lf 15637995687) (lf 8117459183229922230286) (lf 15637995687) (lf 15637995687)) (node (lf 3457325) (lf 1153029269363392572) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598033) (lf 3219847) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 9298077834343338311710) (lf 3154485291) (lf 3154485291)) (node (lf 51132727140365) (lf 137999045214222) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735087) (lf 6493974572352735019030) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 1144009971319816199) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155279) (lf 7600896323561772761134) (lf 105015240155279) (lf 105015240155279)) (node (lf 120960776290500) (lf 846761401736724492) (lf 120960776290500) (lf 120960776290500)) (node (lf 2039929) (lf 855787293628678204) (lf 2039929) (lf 2039929))) (node (node (lf 5972959257) (lf 1135020364721520718) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 1026938369496236086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718491165) (lf 6124994650483552600078) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 792723700679311396) (lf 3162371) (lf 3162371))) (node (node (lf 855771900802187414) (lf 981896874993221660) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13356277955) (lf 125358956118106) (lf 13356277955) (lf 13356277955)) (node (lf 16175145189) (lf 8117243013746342936596) (lf 16175145189) (lf 16175145189)) (node (lf 3440955) (lf 104459913527358) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646737) (lf 3624108039) (lf 1646737) (lf 1646737)) (node (lf 1417261) (lf 9150611968144450551838) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1130524464560963632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992432) (lf 1153022669743390742) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456911) (lf 139647037456438) (lf 11879456911) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 9150503890549486485550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415303) (lf 7231862344203410636812) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315186392) (lf 17181130832) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120407194820747) (lf 1135032459349426276) (lf 120407194820747) (lf 120407194820747)) (node (lf 11585104751532957909034) (lf 131953878499386) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 990876589947060238) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293453) (lf 990883183795601446) (lf 3293453) (lf 3293453))) (node (node (lf 11476967587) (lf 1135024762163740700) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 8043708269816829296716) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 6789122476433113088020) (lf 893027) (lf 893027)) (node (lf 3211601) (lf 140750642462788) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 1153040265150922822) (lf 155655)) (node (lf 1351717) (lf 1144034160575987740) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 8412679180088710447180) (lf 14430052551) (lf 14430052551)) (node (lf 909355) (lf 7969714097152671875092) (lf 909355) (lf 909355))) (node (node (lf 1138699) (lf 1105948) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 9372080983420424912926) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 140754334220348) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057856689) (lf 1153025968278323222) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 1080966172666970119) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 9150512897748741242926) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108004270019068102) (lf 747674510265991180) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1040507) (lf 1044956070164627548) (lf 1040507) (lf 1040507))) (node (node (lf 981871590588432522) (lf 1135043454465704056) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103916399648923) (lf 8412634134196832010298) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248788697) (lf 6789122473134578204686) (lf 17248788697) (lf 17248788697)) (node (lf 3260687) (lf 1153024870511509552) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 10846892702916925472774) (lf 9297942726354516951070) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 8855419053356566134862) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 846758100114833428) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 1144001175697211422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 639588118269378572) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 792721505682587680) (lf 811091) (lf 811091))) (node (node (lf 1243006692703223812) (lf 16643981317) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1532083) (lf 9371972905825460846638) (lf 1532083) (lf 1532083)) (node (lf 16711885015) (lf 855760901323079692) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606910140) (lf 7969822190140798730272) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10478164998020239958028) (lf 11677319196) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107373) (lf 9298140900131284402234) (lf 12685107373) (lf 12685107373)) (node (lf 130307766132933) (lf 792711606051405838) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244321) (lf 1153049059767681072) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3539313) (lf 188423) (lf 188423)) (node (lf 11342766245) (lf 117658348077086) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 9372081014206750490710) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 1153049057888632852) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590043142) (lf 95661135872007) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637904994343) (lf 9150566939844758159404) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 5903633720499123699724) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 855780696558911536) (lf 8121147479) (lf 8121147479))) (node (node (lf 963857191877664902) (lf 1026932874287022156) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103366442500244) (lf 17046683702) (lf 103366442500244) (lf 103366442500244)) (node (lf 121510733373595) (lf 693635716005134350) (lf 121510733373595) (lf 121510733373595)) (node (lf 1148555360443678910) (lf 891800693458386976) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88521357615255) (lf 13690830876) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015911243935) (lf 119860592590926) (lf 105015911243935) (lf 105015911243935)) (node (lf 130857454583974) (lf 140747018469390) (lf 130857454583974) (lf 130857454583974)) (node (lf 3178801) (lf 972880879913992252) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 3959775243) (lf 9298086841542593069086) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939107644646129676) (lf 137999045279766) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194287) (lf 7969714098252183502870) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731791) (lf 112159112134710) (lf 2214731791) (lf 2214731791)) (node (lf 105015105872015) (lf 113261375242286) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 84671791349772) (lf 1761367) (lf 1761367)) (node (lf 113643491687329514818043960) (lf 1044938477978583100) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563877015) (lf 1080981567239487574) (lf 14563877015) (lf 14563877015)) (node (lf 1405154423445192728) (lf 1080983764853276726) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 16980353243) (lf 7305586271203111387150) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 8117423166527531106340) (lf 3514795) (lf 3514795))) (node (node (lf 10625473221738958618640) (lf 1144026463994478620) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 945866985711370435) (lf 131956697071716) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 16175145129) (lf 792718206745051156) (lf 16175145129) (lf 16175145129)) (node (lf 3350935) (lf 990896377935134782) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 1044953867785797712) (lf 286731)) (node (lf 11342749859) (lf 1144050653250650140) (lf 11342749859) (lf 11342749859)) (node (lf 14430101703) (lf 9371909871923351961676) (lf 14430101703) (lf 14430101703)) (node (lf 109412288176133264657432618) (lf 1153009475469443092) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476770955) (lf 136348368306204) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723149) (lf 8855220876281263800364) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364581849158054887438) (lf 140754334236734) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9445818464107210014896) (lf 1153030366324899862) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403094675) (lf 13691314252) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 8855401021365870575662) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108003719927611542) (lf 792710505600253964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 140753058873448) (lf 2089211) (lf 2089211))) (node (node (lf 8043618172539877081226) (lf 918821190502694940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 9371864826031473524794) (lf 105015911211163) (lf 105015911211163)) (node (lf 17181671640) (lf 720654011073822734) (lf 17181671640) (lf 17181671640)) (node (lf 3227925) (lf 882802289357127728) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 11745419427) (lf 963857187447685150) (lf 11745419427) (lf 11745419427)) (node (lf 14564270277) (lf 9372026966613175435342) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 855765299369590804) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552868493) (lf 11543085061) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 125355869110316) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226405969936) (lf 5903624713299868942348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056439) (lf 87971265642528) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 16912523388) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 9372080992216517935150) (lf 12550824083) (lf 12550824083)) (node (lf 1777817) (lf 8117459182130410602508) (lf 1777817) (lf 1777817)) (node (lf 14093884496544902529118) (lf 7010609512704666730528) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18144022421519) (lf 1144009971319816220) (lf 18144022421519) (lf 18144022421519)) (node (lf 138551150198956) (lf 9372026955618059157562) (lf 138551150198956) (lf 138551150198956)) (node (lf 129757943210180) (lf 846754801579950094) (lf 129757943210180) (lf 129757943210180)) (node (lf 3227941) (lf 1153025970560024632) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 11879653541) (lf 136350046027806) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 9372063002007264231514) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 846761402407813142) (lf 15906480301) (lf 15906480301))) (node (node (lf 113811198713999) (lf 11678031918) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943850287122169894) (lf 11677384750) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832787653) (lf 8117243009348296425484) (lf 14832787653) (lf 14832787653)) (node (lf 7986667575) (lf 96767358779440) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797335) (lf 1117004866700378188) (lf 2214797335) (lf 2214797335)) (node (lf 31339772796951) (lf 1135019264605519926) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126020867820175514) (lf 6936642382528994508814) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249067257) (lf 1044923081460154400) (lf 17249067257) (lf 17249067257))) (node (node (lf 105014166282391) (lf 15301640220) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015844126878) (lf 139651802185806) (lf 105015844126878) (lf 105015844126878)) (node (lf 66528037642341) (lf 1044913185855619086) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309873) (lf 1044938474623057980) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646727) (lf 3383707) (lf 1646727) (lf 1646727)) (node (lf 11611234443) (lf 9150548917749667250206) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 138001461231678) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 1153009475603660822) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 125353251864630) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 131953073193006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 7010483400919983849484) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299961) (lf 104463940173886) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12416458905) (lf 1026940570734198874) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 1135043453861691446) (lf 16711622809) (lf 16711622809)) (node (lf 16980353229) (lf 8559964868217642598414) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 8117360117232259432486) (lf 3227913) (lf 3227913))) (node (node (lf 10805829785) (lf 1117005965339246620) (lf 10805829785) (lf 10805829785)) (node (lf 11953832472922519257092) (lf 136355548954736) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789388489) (lf 84672328106004) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260743) (lf 972885277557784644) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 990910671586295896) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 8043555122140730982430) (lf 15369281699) (lf 15369281699)) (node (lf 5436416071) (lf 9298239989218691383372) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 7010555462912068419604) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 10604306462) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 11543167020) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130855776895174) (lf 140754334482524) (lf 130855776895174) (lf 130855776895174)) (node (lf 1153054011597586608) (lf 972859989193064470) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12013723795) (lf 14362402902) (lf 12013723795) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 8412697177994545545262) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1549287205854838808) (lf 7010609501709550452748) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 68727329235005) (lf 6789194540624220913696) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537319477261) (lf 1134993975837704220) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224218816401005428890) (lf 9298086856935755857978) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17181638816) (lf 8560009904213916385294) (lf 17181638816) (lf 17181638816)) (node (lf 3211543) (lf 990888681219424304) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 102265185058846) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 8412697199984778100822) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 990873288056635412) (lf 8389501005) (lf 8389501005))) (node (node (lf 918828891447050372) (lf 918828887084204039) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 139649520484396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586579) (lf 7231790286609372577804) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 1044923084815794208) (lf 2056371) (lf 2056371))) (node (node (lf 84022336846697872777953286) (lf 17046683655) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685041829) (lf 13690830902) (lf 12685041829) (lf 12685041829)) (node (lf 1794139) (lf 140746884251660) (lf 1794139) (lf 1794139)) (node (lf 115457101795695841518534718) (lf 846764697184600096) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52229017165839) (lf 125351036895260) (lf 52229017165839) (lf 52229017165839)) (node (lf 69823216705591) (lf 117661435084876) (lf 69823216705591) (lf 69823216705591)) (node (lf 129757741613220) (lf 8117423154432903200782) (lf 129757741613220) (lf 129757741613220)) (node (lf 3260711) (lf 1153049060304551992) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204807) (lf 3449251) (lf 204807) (lf 204807)) (node (lf 15637815465) (lf 8043699237328807100446) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 137999045197836) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 84672462438422) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198828687) (lf 981880385338818606) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510351) (lf 1135002771930923054) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836757) (lf 747682209934393356) (lf 14832836757) (lf 14832836757)) (node (lf 2089207) (lf 990893083426783288) (lf 2089207) (lf 2089207))) (node (node (lf 3825410069) (lf 1144026464598868044) (lf 3825410069) (lf 3825410069)) (node (lf 34638307680279) (lf 1135020364117164086) (lf 34638307680279) (lf 34638307680279)) (node (lf 68725718605901) (lf 666610816484802574) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050865) (lf 1044923081460269088) (lf 17249050865) (lf 17249050865))) (node (node (lf 105014032031887) (lf 17046683676) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650795946142) (lf 136353804124246) (lf 139650795946142) (lf 139650795946142)) (node (lf 66528037642313) (lf 7010438369321756573716) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309881) (lf 8117459209618201296958) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646725) (lf 3506559) (lf 1646725) (lf 1646725)) (node (lf 12550758563) (lf 9150566932148176764958) (lf 12550758563) (lf 12550758563)) (node (lf 990904631520952460) (lf 1130506871300915232) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856716849) (lf 792716004097916950) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 136348368306230) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 8043699246124900122670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038389123694614) (lf 720652912501719052) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956185273) (lf 108861986684998) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102815008776339) (lf 1080989263820882020) (lf 102815008776339) (lf 102815008776339)) (node (lf 11585104751533025091634) (lf 117660227125306) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364451407) (lf 828747003361427470) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 8117423167627042734118) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 1026938369496236060) (lf 2617548835) (lf 2617548835)) (node (lf 15369576645) (lf 139654620758136) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803241) (lf 1044919785878257684) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457357) (lf 8560262135479863541828) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1153049062720471132) (lf 1597573)) (node (lf 15369347237) (lf 7895990176750040891422) (lf 15369347237) (lf 15369347237)) (node (lf 5973286981) (lf 8855401038958056620110) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 7010609506107596963860) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 981871589245796382) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 7896044227642150830124) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071970524325265550) (lf 6124958620587021942796) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958515) (lf 1044917583902130198) (lf 958515) (lf 958515))) (node (node (lf 7748434236364146507923) (lf 16107044869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 9371927869829187059758) (lf 1466419) (lf 1466419)) (node (lf 1777879) (lf 846753702068322316) (lf 1777879) (lf 1777879)) (node (lf 14020088513050138345532) (lf 792721501656055840) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 51129237020685) (lf 837764092583575580) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 8855401027962940342330) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280644) (lf 8117315068041846112270) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490077) (lf 990888681353740336) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1351813) (lf 3408241) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 9297996769550045495326) (lf 7046766629) (lf 7046766629)) (node (lf 6107521091) (lf 9371927891819419615318) (lf 6107521091) (lf 6107521091)) (node (lf 16980517101) (lf 990873288190951444) (lf 16980517101) (lf 16980517101))) (node (node (lf 43433863667727) (lf 1026915279751708679) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 8043708252224643252268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 666609716973174796) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 990883187822133286) (lf 8121131109) (lf 8121131109))) (node (node (lf 118208171532435) (lf 963882479369502796) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685090965) (lf 15301640246) (lf 12685090965) (lf 12685090965)) (node (lf 12765696389844770185290) (lf 1153042460281896972) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1153061709118619886) (lf 855771896439357472) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 52231030431767) (lf 12482723868) (lf 52231030431767) (lf 52231030431767)) (node (lf 34638307647519) (lf 136353133035596) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040648871) (lf 891790797853736974) (lf 16040648871) (lf 16040648871)) (node (lf 3522861) (lf 1153030368875036732) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335897) (lf 3375485) (lf 335897) (lf 335897)) (node (lf 3959791659) (lf 9371864810638310735902) (lf 3959791659) (lf 3959791659)) (node (lf 51132458639373) (lf 78071970119694) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 6789122477532624715798) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842271574581174406) (lf 102263507337270) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458762415) (lf 7896044228741662457902) (lf 131404458762415) (lf 131404458762415)) (node (lf 120960776290452) (lf 855768600991481868) (lf 120960776290452) (lf 120960776290452)) (node (lf 66527500640313) (lf 103364428431420) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5973155865) (lf 1135020364855738446) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 1080981565829988406) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810651) (lf 6493929531958414721038) (lf 1810651) (lf 1810651)) (node (lf 3195139) (lf 8560081973902582349860) (lf 3195139) (lf 3195139))) (node (node (lf 855771900802187406) (lf 1026932871938015260) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13624713411) (lf 131956025983066) (lf 13624713411) (lf 13624713411)) (node (lf 16712016101) (lf 675621314274443284) (lf 16712016101) (lf 16712016101)) (node (lf 3473723) (lf 140750239694910) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384601) (lf 102263507337244) (lf 1384601) (lf 1384601)) (node (lf 26941055131685) (lf 9298185920734395400222) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097415308) (lf 96763667791920) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577312605488510795824) (lf 846759199626461206) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 12483338298) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 9298077843139431333934) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 738667311011233804) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315055288) (lf 990910675612827736) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120409073901723) (lf 1144039658604183652) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559987) (lf 136351925076026) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232641437727) (lf 84671925567502) (lf 52232641437727) (lf 52232641437727)) (node (lf 3326221) (lf 7010609521500759752752) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 1144031961552699420) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 9150512914241415659596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 6936696429023057936404) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 990900775847329862) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286727) (lf 3178841) (lf 990900775981645894) (lf 286727)) (node (lf 55528357404707) (lf 1135032458745249820) (lf 55528357404707) (lf 55528357404707)) (node (lf 118211393151171) (lf 8855401037858544992332) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 8117288049742616723476) (lf 811083) (lf 811083))) (node (node (lf 1006739467) (lf 119855693643804) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 783720896786710572) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784527) (lf 1130524465500487742) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419347121) (lf 882787996645490710) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1543675923) (lf 1116994971095728186) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 9298086850338686091310) (lf 132503030849709) (lf 132503030849709)) (node (lf 972895731106496662) (lf 6936768482219049484300) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007707) (lf 140752253567068) (lf 1007707) (lf 1007707))) (node (node (lf 981886983952621714) (lf 1144052852877934716) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916399583387) (lf 8855355991966666555450) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832836769) (lf 6936696425724523053070) (lf 14832836769) (lf 14832836769)) (node (lf 3326223) (lf 8117423173124600873008) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3375461) (lf 1597579) (lf 1597579)) (node (lf 96218610196643) (lf 9371729702649489375262) (lf 96218610196643) (lf 96218610196643)) (node (lf 13490512069) (lf 9150566958536455831630) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 8560136008302017871892) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000833945388945089052676) (lf 1144001175831429150) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 113261241024556) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418129) (lf 8117206980551277395980) (lf 62127843418129) (lf 62127843418129)) (node (lf 811059) (lf 828750302701617184) (lf 811059) (lf 811059))) (node (node (lf 1243008891927830532) (lf 16643981319) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1466531) (lf 9298239972726016966702) (lf 1466531) (lf 1466531)) (node (lf 14564384921) (lf 1153025967607234572) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606779068) (lf 828750298675085344) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10478164998020038557708) (lf 981880382318559260) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16980091067) (lf 9371927876426256826426) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132901) (lf 1153018271159943182) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277089) (lf 1153024871048380472) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 119857371365406) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 8855464095949909688410) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 720660612841209878) (lf 15906676909) (lf 15906676909))) (node (node (lf 113809185431691) (lf 837765197128482862) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189316623) (lf 9371927868729675431980) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 6936651388628737638412) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 96767358664752) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191810515078) (lf 1080976069681348684) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101167016476820) (lf 927853678659469366) (lf 101167016476820) (lf 101167016476820)) (node (lf 120410684874907) (lf 5903624714399380570126) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304359002361) (lf 8560181050895361425440) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88521357615247) (lf 13825064988) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866543) (lf 131955220676686) (lf 140200551866543) (lf 140200551866543)) (node (lf 135255501095078) (lf 972855591146553358) (lf 135255501095078) (lf 135255501095078)) (node (lf 3211569) (lf 1153040264479834172) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 9371873817837565493278) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 137998776385558) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089199) (lf 8117288050842128351254) (lf 2089199) (lf 2089199))) (node (node (lf 3288473615) (lf 112159246352438) (lf 3288473615) (lf 3288473615)) (node (lf 131403384938639) (lf 117659421818926) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587159) (lf 140747824267276) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543862660726840) (lf 140750106083388) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805780629) (lf 1080981567373705302) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289750265880) (lf 1135026961187029046) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1810637) (lf 7969669057857863204878) (lf 1810637) (lf 1810637)) (node (lf 3383707) (lf 855774095462613028) (lf 3383707) (lf 3383707))) (node (node (lf 10625473221738958618640) (lf 963883575726948380) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1613893) (lf 136354743648356) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 828747003764080660) (lf 16712016073) (lf 16712016073)) (node (lf 3547567) (lf 1153042463637340222) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3293529) (lf 120952588042320) (lf 548875)) (node (lf 125905424130211) (lf 1144052852273938460) (lf 125905424130211) (lf 125905424130211)) (node (lf 7896134315035445444742) (lf 8855419052257054507084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 6494001592850987663380) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 139646432673799) (lf 13624254603) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 9150368781461153497132) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364644900102929465358) (lf 138001997611078) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1085498367919587504) (lf 82469680971798) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 13825515598) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 9150548926545760272430) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 8117360102938608271372) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 738678306127511584) (lf 2056411) (lf 2056411))) (node (node (lf 18143888187405) (lf 927828389891653660) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 7896134307331279798330) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14765719712) (lf 7969714093854136991758) (lf 14765719712) (lf 14765719712)) (node (lf 3277077) (lf 8117450194722365145136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 981871586225602590) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 9298276019115222040654) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 1153025968144105492) (lf 8389501029) (lf 8389501029))) (node (node (lf 774698310208405636) (lf 11543814188) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884133) (lf 131952938975276) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728595) (lf 6051198665889813790732) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 972865490777735200) (lf 2023635) (lf 2023635))) (node (node (lf 47830836387863) (lf 16912539772) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685090995) (lf 12482723894) (lf 12685090995) (lf 12685090995)) (node (lf 16711885001) (lf 891789698342109196) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 846764696245076000) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636831121431) (lf 442396) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564735) (lf 9298276008120105762874) (lf 1564735) (lf 1564735)) (node (lf 129757943210148) (lf 1153024868229808142) (lf 129757943210148) (lf 129757943210148)) (node (lf 3309861) (lf 140749837041720) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 12416524453) (lf 138549069316126) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 9372081016405773746266) (lf 14698504387) (lf 14698504387)) (node (lf 9298240007367613317292) (lf 855768601662570518) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96217938911371) (lf 11677319175) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957880799342247591950) (lf 927837185984872494) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14832787605) (lf 675616916227932172) (lf 14832787605) (lf 14832787605)) (node (lf 17114800375) (lf 140749300777008) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825410071) (lf 1117004866834595916) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930791) (lf 1144026463994478646) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224362949183415074970) (lf 7010429358823966933006) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067249) (lf 972865486751203360) (lf 17249067249) (lf 17249067249))) (node (node (lf 105014166282383) (lf 16107044892) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650796044462) (lf 119861129461846) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227529) (lf 140747018584078) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424567) (lf 140750105591868) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187973) (lf 3408255) (lf 1187973) (lf 1187973)) (node (lf 11745452195) (lf 9298122870339612098590) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 10335576144) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 738672808569372694) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 131950321729590) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 136351119769646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 7305631306099873546252) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456473) (lf 140750240301118) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563942553) (lf 1080983766262743130) (lf 14563942553) (lf 14563942553)) (node (lf 136351858360472) (lf 1144052852273938486) (lf 136351858360472) (lf 136351858360472)) (node (lf 52232909938767) (lf 1153003977508569102) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260681) (lf 792724800190939174) (lf 3260681) (lf 3260681))) (node (node (lf 10805829777) (lf 1135020364117164060) (lf 10805829777) (lf 10805829777)) (node (lf 13758931139) (lf 138554572243056) (lf 13758931139) (lf 13758931139)) (node (lf 132506789388457) (lf 972862191840198676) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342663) (lf 107758448410692) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 140751984640088) (lf 1138821)) (node (lf 11611218085) (lf 9297933719155262193694) (lf 11611218085) (lf 11611218085)) (node (lf 5973286983) (lf 9372026965513663807564) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 792714904586289172) (lf 2056431) (lf 2056431))) (node (node (lf 11476885643) (lf 918821194462494750) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 1135001672419295276) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 113813011087502) (lf 5460875833932270125068) (lf 113813011087502) (lf 113813011087502)) (node (lf 974965) (lf 1153040261929697302) (lf 974965) (lf 974965))) (node (node (lf 14161207443) (lf 14630821978) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 8855419035764380090414) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1549304248486510616) (lf 846753701128798220) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 14020088513050675347548) (lf 6936768493214165762080) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129505521677) (lf 1144001175226662940) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227823600260169882) (lf 9371873833230728282170) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 1153009475066789902) (lf 827491) (lf 827491)) (node (lf 3227927) (lf 140749300170800) (lf 3227927) (lf 3227927)))) (node (node (node (lf 565253) (lf 3539307) (lf 565253) (lf 565253)) (node (lf 3825541159) (lf 7527109338470707314718) (lf 3825541159) (lf 3825541159)) (node (lf 5167996995) (lf 8855419057754612645974) (lf 5167996995) (lf 5167996995)) (node (lf 8389500973) (lf 81370169344020) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828891648401540) (lf 963864887183458348) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 8855355984270085161004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761491) (lf 7305577262904345001996) (lf 1761491) (lf 1761491)) (node (lf 1728691) (lf 140748227035168) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 17046757502) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685041813) (lf 13825065014) (lf 12685041813) (lf 12685041813)) (node (lf 52233044189267) (lf 972854491634925580) (lf 52233044189267) (lf 52233044189267)) (node (lf 141304358953199) (lf 8560136014899087638560) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 52231030448159) (lf 136347495350300) (lf 52231030448159) (lf 52231030448159)) (node (lf 34638576082975) (lf 119860458373196) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040927431) (lf 855762000834707470) (lf 16040927431) (lf 16040927431)) (node (lf 3375405) (lf 855787289602146364) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335879) (lf 3473785) (lf 335879) (lf 335879)) (node (lf 15637881001) (lf 8855355976573503766558) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140421) (lf 1130506869958737932) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584210991) (lf 1044919786012475414) (lf 7584210991) (lf 7584210991))) (node (node (lf 6420178585566483398790) (lf 1026916381478387758) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 1144009971319881774) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564237461) (lf 792718206208180236) (lf 14564237461) (lf 14564237461)) (node (lf 17114783959) (lf 101165405290552) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893717) (lf 963883579015348302) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 1144027563506122806) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398229021) (lf 693636815516778510) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249018097) (lf 140748226543648) (lf 17249018097) (lf 17249018097))) (node (node (lf 105014031999119) (lf 927853678659469340) (lf 105014031999119) (lf 105014031999119)) (node (lf 4765294659) (lf 138552827412566) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642281) (lf 675621313334919188) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 891817186132803646) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253521) (lf 3539327) (lf 1253521) (lf 1253521)) (node (lf 12550758539) (lf 9298140884738121613342) (lf 12550758539) (lf 12550758539)) (node (lf 1062962225558880396) (lf 1130524463487221792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454063665) (lf 1153018271696814102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 138547391594550) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 8412634127599762243630) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 8560009903114404757516) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956054201) (lf 120956614574160) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120407194820755) (lf 1080989262411497479) (lf 120407194820755) (lf 120407194820755)) (node (lf 11585104751533025091626) (lf 119859250413626) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 52232909873183) (lf 846761401870942222) (lf 52232909873183) (lf 52232909873183)) (node (lf 3244301) (lf 855775194974240806) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 1080981565829988380) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 139654889193596) (lf 15369609413) (lf 15369609413)) (node (lf 9150666052578913616040) (lf 140747824332820) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457359) (lf 990899676470018116) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3211615) (lf 140753058463838) (lf 1138823)) (node (lf 8412490009117514285188) (lf 8043564129339985739806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 9150548944137946316878) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 846758099175309332) (lf 2056363) (lf 2056363))) (node (node (lf 24740957888523) (lf 1080950779503951879) (lf 24740957888523) (lf 24740957888523)) (node (lf 95119232770189) (lf 8043618180232095678508) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 6493893502061884063756) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 140747555454998) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 8855464071760653877294) (lf 3959873587) (lf 3959873587)) (node (lf 14564384969) (lf 8560136003903971360780) (lf 14564384969) (lf 14564384969)) (node (lf 114852565098911132447113276) (lf 8560081971703559094304) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569877) (lf 11543085084) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 9150548933142830039098) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280612) (lf 747675609777618958) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490079) (lf 8560280138883256778800) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 9371783745845017919518) (lf 3825606697) (lf 3825606697)) (node (lf 6107521035) (lf 9372026971011221946454) (lf 6107521035) (lf 6107521035)) (node (lf 16175177933) (lf 1153042460818767892) (lf 16175177933) (lf 16175177933))) (node (node (lf 81604190059559036492267526) (lf 1080958476085460999) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 9150512896649229615148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 8559955859918876213260) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 91269800640550) (lf 8389566565) (lf 8389566565))) (node (node (lf 711652314142883974) (lf 981896877879017548) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416491669) (lf 16107044918) (lf 12416491669) (lf 12416491669)) (node (lf 12765696388745191374922) (lf 140746884366348) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445881521099734106302) (lf 1153025968949411872) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 52231030431759) (lf 963872580610506780) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823216672815) (lf 138552156323916) (lf 69823216672815) (lf 69823216672815)) (node (lf 16577519783) (lf 1153030365788028942) (lf 16577519783) (lf 16577519783)) (node (lf 3359023) (lf 990895278289190972) (lf 3359023) (lf 3359023)))) (node (node (node (lf 598041) (lf 3391869) (lf 598041) (lf 598041)) (node (lf 3020251147) (lf 7896134291938117009438) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939109294114947140) (lf 140754333843470) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974511) (lf 6936696430122569564182) (lf 1974511) (lf 1974511))) (node (node (lf 7600842271574514024582) (lf 102258474139655) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105904807) (lf 8855274920576303972398) (lf 105015105904807) (lf 105015105904807)) (node (lf 118761350267028) (lf 84671791235084) (lf 118761350267028) (lf 118761350267028)) (node (lf 13872496543863466164312) (lf 972880883940524092) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893333) (lf 1144027564110495822) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 1117010363385823286) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 6789077437138304417806) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 1153018272636338212) (lf 3227907) (lf 3227907))) (node (node (lf 855771900802154638) (lf 1080976068271767580) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13624729795) (lf 136354072559706) (lf 13624729795) (lf 13624729795)) (node (lf 15638241449) (lf 1153003977911222292) (lf 15638241449) (lf 15638241449)) (node (lf 3506491) (lf 8117540274411494113342) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646745) (lf 229381) (lf 1646745) (lf 1646745)) (node (lf 33538393350187) (lf 9298239963929923944478) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695823) (lf 140754334122032) (lf 1695823) (lf 1695823)) (node (lf 141303419363561) (lf 1153024868766679062) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11879456909) (lf 12483354682) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795094032) (lf 9371864819434403758126) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415255) (lf 1153011673955860492) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531562716496056) (lf 118757591335000) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120409073868947) (lf 1144039658738401380) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559979) (lf 138550948364346) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364418591) (lf 1044919785475604494) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162383) (lf 846773492338098224) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 1080983764853276700) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 9298086866831360507980) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 892971) (lf 7010483405318030360596) (lf 892971) (lf 892971)) (node (lf 3260753) (lf 140750776565830) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p32995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212e42586aa90172134405517790b21dfa8bac84d0f49456e8ba915b187545d62b8857b185145b68b68b7ea2e70ec45b7477590b61dd28b8c16f22df0404041516d876a2d0a8b5c3b507722b528b4c5f30d15459e29586fca2cb1eac3b5497f8bc225fa8b1c6b309b9427e031909f1019457e8af876ca2c3202c8afc84d0ff91dbe031876f1072203428d497f8c2e1a2a3d6c84d0f5925f64be897f010520660b8808283131b242b884b10a76206441287df10ea0ddc3028734830f06240118186a2bb1494284515b8aea30828acc6371559455e12e839d06ed455618391538cca0bc28a8c3770fc215028a7c239041545361f083db09b51f863f087e71035452e38483b52209452638785650e4542ae38590aa900b215440250238972408a835c7090aae41aa8a3c7e70fc142ce30690b30fb942be38483b5215d4516384831f07660dca8a1c40d0b8121ae43587d70e5f1c1439786a306e5450682c885ca27f0a2c684513d81f6036286ad10321a944ee0c98deaa27311042395137885e020a814c4450972158c2a750278e22409c1ca902906560cb487251358f4e44ce84f8062a04f1c44310827504ee409a3e8c84d0fa144c640787d590421f52897c4b109e5445e28e9116a25b1c441e38742a25718fc34551118ca644423b3c7670e5944a6329872c906b20d430651278cc21cf2892c66505d9448e36b873ca1c31c4435b832b065a43842a8485f898a00ba3b1c76310bd42c624f867c8ecf1564383886b10de1d9c3b1885d102642c42fe871ca18b1c1c21c8635218944863b3885d0e31447e1388622a23b1c4413883c70cde1d143588396a237035424c511987ee11ca888c7072206444486a50fba1f6201288bc4b70a11445635b84dca2271c4413883c70cde0e3c3588744a223204439687670d2e217438b510f90da204286ac7070a7a14ec30190d48e671c14399510d8e2209dc0c08394a217196439951098cc21d0a883c1331d0544163658730a2071c0c435886f0ece1d8c42e881322051f4e03187d306d1440e29e853b0bfa1a6c38b51018226061287fc113028d142e25d84bd005d0c5e38883c90e890c4e18b80790625141e28586af0a0d43f632d87050d960efc39750fb90aa21c287cc44d089200ba87bc669081a1b642e450f58882431a879c24b048a16ba819d0330e5920c63b388310c1943c6306885d10da20c23b2c765103143be2ac90eaa1db18d42aa90eb8aea1c14874871710ba1d9c408886b209143a62ba843b0cb21c1434b869b0e5a415429c50e790c2204a872c45121c1438e04c817f21c3113c01750df888e110c0175055a0aa204a86ec02b0309436e35c83e381320f8c08d802ea1b30ea432582b6a1af0b5c18c50d58d421cb2869c6c90af61cb2868c8650feb210c3fa50cf8c5a127c21a80a308c5433633d90cb90be218441e50c9a05620ea863c64d211543164378763102621ac3b3885d0aaa1c5c34d8538a187194c860c7050e5d42fe30985ae9c5f190c2d74d279e7e38bc0c78d26a17b035413883c505e142ee13882f0a173191c84550b7a14a21aa85ac25b05f20b32419c8330c19428e39a90a3059942ce4218834a09f413c39a50b18e0e156429c869b0e3542be18f8372858717fc305867d0586123a856c261063e0dea396c7050e5942ae2b487228fe314e423187f1102142a643587f190da1fc2853c811214b21b442e47c390861f0a851c7c3108621ca850c04f0cd608ba1b3c36700c61f4e3e9909f90721dba84ec04f048e0b5c11740af80720a9c057509b897e152a088c111021e1ae284cc325071d425e33280b7015e18fc04782730c453ca635886b70a093c567948f1504863c7a794c23f04823ca284ac03b02d2020a849c5bd0c4542460fc821ea11f01441ef8441081d42362138472a1171c441358622a11305c42189084a10f19a42208622a0ff099c83f4001801e00041f65085809e09240415083888a188a840c16d03e141fe33582eea0fb01442158082a0f7046c25c8184a0f31c441e850778e1a1b5435c5075855a41ba839c64d056d41c607e81f0a0df00e405747ab90b61eaa836c7030fae1f7c3b3876510ba206429d853d0d3617f438f506b86f21aa429f506984d60af415b8395011603fc05850678e16190c39250658e0a1b2c1e087348bf717ec38f885d0ece1f5c42383730c121aaa2fdc5fb0bfe1aac1b99063909621543ed506189721574822c70f2089417e14a860b08c94176338849ca0b705dc0bd802ea0b321b43eb50578e0a0c7c365837b20821cba82ac76310dd40968128550a0a70eb47dc42958c720a52828c7050772196c1308733209f41041bb504d864a0d22825c1db05b60762148c20505ee0a42824c7050cb210ec39686a10a71411e38283bb073609741bb41c182660702822c44b0a9140d63879034a087087481ec3f70b691f66382903d0ece217481d87d90ec621bc39887330d2e17e438c503b86ea1a7481d504190de40fe43087d8a07b1c143eb886b06ea1a8c398429581460a5281dc3770bfe1c6281cc7051022204c3b3876310ba21bc38b85f90e5940de3bf88590ff140d622584bf0aa140ce306886f1067218441950318d7618d438c502f863e0de2816c70706ed40ae436886aa053153c35b8394a04f153c812c4c5098e00ba811c5650a91408603b807d0635) (ReplayFast.packedGroup 6 0x125a098cfb30dba405a097c12f02621d6c3b050978e064622835c70922a10b0e32e82c2a0d31c1485147f18e0e1fc282bc71120d117ee38185faa093012c8f2503b887241aa0c4c709031140be01c9096a04b1c3c812486d8e0640ea430c5752091216e1da905690b31c3c8df48558326471a16ac71105a9214e0c891a2909b01148be484784a645ba421c705214921063849156907300d48a748378cae42d241ac3b1215920be38291049053022c83d43778e120dda2cec5970b39082e01a820a87db00dc1f640a9806202a2052c0310149029e01880a68273011409c4137808a04da09dc045027504d60228134824b00cc09240bf808602fa061c0430185030602180c0818b010c0624225808e0892111c0470445049e0198126824700cc09148258e1240ba1ffc04907fd0ff602483fc8e631c1439847b990c21ee23f9c8610fe5200e43088288d5721b435547ff90da200a3f5c8390fd51ed641c87b48ef320e43bc47cb90721f2a3c2c8390f091fb641c87fe8fd320e43f6475f909a1d7a3f3c84d0fd11ece42687b28f2f21343cb478d909a1e323dec7e70f791e863f387a08f3f20943cf479d904a1e72415c8431069208e421884090432154429481d90aa20aa3f2c7e5104520063f288008fdf1f943f747e3904220ba3e6c8210f991ebe41087ae8ebb216c3ae47b190b61f8a3adc8590eb51dce42c881c8ee321643d846ab908e1aaa306c8370c19018e3b980628ed71dc403147698ed6018a3b0c76900c500563b080148ebf1d7c00a475d8eba0052827c3b90cb61c14130904ea3d715e41dd83750d521c141bb860b0d46181439a881390de21844098540a2171c1488543738e120dca1bdc70906f50dd6384837486f31c241bc47178e061c5a38fc7030e3d1c76381871ca0631c0c81847358e0a1cd229ec7070a79150638385408a731c1c29c453b8e0e14ea29fc7070a7d167e2cb859e8b43165c2d045a38b2e168a8ecc04b23b140663209018a2e701348b9513d809644f28f4c63f235d46de31f91b6a2ab099c8aa51098e1a4422893c70d224d44b6337912ca2471c3489151e7848a4282057c0ff015d436613590d8a17b19c485e50ff809a43fa869c65921a5426e387909aa1331c4484c5091848a4242117c04f045d103e028840e8e831c343a047438e1a1d0a39ec70d0e791d163868744843f00f410f454d8e1e15322a5c70f0a950e5e38883968aa31c3c2a845498e1e15222a7c70f0a9d408e38790228e4f1c2c39340b5807202d2058c0390161036e02580da81bf012c06f4141809a05020a1c04d0285051e0268146828b01340a240dd8096037206bc04b01ad036602580d8816700e405940b7807202da09fc04d027d0fe601f83f8871f1c441c743918e220e421c9c71107250e5638883948e531c2c39447258e161c92391c70b0e452e963818ba4a0531c3c81451958c7646528cfc641233d33fe143828319fd1d6e3ad801486cf03d41b351e581ae024c8f1c0950c45048603181210f161daa8f0cbef15e20be455951df84ee09d435c91dd8982130c01751db8056008c22951d9812a03628ebc04b009e0bba5d2c7070e122e928ead1d50af6160453751d594ca30862bf8c20a3a717ac37d51d18da6198c2f09142a39f01442835019861e46ba7bccdb9058e3de27b5d0191ed6166c7fb51cd8da6148437e51cb896e137a715cd231c56063c79d51c9889a034404d51c7831e338a299c5330b29471626686b8a387198c8e0c441093146fe25c86b8a37b46f40c98197197946f671e818f1a7146ee6768dff033a3cea8dccdb71fb612147eb51ad803e00840c251698cc645a23ebc7030fad469e8158826a2431afc130886b8772196c408c70310d51cfe01d803f23711c6635f862f0a8f1c0c38c4065925a1c0c01f919512fe01948cf891b115e18bc35f88e10a8e23f412e839d10221cfc49987d7215d1cfe367873e90230c7c8cf88af073a097401f919512361afc3178703075e44822a3c03f232a246c35f862f0cca1c0c8da83991102469c38f885d10da20448d68271064a0e5c36886230d7246ec2a38916a35b1b448d651bb8c461ae421984af0a7d1eee42187baa35b19942f085c305ae46b28dcc52b09c546de01c803f08f90196032801b00e608bc8d851b5807600f482651b38cc6126a38dc7030e3546c62f086d1233146be3318690a35b17848d5c65f0d19429625885710a7521ae38c90a510d51fde42187f6a35315c439651a7807200fc2a9855b08fa242a8d2cea92347063c66d512186e61f5e89087d689ef13dc35c51a18e1209841d88372a33f00e401e830704ce0ae28cec61b0d21212e42a84af1095418e83186aa8f7f21b43df42d585aa0b6c1cb519b8cc61a2a39fc6610e7d466632f85c2a32f149437d51958bd616b28c9c5210a0920b6421882ca32314ac26f477f808621643bf80c0a31f1c3438882db07a5463651a918b87822cba3b6c84d0eda018a8afc4ab22be018a8b2c06322ca082a8c4c6bf0c5e165c1a38345040a0e642cf8719230f20ac42a8862a30b058c0415183900e1e4e42c8792a2df05b48b7484990c22124355518180c61db442687c905fd45d68ba8796a2ff20243c5c85b0f1507ae3d281eaa2fb041c09b50798e1a41e28b9c165027d45ae8b59173165945ee8b68bf68f9f21543e7517990aa)) (q (ReplayFast.packedGroup 6 0x4a949468a8aa74718a438e871707421a5c54486290ca609ac84c83af218221cc41193a30b9619ec17b8aeb274b087432382b6a7474e8c10e8aeaa7474df45754803900620f299ed33d10e121462e6859c908b200c42847bd8f7a21129d0c64508e54e7e15f82bb042209b4017539d904619ea9cdc6af0dfd4e661cf89a4a72f05f48145395a1921cb29c9c44b23f54e461fb84e0a567191c9595311a19219e2847c40f211e4c429c7c143271b045c08a86b8a717022407b906f01624d3406b84410ce24b52009c0130016121406083fd0fde1e1a9c4c26f045a4e1e33582eca70b00a40e59276a70703e40e381f0824b041c092447d8c1e186423b447588fa184c23a538188e211a4311537f865609d41ca47918faa1e429bec6470b5d4dee01880ef0ec14de630a862108f14dde0b680f9226d4d86217863f26c1126e2c28690892f125c24d48db8092011474548c98cce1d12462c8db11920ed446252fd80fa4bf2008c1350022088a9bac66d23814dce35784dca6e319bc1e58742a6df183c30c8478a5ab193496a4e9789de3a5a9b6c677203d4dae0899172a19b18a486653698c26188415b53678c961ca29b2c25708621be42fb536389921ae29b0c5a507f14d7e08c86b8a6bb041c091535b848a08ba3bdc5a90bed016e02f805b00c2082c3d787910ef64d66091800b01494d5602f805b001a00449aa535789fa050a9aac0a525ff4bfc0915353811602c29a8c6d90a114d3e04b8184a69b022407b80d88e5f40ac82c872ea6971c249a5882b0fba21cc397534b8d3e1a9c9a4d0c1268f41041b9534588961542866d0cd0e2d4d0e87c9310a26f00fc89b5341884203cc8af533f897e142299ec8210dc149862b89260a677142c26f5339a30e167299bc2e507a94cd6331849882d305a41a4533381f60b6c8c79048a66301fc040836ea65301e4994532f82c60dba996d1dd0a114cae35886b70a114ca603b836ea64f2084438532585b603ec1885323864a49961ca926507214c861d0931f8c6e1c7298ec26b07254c6e85b871ca633028c0d4531781fa02da98ac16102894c4e07c80dc8f2b1e2c3ca53118cd2188a987c08b03094c361028294a61702440c2530981ee02da983c65b0e694c161d383250e4a18541ca5303872e0cb40a353018d761c6a97fc7790f1d4bf603b8318a5f709c41cb52f98872119297bc6c30e614bd643a92e2a5e7165c85152f18c6a1c72977c11302814bb6099835aa5d7186c1cb52e98d864b1a973c53d0eca21d49718b3ea0d3196c83451438cd21b648a152e5886217da971c3c1105d4b86305837aa5bf0f0c39852dd8786196c39952db8bfe0de296cc26705754b5e13382f0a5ab099c31152d387ce11da958c63525614b46367852b0df54b3e33783c70e894b361c286b8a56b0c7c1d992b4a59743e431152c98f921f441b452c78e2e42dc39852c5873e41b2949c7410e861ac494952c38db21ae2960c441249719a492552a190ba10e495052bf8d9e1d0295ec6370e2d483631a920ca57740e486a52b982be04fa95bc32507294ad640d8765228e21d41bd860520c94ace10e85aea56318dc55b52af864a0e42956c3b317594aae8818730a147197485152a984ee0e4a953c5cb0b854a9610e85b4a5471aac42e52a1a21e14f289ac6a51055079689a81e4a53f0f6c26f529d8fc214f294dd0a7237d4a6631082baa52f0c7c1ba506da0da0dd294ac16502894a4e30d838ea5230e34311528f80f60fe286dc73b0e72436c845528d89724622945c51d251312dc26e5287a14e14f2942c16d06dd4a0e2769006a5030fbc26d527f864a0d1293ec381030d49ee36b87449d2b3a540d68dc6a4f30abc311527782c204fa93ac21d24e7191c2da5271874e1ca2937c25d06ed49b63388622a4d70e041e8526984d60e3a933c3250d71499613883d4a4c71d9443a8730a4c31b0c35d90faa4bf21bc3b18716a4bb18bc35f8716a4b7024c06f525984d6426292bc27524ab09dc2855253811a41ba928c211056d493e0b68082a31311148c4524d8aae14f2925c40d092949262ee91f4a293408c3099148a48f1b54333873ca1f740e429c85fd0c061c5c85b872c89e743ec2795245a05614e4301872ca487172c1fd85c0a483143c36f523f8972136a91ed0b70a8d48ee33585c0a4730f6c20752378a8e45041ba52358cce1b5421484310b8148ce33386d50b921704918c24b0bed48be31790eaa45b12dc26d522b849608ba914d0e70a71489e0f88594a44b190c391456389720fcc2b184daa44709c417a522186be0d0a90fc6430b59487604880d6a437159c2c652198226485e0b1813ea42b15a426e47cd8f9a1daa909c271071d484604880dea41f08741a141318262407a906d0a70e3d482e25c856307ee136a904c1390f261d82903c56707ee481625b851d09b5480e22091198c8a159c88c52018c8a446289ec091227947fe04880d8a3fb110424a51fb897215228fcc66f224547de31a8716a3eb19141fb85aca3e7190c85551f18d7647be31a8555237e429c38b51ed889615842a451e5a2820dda8e3c6490ada1c8a8dfc4b10aaa468e21c8538a313157c2a4517d9b2e06bc6b7516f887614e28abc113027d45463b587cd0601453e25f8548a20b18bc38f50b584c20dea856c66d0e79429607d80dca147096c41544978c32) (ReplayFast.packedGroup 6 0x48f49f352d9860e4b623a5c6cf0e9553d62ba853ca9e7415439a53498bf217fc9a4481984a62062a78c24d054a0c6aa77c2550bed145e27f81428a2713e40a1405f8a26017c28b54ed89a21ae2a75c089269a19c406b54e98ce24872a73c1d123fd53960148142a9c701140a8876ca9c316b410f54df8cc60c62a6ec27305ce478aa6dc48703760312a6cc6630d1e535e3098498a9ab149428352fd84a64bf41b754d3890e12a2a68c24302ba1db2a67c6410d1d52460ae9490a99b03fca54535581f648723e5d35500b51e9e3e587a68403080413c54cb8132025c31154c9864e00baa63c4b70db2147428454c5805a087a9adc1f926b5449e812817f005d1fae3f583ec8e971d2c89352678e22499aa61c327065243e2a60c0fb209152fe21a845e987b432c33e4c238d5e1bf2533cc2314e2299c2b78a78984752fc6118577187952fe2be8573185552f60b381f085e718f485542eb85e6186c17554bb8c861ca2a5cd099296f185439454b590de40fc94b41c183821e8443b9064a943528423954ad8afe52b2a59c3db0d720cac01754b190ca20b42d149b98d9626e2a57c0f923fd52b697181c10f3e21d2a55c0fd2953022c83754a79a4a067471653eb8d6e4faaa52c6bb0d29528e055826d0135402e130885a9b8f371c805848520055286326906f08e9527e3578548a6bb052c9ae549d8cd212629afc63b0b5d046e08d935ea937116c0ce80a7810e029a81ec6452079029e07180a6a9330a7c311549780fa01e40f85495806e106c89954938852020aa48c6dd0a35523e22a84a8a84b06ac0f842bf89ca509215ac2b50c2a0afa99dc02300420064014933aa91b05bca285449a8920492a45c1c727151fae3f58514a91305c41b75175a2ea07a2a43c0fd0161521607e906ea9071b5ca275481838a4bbaa3fc08701c60302a3ed38d028151ee214840ea8f3044c0a15477811203dc058547584a241f2a39c4a90ffa1fe43f3917707da003c06054718216050a453c4b90a95229645388a5010551be3368742a8db00640108082a8d7005c00f80828f230cc435c41278f22049aa34c45d014d519e1ee83f8a8cb0f6ca31c40f28c319a42e1545f823612e40c5545d811a023c31151318a3644c41b4545b8b520fe2090c033024151660e5938aa8af075490e40a9810e116405454558ad21c9a4c7c98f132615d44cb545381ee41baa28c03901fa020aa27c66d0e8951361e5822ea8970eac9b347d58922124c311429789da04da147c28f0bfe0a5a3bdc42f0ef51dae3b587d506c951268bf8514a88f009406b544584ae093c2d747a3896e148426f41e78f46079a429c8531955510e15b82bd01fe02c28c6d18d17022d141d98a50a31b46341da83bb1455510607b808901ad50fe01e8039057945961e5874482d305a41b741f583ea45929acc76d0ed21ddc3c59358a87b03ec16d8318a877192c1d594398ad21ca2a1bc01f00ce02c2a1ac25306dd50ce04480daa8631e6409b52558c4e4952a17c161039a07c2a16c13723061452a15d177017d50a632590aaa84f008c0585425829a04daa11c0f122a150860658498a83f182c29f541d90de506e81f83748f9b1f3417d5419860e0f3a21bc3070d190fa631883e9086e119296dc86510ba208c82c92db0cf1505e32986c32181427e84f8514a82b183c30a82f0a827191c2d6535782ca4d5aa08c55d21351fae3f5880ca81f112c24c540d8a02140c35c47a38f461e2c091540b8f4a07a2a04c10b280f057c0a154058b7616fc37d540381fe41baa00c32b04ea0e3a9ffc5c9245617029fec5b504a216b29fdc64d0579214635e88509ec334747b082851f054fe607f8476a7ef1bb435c53f58c7e03f423c53f381f248729f8c04d009607829f7c17d21c24faa9f6d3e907294fae0be93e9072d438635b90e0a7d3188413a827720494f9e36590c0a7cb197c2f0868aa7c71b649ed53e189be11b426e53df8c7a4f761d38724a7b712dc35c53d98eca21d4869520da37e15549064695a47a1cb2349c6950c1e1a4a9ebd0a70a7d4f5638b90a722dd4f4e0b18144a1c3154422890e0a7a3103436c8504a3531b248d441eb8eda07aa9e7c64705754f362e686dea79715b439453c987ce16729e3d14710ee43029e2c17d26894f0e3bb80a4a78303b417d80a50eea1f1a422c8450dbd4efe194811106914ef6860860506e54eee3708821107d4ee636c85c0a76f176c32f868aa76b07b42938594a247198489153b3a64e43029d8c1ef0b294ebe35784bb0df64eb621783f8a757136c27186af067a1bf29d4c5dd0dfd4e9e2e582f70cf54e8e3a490aaa623095c1b752558ca61b0c2e693112181410e35b937f24aa0e5257ac64d2085216631488590d7e2bd438b41c1878207029cec87310e2488641688210b3e1b84102922090b321649ce839f15b14e863588342a73b18a438e8af58ab2156c57a8ae8a54b4e744394af5a51a2b8a42cc62910b20e6438e85470aa615642ad86bb15d62bd425c8ae315f70fdc32285b50682138257acaf516320fdc322852b0b6a2bde1a084e291ab12e40be854a90b318a49d185530ab2156c95285470d762bdc19288d515ea2bec368885891ab0fdc32285b5007a08549d388d5163214ac26d84bd21be4e829d3c44508e52bde58a928d15ed4a962ad855907422bac57183f70c8a))) (q (q (ReplayFast.packedGroup 6 0x21ae1ce825d0c6e21aa8f2d1e50e35590e1308378ac83189c415563f81f20362b1ec247062950fe310844f08a250fc017563b816a5514047854eac7305f484d56378dae1ae2b1ac3350d7158ce01e803b069154ce0af9532ac631ac43a2562f90ce47dab16c17d2a9158ae2b89263108558a632d90c0ac4f194c314923cac4b077c0ed809101b5447e332911eaa171994a8556238856141ab10c6d70e81587e7a98e3f031e34f2b0ecfcf1b5e06ec73f558d879205f4ac6561b870e188ab0cc5db0d1d585e31f95aaac2b0f2ca2755bfa99656fab09c19b19a558461e39212ac1f199c2e0560d8dae4592b05c03f007a16d2b04c6d70a0945963379164ac0f18fc2af844508f10a4631d868f052216bab02c66507a9580e2ed92b2ac031e343fe55ffa0b257e2afec3811d8d569ead38378a1cb0c9c87255fba9921ae2afcc6090d4e0dca246c49f091957de29286d3267d57d61928396abe7108c3b655f18ce21262976c6cd25d957be2e583e70b5957b61ea9258abd70c94aa455e98da21702af3c3c52a95579635886feabc710d441555e18cba20aa240c4811055577e02780510b911ed631082b88447088c3da8798abbb035424b55db875e2322aecc6550cf5509e03b9426abaf112c2a654bf893e52faaeac451089e532401782110685574e319859caba3437c23955cf8cbe533aae6c4bf0d71572e29f860b06ed572632a95bcab8f19c42258622ab8b022c0c555c3839207c2ae0c67109291ef63de867cab7f046c0c555bd893e19e2401c851100619e2addc7db2b7314fc3039178aa87170caa185c8a54f1f0c41182cd0cf6217e11092a682f740a48c4817b02ee217aa8fc3272a3d56de33386d50b8556d63848815103645e48a3860906f536567aa8d95037639aaa8fc2692a3d56ce3098621057956c6137822d040556be01e8039056956b6013802b030556ae2208478831b00ac0c655a982360632ad3c6a710555696309868ea3331b648cc55a3814618e41494f3380fa01dc1884d1b9c46346c0c78f32ab4318e4415559f84a60c42acec21105793c9e6a381bb1ba1363e73281bb1b1d39f66c38e5f03763cd273cc45b095939760cd819d1e6536b61ee84529b53364473381bb1ea135866c28e7d036a35826c2c1b1035a36b26afcd5f1e4e39740dd8d849abf36a473c81b51abd566e6e88e090376351aaccccf5193606ec662559784d60c941d28394a4b30e9492c559588761502858c6552161564e1388392ab234fa48708394ab1f152c2a686b70c420e52ac6c3970c3618843a286af0aa1562e233846f0c454bee1e392faab131b4c2844cbf8322065465f5587887214faac2d45d0161560ea838184ab03510c04582bcaaff189c2e68851100619eaabec441223555ee07f80b6aaf3183c30c8472aaef192489c54b7a96e0e52abacecb1bca064c75255738cae19eaab8c6d10b8555be10a8202a1bb009c86e556d878a54e2ab5c063100212a28ddc07b00fe07c2715ce2b2376064c0cb8cb2aad30144205802eaacf18642a85565849a553aab1c2ed05d619c48ff5561a042557e08081f0aabb013402581deaab73134618856f1885556635786190a91555e79491730a1955561959505072d554e23a8479007e437aaa8c36f068d553e07d831aaa9b4fa48708396aa9703540ee511b8ce2446aaa4c271078a0e5aaa3c4410c7e470ca2984788c1b10e4306882b228e205c81d5229a35212c42b8922910dd551604580b4aa8710ac2fb525184d24942aa0c82d1046167c141867aaa7f058c0a0553d8b960d7c370553b8b9619eaa9cc271213154de0658496a7db05f49f65535a422037c0498394aa67042c0a053d3a7a605140af8344aa63111431f9290aa5f1814860552d8c5e1afc2cf552b888a1532872c6b7065243942a855298422437aa93c54b0a9a131ca92c451005d548e262844f0a91548622290c6a50f10e42aa928724b905a60b48342aa3f084410150838c7e420aa8ec59f2a37172ca6755198c4e1734416882310a2115c33c51458a8e45048a255178af2156486a55158c8209ac15b5513aa0a4dfaa88c5cd2a1f4cf4a0b550d84ae17da952c6530c4e505c2e692a4aa17099c3208622a0d715e439987310c0a180c350906aaa1310ac2075507897e4622a82c025005206129ddd3bb0cf5540e0128269288554069939416a47b48f4860412f808a04ba898c15d22614a463889290a4bf18a492f54f78c5253da3f5c41d0fd5079e0a981e6a75f13249d7534182b64d028efc71123bd1fc621c87f0a78f1b2c9e354d38842534aa68c42529a1529636194a4838315fc0e0401381d2004a95cc10b25714b162ac92c4a9f70c7ca7d54f98cce53e2a7fc65327cd144e0b28512a9231094a485465884e519214bc151052d02a607480a8a6ef095c9bb52b58af24ad2968c74d25a153c607f94f08a2f059428b54b9874e52e2a51c44729454cee094933a8ef709443bd545b885e516a428c62710a14ede31d93b6a56318a4958484d8296213241ac709106950ae07382ff28561f12a75c0f729d553f63a991c685e71d5417954538112514aa19c0f72865232636a88c8a79719249e55239884e48e24bfc61112fd479e0fc91e6a12300f484853c7876a4f1c85754fb84ba0ed41b954f98daa4ffa6d4c1ad036236a292fd25f27cd532619494c8a9ef) (ReplayFast.packedGroup 6 0xc7c36383b510e21f3cb65886f207e256c179856929761ca430990230a9e59d44568aab155e5b24556454f90fe272c4e796c9139911a64ad801506b3192ca1c4015802a5a84425839f133e0054b50839f0d7621bc3b18871104221cc416895b076a1b1c18f870906b227342cb925d22f2154c25787eb139e153c4e5952f201627144d2830708d1153eb50839f0e120c7c3638871076a256c4108359139a21cc416886f0ec649742a987eb139e190435d859722f212bc31796bb134a099c18382b7040a58642e5952c86b3221444086bb15ea0d644e2952f1395139e134822e802b21bc1da831f002a2f5c2738be1096215c497044e790de40fc4e99675156624bc49688711042256c36386db0972139c35e8be9256649d4323854f07ea172c1af9329288a1b9c84a850f0aba1372273c4b9002a2f5c437903f13a659d4559892f125a21c44108873105a256c1da86c7063e1c242ae96b92a460d645f485970fd645e45f784e706be21bc81f88732b762fa42ae84b90e1e24bc4968bbf2d8a5b040948af12baa542a273c8210f9e1b1c1ad84e72da10d6625c92b32a7a153a00ac86f207e274cb3a8ab310e6208c4ad83b5063e402c1bd8af104b217fc30293a517d21af4437903f13a659d4559919920162bc45f0892b063e1b1c1da88710f9e5b2c4ad887310460dec12c85ff0c0a4e945f496c917de0c1c332826304ca1824416870906b245e41b084b3096a00543d7820b2a394e969d393a5060e2fba8ccc4b710de40fc4e99675156624bc496895b0db614742ae914f09ba548c3098621025204acb6394352ba9153e10e92750c8e2bd41f8920f2a060d2c19494c909b250fc13695810a9d0d6641087cf0d8e0d6437082210b964acc5f4951123322fbab69c3db07f14b8681f90e725c15b4637186e70d7a172c9598be8886f19043328436ad9f12e49a256cd8ca619e2addc70f076a0c7c1bd82592b7511a6133866523ae193415b8217057602b4ad784692d4e143ca8d86deac331994347446d8cbe5862234c64d24a256bc332826723ae0adc15d8217015a02ac23684690d1e172c36f850f2676137c017812b20fa0f929e4c68f08e6172c9e45241a3ea0fdc2e5924109b54b2e33192caa85b0544a1656cb808e01141ae55ef8cf257bc23053a7a5664e9c9d256c9876a505c438882110e620b4363831f0e12165c35e92a52a22495442893cd22f203d41b18361083a12c484f56a789b613741f996a6ad8f0adc15d8211005e50fc045854ead8b137427096c38a520fe2970d2e10a81578e31a95e2ad83165c31896b4ad7f0ed48a5968b0ae215e4537969714c95af61fc84e0aa5f15548fb885d20564164a9756bbad6a5ae62198548ad6f0e7cb50484b873a5a823f5c82110950f661b183d909621faab5ac7090cb60984415484b8b2e1af442596b0ad670ed418f870906f6216c2a487db0c02212ab58c851279a0f9c28784daad5f5abc0d0819919d95abe79d81951a454f3635e93ccaa831af4aa056ad885a1382b53c12b01055a7635e86310b3d507628e858ca3ab19c4b4e506ba3d64104835495b92b641841cc83b52d4250748ea94b52693452c2b8969717ad47561cc96a1283a2f824aec57f1875256e1cc941d2d420ed44ad94b5076a1b1cb53495b8d8e0e64a0e96a10aba12e43878371075a256c28e84dd066e4f8a176c2670cca0c1c176495b876a0c7c2a58375228e21dc860914b0cb24d248ea895b12ba05dca9296ab845a547ab54d14710ee1f7c3b284b10ae21cd4301c6030a815a9e5e5968b17c15a9633282eead431b1c35d90aea83b5a8417983b5063e5072b50c39929f6451c43b914b04ba4f1c32982f32d425a64b51cbdd0ae22f4cb4bc4b72d2d5a861cc825d278e1964329969f85e62f1ab4ec0d505dd5a6e2b288a6ad3315949c9541d87320eaca0e8aaead2f14749e851eda3da2f1aa0ed41d282d5a562ab9586ad27184c2a456918af62f3ab46c25d2d195a2e32c85750e6959fe32c857b0e694d2632d968aa15f0c7c1da93490a8e42bcb3f568f84ce0bbab46c653278d26ae1cd89aa880b1b642028504ad171964583552faa5e0deab44c65f0b895a1e2f186d90cbe10142e056858a1e1652805c65b20154f3e13593ce881712fc38786d92586102c2825683817a16046db568184b60be4ad1567fa69248f2857c85d0c0a416485753b98cd64ee2addc65f2105507e18f87072b6a56eca0f567d822a051a346c6410d1959ee01294f89007173440154f78ca653daaa0c5cd2a8159e63148716a547165c951925cacef101c1f250e5877e58a2205c32721ca102c82d52c3897e4b0ab3ac39b29f559ce12e93c6ace300a40c15243886a19e4921848aacdf4e340a3566da3ee59ae85b90d2acd351dc15c566782c6050a92fc65324bd59561309654accb099c9d2541fa83e0dea422c5cd108a21429eec3a7213218549ee55a18e12097421a95a0a0c7182c303906306f556d61d9831f2b69598e3619128acc3210c82ad0552351597e32991a8acbb532c0c555a78736097431695a6acb74104a0b54878116521ab2cc3af2bfd595e1dd941d218149ee93d8619229d595632e84351061578621d95e0aca703540ef56518c360aeab27c65b2949593631d85acac9718dca525649a8660772a92d5232a4a1522b23c6590b021cb2b22c6410575)) (q (ReplayFast.packedGroup 6 0x97e2589694844b1aec2ad91f710c62084432882d07b22e0436382250dc20d7c19283a50686483c102969d17d50896097967e840f2fc48678655093e52fc55a867907ce172ca0987ae825f1aec38183d917021c4449a89310ce60c941488bc10c6a156c3728ab50742028c38f886510c6219c41687f50f7620843ce8363035214445f585972a5a0fa4ae9820704120f9c1f593e317b2574423185d1179a586485184a117c62bcc8c087610aba12e4b1695a30ee213849338a5104be08942e992b9025e16e473845d39a7655ec7cf45d18ab618d41d0871f10ca1fd405195d108c6219c3ce8935126211fc8af80f303491446051863b0bb614421b1c0a30b960d8c5f5863b0a2316b42d783e7040a417a1b1c0a30ba2174c1b1859b25f24c34232436381460f645c083250ce61c4449a89310d8e0a3c14a860b04b6118c9f180f517b246041b185110dc51b9632f8bc10ab60c94388893712660e94acb864104d6422cac0821121c62f8c9f18bd909625a5417fc7652c5d06a636383630dca056c0ab81a88523197c31f82ff2a523dac55a86370d760e841ec8b810a8e2174887829115e609c431f83250e22421c8418bcd17c64f8c5ec84ad896215bc8b742918c7e0bfc7b58ab50c6e1aec1d083d917024fe42a388650f761c0c388825b095a1a2457d908721062f345f195e10b2e0a445f54afb8ace4de2256c82d0c7e11b43478beb0b964bcc2ce862125a50bfe7b58ab50c6e1aec1d083d91702151c431882110ca20b431f84550ce61c0c388893512621b1ca29865f28ba41bca0180e108da1a3c5f585cb0b2e54b42ce82090dbe1b8420e836300c61db440087c9095a0bfc12d92f30c424f242af8be323822bea17fcaf305fe09c47bf95fd05e14fe632f8ab5074218dc31f871122561a442e593f9061640bca94871f10ca20b42b3847507ce0fdcb3a56a18c7e447a9fcc2550b962ad41d086370c7e1c0c579831101fe54a438f8865105a4bcc31093f90bb60f9cb3ad5d317d554a62a9855908f211145f152f38c7e421c2ed8623179a2fac21992f29ed718fc1ec8b810e2224dc49983a524b2565c1358f6b2cea1a4418383d5039205d42c993810c4654a415e567587b22e0492c95970cca0f540e4951b8ace164a7b5c3d9170259d45e6865f126624dc92c95972a362f8c2ac826b074a18fc38896a107aa07240ba862321be084492893fb0d124e0423392b30b1e2fac7b5856f0a3a2f62b50c307056e5994a67820517d6172c8c3d52d230e4972b3ac3d9170209ac31f8711210d546ea98817d2c094b6e05a9453011e126257dd5e117990f6600a89d515f62fdc1cf86bb126a24c418f86c72cea2ad41ec8bf10c52151c432886310ba208c410905910962094302967f25b619ec37086df084203d41b183610f990f6600a89d515f62fdc35d9675156a19041cf831f2d42219442e882d20b2212c5798267060e0f641ba83af22aa51dc15c821d2a362faab51c55d114d546e18382670cca19048aa947705720814a8d952c87b300544ea8afb17ee1aecb3a8ab5073e5a8442e905910962bcc183866510c62084432882d0c820c7c38486c708aa2bd42b38beb0d1e165c31793c90b9645e422286e10dbe16741ec8be2ad431c64818969f97d62bd45e05675873e18dc2a3885d20b259d2b3fc5cb25661ebaae8c439261b10d45f1906117992bee00a82f317e215a449b893313aa0c7c38486c728762ad41cd825d2cea1f743ed882d0fea1eec41187eb17d6190ca5d930d0b9659fc5e08afb207a0fdc25e82152ba159fe31680a3052a08142da83e725f22f8c83095c917994be62ab92f895ef40f41fb8af6a61b47d4717930d178159d612e839b104959a63328267060e59a417756198ade4832b07c63f0d2104860838120ac0710e4415506b877641aa88fc711223d39760c78e5caaab09d4aaa55c78e1e571a841c70f2105534e07494d2a9b703a4a6d4013882a004a236c63b08d95776364967ea5871c3c9614513822e144a9bbc04b26ed527e3a4949eabab41f4041804b092d436e38890daa73b1af49ce54b380a252caaddc0790bed54f62ed91f4a37b46f47a88e09033a33d2a97c25d1511527e2b087230c1e184ca4f873caa3b0e6c5fb9429156950fe13090b31095507e1d98a26a74b1b54b074609902a206c8bc91470c120de29a4c1331d0946863a789cea3331d243a78beea2971d3c5e951238cce1b549ad85c2a1cb190cb0550b180e600f401d807106de0d2a811c0d520b9256e18f83b306e924ae3a79122915b0ecca0f484b863e46823d7cbeb0b9a2fc22a7c26106e511a631590b0802b1ebc2a78469002a452c1da941705e65a8a3d7c469076a1b1c00a90c10cb2505cb4f46e7a046184c394454f88d200541da86c721821964a0b96992d3d11a623486e70a9e11a43738015076a1b1c860865920c22f2a373d6a110960e7c4cf454f802a1b1c8a583b5218219648728be115e22f2c2b896bf17ae14de20695dc88d30ed400a94170a6e153c373855d08d118068c387168a9f0ed400a94170a6e1b1c86086050dce1ebc234c54f076a1b1c00a90c10c0217e4302914b063e1c2423447af88965aca373c3b50d8e0054860865917965adc4e3454f93965adc5f045378d761af45f7960317d111a61bd87db228e45e443485370e2e4d2200ac01508d2) (q (ReplayFast.packedGroup 6 0x103a8f6d27b16f6559c8f68bf117de1584b91817d2b195c8eaeb8bc70af62f4a8f6cbf12e4616048f68beeaa07191c1099502a3db12fc8f6572397de1584b1c8a4aaacf49ec5f897232acd5c9602680510a195c8e7bf858108962f1aab3d56714955c8695c8508ab9b57342bf857b14c557365358581183956365e9857f1495555e3589556aacf49ec5f88b7b2ace05f49f8891f27dd559e5bd83c502fa248c59f891f15da564487e839910de1d8c9cb8bbb0c6a1c742a988d4a823193489c527ba4f650441e48b7aa8232dec8308a4b24f62f1c2be8bd30dae50441c595cca4f7559cac6855d24f55636ac68a4b0afa452c3a1971f8c323dfaac6d061178d559e5bd817d2b1a1ac435b9566ae3b10f42a0571b89d213b474f5719816202dc320945cae2f0ccc9f1549380a2524ab3bc44107de59daa11c23f284549be1cd926ea49b10e492656e584225b92b8ac39d04ba0ee4b89c65b10215aa636496a8ae231814ad1570f8aaa47dab86c55b20355c2e1cf87d8ae13063c68a52e181ae4874954437b8ae212c4b5492e106f621bc3028734ab2b12c4aca47bd8c56195c17c87bd2b455c1e39c811aae0b1b242bf8734ae071a742a355fb8e1e1144afd51458c6e4512b80c44d01a21272b7fc5770a7959062cb9640ad7f03ec18c55ff8e12151c432885d2bfe574a878c5970c5e43c438c47d78fae0de22fdc6a50d321a7c35385faa68f5afc42e481190225bfc34e9346adff430434b8810adfb0e74a7d56fb876a53fab7cc6290a8d4ef636593bcadef0e7431b825d0fbe219c2ac871f2deb1a741bc56f38b92170c1ef9508ade3094410f56ef865609d41cb56ed86920d141279284add70fc42704603a056443c25885710c0646a2b74c4b10ae21b2487d54f5887653d297ac76525e9498e931853c90bf0e9442f55cd8e1e5732b73c03d00760d1aaa8c073007a00ec0389550adcb0854948d0910b9253042e1485f864a58cc948454fa282153a3c6c6570c521c5c43287c305f220dc42f90cc8ebf1e343af8055024541ce13583a520e55b8e11c82fb0f921eb43b68007041507d602381f4aacf559c3a256e1896215023d0c7a10a8121061ce88412dbf450438c56558b2e595441d95bca7d30e349f45291a522565a3d0c81b0f42070a91bc39f246d56f632a95bca147165c85152d98c824b62b2ac7092ca907de0fb820aadbb0a6ca0156db873e2752948d29124b15b663108472a95f071ca57412f825e2d125b0c01516c15b5e1e08b42aa031b0ca8056d5802a2cd2b68c015166d5b1e1dc96c6ad970ee451256c987822ceaa80d50127995b1e1df8b2ead7f40ac87e56bb8c6e0efc1d0923cab7b1734ade56b981ea03bc14956b7802a2d9a922d10f24895ace00a8b4296ab2e5400a8b54aa33546491450a38c66428a583cb0725822c42b4ec40709295a4e32c865b15b559fe0868182aceb431497153278d86598c99393ccac5f3f940d98dc8abfb1b244fc50af873a42baaf0c0ff26a5574e13095e0aba321cc96e479b8fea1e6a351c39f247a1a8c91b55c78d962d02ad4c6530e65451612e839d2289550e2b991beaa531b2c85754f38d520deaa6fc3af24b1530621582510bed50e69ad82172a854a461c692912b02084487153f98cb215d439653798ae253cc421515d887645723a0c3c90e814cf6361933d2cc54c3632a865716114bce2f58692a5a719b424a526d8ca615fc364872ca44302440c1520f8da61bfa905d4cb2b5147d6080831aa3df0fdc23a51d39b9e06b474f47f18aae1fc28c0c5572451457632c9228a257194c91450878896408a3f8c63901461fc282fc6c922513e7e2ac84ac9eff12e42ae85489ed715bc8f74e718ae247ba57dc75723a524c6361872c8fd709bcae347b38ec61c723d7c39927951dc625b915c8dcb0094014818a84674c9c8d441f5846607d2008c7970f660042318c087017d174e15394cc8ba303eca6094df01b914460a2813f0da64e32252c3a926cd0a4631f868e825f04bc5fb83d917020a445f1856509720e9cb498728852304bc5fb83d917020a445f584658c860e9ca1c43e9816a551413b839486c71a04a2e4291825e2fdc17986c7025e2fdc1ec8b81074e0c949e58bc10c6216643d78291087227542ab87110a7e12c49f18bd885231af440b922110290a3e2aa86bb10ca47da097c12f13a9081e2b991ee8353198c895412f87b22e0438881a905222ad4135864d025e0a3c8438bcc825f06a409787130db61d641ec8b810ab22f8ca839397205205fc1038bd914a2051c0cc819f034204cc6ef8e6d19a20d360959070851f04bc5f886290d761c5c4328823025e2fc432a83d917020a4455a826b035218a41038399274e0a3a148c3a1040d0896138926c840f04bc5f886290d76151c431882103521b1c10386df0a1e0894147cbeb0ace218c410812f17e206a410386bb0d8e1b841af83d917020c9484b81290256219441687130db61d6438187eb2d620d3425c84b717c6050c2ac8e9a844b1c4c36d875924162f8c2ac856715ee3f2a103c5cb23ea1eba0d4cbc1025e2fc435d855b23ee219441187bb0fea18a449a89312ba2081c5e6906117c6089455a83a10146119423183e7094e12940d485cb0f5e19dc2d98205051d06a635d855b23ee219c3ce885d221e218c41086c70dbe1b840d48361213e) (ReplayFast.packedGroup 6 0x46a4475c84f11d523de038807306dd23c6872891a8b37243c869891286ab0bc485082ea803b223442789170b36006400e8355122615c48f8892c911b00ec01f87fe909f00ec01f84b90aba13822a8c4b90aa1166e01d803f0ad223dc270401d86aa006401d803f003a154c2ae856912e226142cd89690fff12dc28e84de8b371b2425885710d5643ec32986bf17da25d44bc401d86aa006401d803f0b3625a400e897921ca25d44c284e117da12e432986ab12e100762cd896906aa006400e898505e625245f689710ca610e49148557111900761aa85990b3625a422a80190d7e00747388970803b00ec00e84b92d891aae21c855524510d5601c803f06aa1aac4a64355803200f401f83550ffe250487285b312ea25442e588f1128e1aec32982330aa6157449f85f521d624f4b4b893884671b0c01d803f09c6166c270850f127a12e436f8233127d1ffe01c803f0d550d5601c803f06aa1aae2b3847486ab1af42cb80190d86260c287851d06aa213c42e93cd0dc6251c1af919f05e622cc4a886330e2e154c46d4355927a0064382902b0ffe434c49c9061127e16f4258912f0e621aac1aa88e4930700ec01f84e30aa615742b4893f12a217d48e5893c92ef01149044975807a00fc4abc63b0b69252625c803b007e252245ec39925e1006600c8932913f0a1c7ad47b38c6a1eca00cc019112200ec01f937122ca1abc44f88bc9293159427048f18c4a18bc314960b12e9006633780190daa00ec01f84e111e2137a00cc881120a06ac00c8017095e1adc25c84b7122e061448985730ab24bec29d88fd0eca0e7c43396f7115e467c48f89438c521c72482c03b007e24b42b484e10e7e23de35b955091e3161439e48db807600fcb7388bf8d6e138245ec03b007e22d635784e0913f161426f489b874e46d2445c1591c3521e636b933e8d0b23b487288f68c8b18bc31b88ba8b7b24f42b8893e8b3700ec01f83158a3a138a173c04f0096188430c82f48193032444d857b113103262bf858112ad0106023804311b639cc6b58041019216f4667889f05ce18fc32290910b7639bc74e83151cea0a1445f88f11d1d0c5607d963c85cf010446d83150c760b9c74780471ce6227c02083150c76424473785bd199e116445a8943050a166c73a86851d390c5674783151d3a23c4445431590f2227c2de8ccf019201040218d6b008e39cc12585a50b4e3a1c7378459116a0a1473a80fb0629222e44f85bd199e22fc4a480a3111521e644f85bd199e011c73988db212216ec7378e9d11e225dc4a4859b10f25b4c743489f8b7a333c02080471ce6236c32686410b763a7444f88791d1e23c44a4489f8082191c32688db2da63a1c74788db008e39cc02086410b763a7432685bd199e23c422c89488b7b01040238e7311b63a3c44f864d056219043238e6f0b763a7447885bd12ed227e02194531ad521e62138e8f08b23a1a3d3c7a703d103260238e73008635ac16c8e750082184c46d8c670b763a74064950b0c7e18ec84893091cde333c14288bd0b7b166c173ce8705c3109cb6940c991b6011c73985bb1d3a010c6b582d91cea5ddc4904041808635ac0238e7311b6010407d8e8f05c20b9417380c91d0616ec74e868f119223c459f89830782227a170c0431ad6010474780f7199e03ec73a8079008e39cc46d822f26b607f42de85bb1cde0ae474e868f050a23c445f4041808635ac0238e7311b6319c02082e10faa07f443c822e91e35afc33b8e7490f3236c0238e730b763a7463380431ad6010417084931d1e091c73a868f0cee2482170c0db012602548494041808635ac0238e7311b6319c17082d905ca0b9ca6e87d51cea3a0c31180d90b763a74bbb868f11b60f7c0208879045a2324478802f13060ed4482977982ea0cb4aa457778cee3a3ab5fc673008e39cc0218d6b05b2091cb5f577595e65dce1dd8ad8aee3132c35c576f8536494a111c6cb063e0dea09ac2230269515e07d9456aedb105c84f576b83c6163abb4c4210952458428a47a78f4e0bea053c45b014d5d9e4d88015137d200e31388028ef3021ca1540a58ef20292bb2c7570d1504860a58120aec703f40b781f0aec30544276909e97ff5d845ff855917f55d862ab855b1851180635f862f0c0152060b09480a8af0b6ca2b575f81fa570e0b695c2aebb03e4840575b82da557abacc0310ed55d5e1569452aeab0ed456c50cb8cf6432cb7c575385aa0eb2ba8c0f929795d3e3ab8bf0ae9b10e45e0574bae762fc2a58c62f0d7e52c492e574982e21bdc1b757478eae04be0978bf4adb72e04b6d8bf6ae8b0e8455a574397020ec45a2574180e601bc18856ff88765bfab9fc16103e11806300859cae7b08dc899573b95e60be455a5739849a087ab9bc0f903e10d9e11f8366a8eb1994a3a5735896e147490a57339d6e065c67347c18f8238340cb8cc08f83064c3e057318c5243aa3e0c19d19f11ee63dc87c0ae5f2ba417c8aaaa9af183ca6b572d8c8e17742d7572b8ea642aa930c74d0e7917d625892608be717cc2fa8082ae53061c0c184b9004a5492803d00f1b9212148034fff9b8a12247ff5727a02640242428dceae4b1b5c25f97249263196449857238cce1b54aef558d887648a2a93d52320b6549aab3c5e12bd151d632083070d214d5e01e9474a4f710a49ab84fd0056))))) (q (q (q (ReplayFast.packedGroup 6 0x477409e850c8cf315ec2c08a688b631bb408d445f896215bc2ac93d4875329145258655148210d424f862b0b622944382857b21a621cc3fb882307521b4445c866b1436230c1619641118229221d4ca4b148218ac24f865514a2434c43988230cf2172c3fa8435149a1d64ade8a490c86487caf783e708be154ca5d88cd0752284c051898a919b28d41ec8a2a8b63292c31588cd10461d243a68a4f149a1aecade8a490b621b5433392cf0e8a28ac51a83af063e48dc4c548cd949618ac43287490e9a293c52686bb0e2e231e2ad898a9187286c51a82610e12292c520862b086a195452883d30af6434c1dc8873191220aa460c62b093e10d432a874d14a21c142bd90d310e621bc36888b90fea1fdc41187630c1e186c23482c32bde0bdc17c882b013a284c34c82bb07520e64b7c8a4e8b63286c5228a4b0c521c4c32a847f0db61aec3ac88c1148e4a34520849f08d219e417c85cb1426191cadb93a524724d6c2d848c18c5212c42b793d5117715644c548b98caa208c3fb849f248522de21a8655091522ce8308a42915f0b241638f749157368c6ce82c51b6922463699196911b38a40c78d209103009c015818a8fbf0e941a1475182c61442322c511265d16de0e992188137022cac1935280eb054409b407384e6034c04d406f8fbe451c3b288690a7e17f438e40658c7617ac2d7403f881e518c2db8498807b005c0269184807727842ac8c108037197c2f1868a8033183c30d82bc802f005c00c88cd11fa00ec47b80650032006c039822f126600f4adb86f5248d00f60378019119a00ee4708905007e00ec01e834b07325b7c425406f802e23f201fc017007a00fc03789010b6601d42ee890680eb005c00c806f118e00fc4809275115600f42da863b12060be432b85b30b96189446e89050d761b1c86693bb0aa60d7c46d406f807e01bc93a891a80df00f401f806f0b6a246a037c06f115d01c64259141206101be322888d120a0e7445b8019003601cc1178891107a01bc038884b228e21a42a386bb110225e2038c8ed0c7623ba037c06500e201bc03980750cae0be433d87510b9656dc4be4891920a40fc3b1884b0a8e1aec47a488d807a00fc48d85dd0b651916482803d007e18942da8644910300f401f85b30b6a18ec48286bb0bba2fb200bc065002e24ca01cc7bb10ca1c7200bc017007600f48268019064a5544039801b045e0e9446688af05f246c448f4017864a554400c803b007a41341d2974100e201bc00b888d01ae07c444388cd1102224448780bd1b0600ec01c8c9f031e352a446c3252aa22234454c74d0e81226e6a58e0f05963852446c3250d9e554223bc62108ed221e367874d215921f6258853e909f3e14689828b1ebd20460c78cd68e4b189cb2a460d8e0e1832032c8b711d622dc0328725123e006403780730632196c3958039007a204445782f9113623f447083cf2ce644fc7ac4811916e0194392801900de01cc18c865b007200f432595af21b20ae41cc88fd04b24f1c4704751807a00fcb0585b30c4a54ea39fc45b1f19019603282f3125916f631e85bc8e4b019449645bd8ea21c922cdc3b9118508ce1cc82b480cb00e401f881108ea00ec01f881109c6143c2cd884f111a16f439f80650ca600f44a686bb04664c9c2e585b3128120462cd8567121516f601c803f08ea16f22cdc87d00ca18a4329884f10221aac2cd96790ab6221a2cdc6bb0d7e25c44b6873f0b36221c2a988b907421c72408c84f111a00ec01f89610aaa5c3c38e86bb073225a4408963290fb2174815888d109e21f487e88e900ca43f4489487d80ca194c00c88d10d56234a435c15d213d0196032886b111a2592435c01900ca236432d88c10d56213c4b748118d6e4642032c065003225d44788811116622a2408c065118225d447886350cb621ac45d890104b60e74408486b80ca25d447888af0d7e21ac48b83a110f9245e35f886b0e32217481590fd11b923c601d803d209a0e6400c891b119a1c6442e902b21fa2382032c03b007a01941d2904c80cb190403288fd007e49d446086350032246c89088cc80cb1c4c01d803d007e0e64b19834b21621adc03286f709bd23ae1df88e091af197cab348c384c25c4a460c91f1182242a408c3b9102122ce46b88c711861afc45948e5873a2042460c567236d22de00c88cc91671b2c85746858ca619ea2cdc03d007e49ca00ec6bf2419006648b801911e2166a00cc01d007e00ec3d18019007a23b434288e9207a465447288ef0ca61aac475459b922e166c48d801d007e465448f459b807a00fc2cd88b312f649cc46048b39166246a2cdc67300321b2c01f801d00761e8c037807304f60c6c49688b721865bec1e0859b11fa42f444848b78c5a0064437903f0ec65bf401e891b11fa40f48da890b07321c742ad888091670064329801d007e00ec3d1803d207a16d432388b711661aac42788b8824301140904917922e24e249fc6d10bc21bea49cc01d003200ec01f87a30e7e464442785530ace15a4357925d12e625ac4a884392452194c49c8980922f007401d803f0f4624fc39f9191109e154c2b384af00321b2c42e8947248a245a4a3c01910ba16f44a38571122d251e887958712c124fe00e803f00761e8c42e902b003223a448988ef127b1b4449cc5e10a561d5c37d49138ca6) (ReplayFast.packedGroup 6 0x3394781819d1be538769f881e103b603e40414675902e206c3fa87bb228e118cad18675125937fe027824b010534460cd81951c11227e1c7832d03090a2e17088d085073d8444f82830516344244fc89f19f9263e4c785790b0227a2676c5710aea279a41fc83f19da3cb40cd8dfe907f38740c8883ea44b0efc4d252239a3a38940c78f34938327041da89b28ee31b4c3b8407589d601d2786cecf1df619dc786460d8736183267dc1bd1cb11bee36996230df52cce01b8035006233ea514d20d16660f0c514521f876a507a906c3b907620edc5195209a88e08ba8f4d46b28da062a31cce55035a35f2306c25d0c7218328f2c325074e52da70ed7091c39460e2ac96e8a20b42441a350f3a62a3a1206ec0df01ba009403c822e996709841dc8376919f113c88248cba96a5bea435c75527bd21161968175072120fe6ff819519651ef612d87bc903b43cc11747cd8aca512a3afc75f21211f261288257068d1f16922885c8ebf176cb26459fad5a1372273c0e70f921f143d691771072003405f400984ce139a003c253049e0ad2002c009000e0014001818f0ebe4f0a253c343064e08ba03ac1510a32460c03a44a3872a4dfc19690d884fb173431386bd0b2e233c46588450caa129c57987050d862074574843b27f215d44399327267a20b4411882b02ba16742cf96cd0d0a107411c827d09461f3240ec4a715e61b0c422856109724a34571896d107e207441096b0894f1d24a4f84a715d121164228af310af1d24923484595ca173435e86c30ca64184574886b15c6251c1f3884510062144abf80f5104e20b4815885723521b840ae976890d7477cb4b8ae6894f166425391c715c5129e25385571349129e57585cd0c4e1af446788cb23ca2bc4b8791870c02219443183eb104620849238af30d86477cb6686850dc24f34253823910d5479657591e50a3a2b9c8ef924715e547962b4858ca3bf10e432991a92a3221ca8eed6c72eaa2b328dbcbbb05f22b8a8dac753244904d640b881b0023451c496400b846a00443c180bf0016003409a40c5890e03128d8c3c9252546ae1dc9306a34f10e42ab8538a33f09341a148d78d520dd2278c6d111ae17841fd86fb0a1e13c28cdc15d0ed524062ac8900852b10e4b87855527ad02cea2e80b2807318d41d0855b00720a528cbc2f92ae51c1e3839602a32b0fc4094802ea32700b48c2c50b07c945f621c922895f71b4c2928afaa2e314ac3a686cf0df945062f592b2a27f022c0c1512f8c724be280cc6410eae406400b919aa24f1c04acf8692a24300c401b84350c56127c230506583da07bc04144f38afe04cc2799064813701dc04d50658afe4192853c5590e3a429c25646458c8e09ac1d29597043a2bd4ac045f382c607343224017802e17ca882c0172bf543e600b9492a1e3005caa650e5802e5ca2871c0172a4d438600b93e8a1bf005cb5350db802e575286cc0172595102e00b840aa19b005cac8505b802e416a858c0172a4942be00b956882f7005c0bd5089802e4fba842c01727d941f600b94c2a0af005ca645043802e449a40cc017103140de00b94b2a04f005c9f55025802e4e7a811c01724ad3e3e00b90429f1b005c8704f5b802e4d0a7acc01726593a2e00b91dc9d0f005c86d4e73802e477a1f1c01707c5211e00b88469ce3005c8134e6f802e43e270dc01721c5385600b90de8a17005c2854e0f802e40926d1c0172109367600b90889a97005c83e4d0b802e415a017c017005d020e00b808298cf1c44387818692d7196c4b5473f98ce1cfc7ca84591f1d1cfe22e873e98cf343c68684571a15308e2aa89ca9823156c2ab8be0930b34841428f6293071984b0244538132114a4c0c6bf220925f6386963692f71abc359966e8a6707b42994979a2fa06e40d98e6c92eb121c0dd84a9206e51fa3afc0330ebd25ce319954091a718dc46949718e0643c21bdc6c906f525be35b955683eb00d40fa496d8c4e56f24b5c6c926f125a638395d292cb0e7ca8e49618c8259a248fc6bf123d22de24f88b6844b1c44112495b87865dca4a8c6192de525362209420921f1af448747df864a1f7a039c44d00e522a636788a8929312ccb8e44c1898259da4a3c56b2aed2506329930c91ab157446a463181c618c2020c045008124e60e393f2926718fc9e4492d8e12569a48fc7032545246e38195e2922f0f0cb4148458d7a2112489c6c32a1d243e3619510921718aca5f4431802e10c412a9170920f071495c4905854a53321fec1bb0296041c27783fd2861240e5278a35073a284a480c39f23c923f636993da91ef4d1c8fb48f5873e256a23dc01707ee12f428590df015611ea478d663234e2142477c4b70a421372476c55b23ed23ae1d394ba8943056c0ac86e2817710d425080bb091d23a674584851d1d23860d981af1ad52376028804b11b73d2c6c984851e8923668fe849729d64dba469c25d073a5bd42a3483787b229320d4c1a923d2095431f86630882585c07f90f5223e0c423f4c2af053a1f523c2c5e5235500ee01d855b0aaa28021fec7850fd2030400783fc852f041c14b4769883600dc07981590ed11ee612d82f9106e1ee4ad148d1896e1b4c8c948cd8e220c949f148c3802e1abc37d8c2304ae493a460c0d50ce20f14911450d802e19c436c840d0b92408cb80822d21f2)) (q (ReplayFast.packedGroup 6 0x3c140c98df4a83f1dec3e552798e1a220420792330c8e56fa14ec29d24f139ae0b28e6aa80f04a4386808b227e062c8c4940728ee507c0ef4299853254ee265950d866e41daa0fc7390d710a66294867305320ab4a0f832f2aae132483b545fa6c611caa0fc299055a0acc2c585290a5a1c34339834707c2555c358832924664fcc0a1903d07e250dc82b945d01161ceca64945e994f14a465350938542562ca0f4ca78e1a56dc9d2953b21250a66294870d0ce60a64ac8950d065e1b549b19274855f193423c42a9831e064c65342998a5219cc15796a311921cecac8829907c248cc10e864724ea0d1c15c826d24610a66294852d0e1a4f7c15182a9053253bcab383050c4640f493985bb2cf636b2ac8c52907c24e921d4cd7f0751517e90f83a8855f14a4a2f860f0c260abc323864d1efe56441c0834711020fe445f55918e8a1ac41a3545fab2222fc45a88c90e1a1cec1c083472c6a532ca2f55918e1a19cc264959111921cec83b94cb2461568ea3c81deab2348e49d25583ab062ac213ec27d15d5462e1dd918aab0f12e48c495232d89560e54a83d915353d062298dad1e81375e6eb8ab0aaff2f2424f8bbcaaef5bac0174ff987663fe2a4cc66f05dd461615894988f6b184c3da4f4189761382791d185005d398e0b294789b1b3d2c6c684891e8137e61518312996b00cc01b803119691f2e10984e12e46142a093c7cb024d35960248d649a1b3fccaa647cb81e23432093cd0d01ea03b467841219b063c546fc87cb0cee33c47918e6301da049c2ea81209e3f2bbc1d88b7c995f00cc01a8031195d1f2e78f87cb1c150636013818caa7f0e2c35c52a394360be45094e579cae06c47844d7fa54635fc78cc6771ca1396e04884989b073c546fc8f191cb633a26aecd5d1b05487e90f953ea9d753ac6c655738c2a5b626bfce9d1afd4fce07b808927e64d32ab4ce6f0c45559e36a866707c21722aabc3e124e648ca6adc0451ab555460da8d569ca33be40d88e50aa9b19cc1d455418c52173499c553f9d5635c40dc8e469bf337e47014e75835e06c47764d5d9aba53740da8e74a83f0ab415982a10b5e519c3114f4d8e1a1ce41be86b89e8f3d1c7a08e631c06507c7a64f478cee3d1a1eec3dd005d4f7e12a94469e8f4f7c20a8f469cb703bc72d4f5d8476090c7ae4df99bf219dc70541279e2a049c701553b87be103aa93c2e107b6423a6adc0470086356aa92c04f048e020aa8ec6af289d5466788821b05c13576a6e8d5c92f325e46dc8f3f035a3a12445c485111514be0b882491b4614bc1b752438096490a989c40920ad487e98981b3035e355a56bd21f15ad5446126825306953436a8880eb01e63432a88cce901de3c62a87ce6f20b90396072950f01de03a464d550f99e2038c6c640e581d603cc0728ca4a9f31d6439c81da9cb73c6478f8e5b08460482a75ce6303763d2aa6ec1ad03623692a66ca35076a2942a64c1d91cd60772a62c24d04a60d1a6c1cd831cb606ec78e43a98752290aa61ca4d0b9a2922865c6290d76432aa5fc5dd05c152de308861d08f14ce638c86bf267152ce8db8aa49baf0be45774d519c06375c0d68d50a927033408152c98d5e5c8cb72850aa4631ac421795df20ae0f6c1f892310b9107ee2d2864e8127012c04981fb0a1539960a98e64824f0554093836885f708fc96482faa8d351a4552849f154d51a633982f9236e127c5725447ae46020a8c3cbbf230e2ee2788c051084e020a735c70d02861ce49c64d65808635923e5ccf701da1f2a09cc10702711f2e7888e6b19ee08e414287cb024150c6101850aa83f106409043e1a472103c1f084e0a7e7459406d53ef808a5d829f6caad05f22baa74ec1b5035a3a726eec1b5035a3772667c1ad199d39960ab814b1cc937660a6815b1bb1352616282c91a914fae0e990fea7d3477457953df9c16048473553d58c7e44e29e6c3b507722b4a9e4c1d3257107d60ae81f4a7870ce435c45f3839a41e42f953bd848657ca9ddc2d9273f091c11752a9a55200ba279c6c909e525be196896e90a746940ca8852a34b46946f453139c9e3aac0d68d789ff30ef456c400b858e002a7f9cd711c8e06ec7594dbf839e4c4a1fec41509060ff2695ca630ae6309267fccff1b7e34f422b8d2a9b7f116422d8ff899ff3fcc69a845d20212616b938487090636fa427c84f19fe26129bcc3ef005d45be31b825b0e0610ec32e93791056205c432916f0d364af29bcc6a50d324f529acc32526b226f213cd4f904f2009c2075359a6b21ac49bc89af076245944d25379935e0ed44ea5359a68e262c1d989aea68f0c944de53439ea6068467c533f873a097431b970306e522b636684b10aaa22b299ecb7f106a2d0a997ce15218d4cb625885730a754c3613393098c8e188a983d0611395239612e88e4a5f74164815831f076a4ef26fdc6372e291fee12e839d278d1fbe25b851f09bd1dd6086930e8003115c20d80ef09521ff43fd87e70eea0004a34477d8d6e136a242c15702b605746fd4413948a29442b88a46812f024404b82f087ff00cc9ac43d78b525314a2d40a988260f5c24280a907fe1fbc3be52cb822654fa951cd731d4a06b4724424b8496080a3f0c3790fc2210a949cdeb1d56063c66e49bb876226ea92bceb1035a35ea927c4210a35490e07d80829ec3) (q (ReplayFast.packedGroup 6 0xc4a440c6730a5609e446486670daa48d42c5800907c24e9491985c90bbe14b43a49447075a040c1e380dc84f309e42958673246a49cc2c2847484f314ac00486732552132c26b84d50b161d2413c85cb0daa5c8c333950d20ee459418b832706264ffc871947b1102329c9188f4193a627444e389c91e822712653c6730626329c7a48edd033206846784ca7994e51a432b873f15c5432e0cc81971a2d329ea34957f0e7e432c5b8839b154909e695487490ce6002429484cb0e1a1b54adb907724ce459496481ff0c9e09e465350cb8e7e432c5df52c989ae39742d952a98a5619cc2c292a925924d9412b9748a6cb0d2c1a2877b117d4b262c29590a5531d2400483ad1beb0f244644cf79bea337a063c0c719ed49ce91c83f72465337e7568ded031e337a6a9c27701b50aa61548d529b0b36147264df5aaea19dc6fa4f239c2a4de47915257a80221149544fbf84ee00ba7a4cf491f7e06546984d0f832a343a921c381075948c6b97873f13b5487e4cf82f913493db61658f6ca3b71c3408d95bf079206128d2c6bb08bd42fe82b83449e3349447374e6ba8ee487a005c353001535960228d649b9b06c46e64e35864e0d1a713d2571ca535fe72b8f19197d347e6bf8ff2997f39240d88ecc99630b5cadb485390aa37c2004c5850011204642991a52c2637823f4c8111bc91f2e66c818f1bcd0ea64c5824d946a0e7c52740c7997e347c0c78e268013002433680c70996135c1269411286e51dc24c907d20ed093606384d7099614ac294852d0e1a19cc12686d520ee32c472e833324e60ea4a7795b68537065c66d424daa76031e004866d018e09340559375088247f405694a1009613241ed905720ed093606380090a5619b4339943728ee125c24c86d50812113405880ff049a4da49f9946103f2142c95996c4849b031c004866d28ee126422680b101fe01e43108613092e14a420488c90daa4184295858b0e1a19cc156824d0b7617dca4c85b51cd638d2126c5290cda126429590bf28ce22fc9948346818f0024063864d2b55031e004824d05361b54339852d0a5214ac3f492d323b648c415a94c10ef64d5c06387caa463095492151db8fd24b4c025866d0e1a19cc8ed82e1117e0d2410b84e10106031c96451db8c8e504ca81930928ca099c40e47e98922476c703429b8daa0a6a14ec21d0f690a6e126852b0a5214b4004866d0e1a19cc14d87e925a60a742049231275a4d9445f8346a4634c2493a826d24624d8a3f4c44d092248cc2ef9243283e1ed214dc009049a14ac294852d0e1a4e9420494610fd24accb6286b7068e4ca46d1424d801214ac294852d0cda19cc24b84990daa5c8c226829b1c0e56cc12693f301065184182935a853714a400488c920c214ac296858b1cd619b424c844d0c26125c20488c90daa1c34339829b27e61ed4a7793df060a16d471ac4c926c63d3471a53f38ef61f2ca60429b8cda1264226861311925c8c36a870d28c20e9483e90770536142c0ec822d07991f4e3e98ff313154a660ca8ce29bb733340c78ddaa4f333c40ce8f489c6b19b43869057079a012c0288e34a3b74b4c24b95b3049a490a71ac49d03b2184c14d48af915e22aa65cccb9032e38d2696c18f032634b2863c0ab015a528284ec341057132c672e82b48fa735fc4c544a782b21f4a1d4c2472a4a0c1425340098a560022158c4b92a464a34b5e429b82360e04b2e429985360aac31140098e1a002426b82990c8e16d436a8e5c853332c414c8009099605aca3884d70e1a19cc294858b0daa48cc72e840f056a4da401393f3113e0ac4a648079015a17dc1d48d0c9e8315bc8f84e5d86725dc268dc73924cd0ac60868d1b0116397413590990e720f241584e5d811604340c594071efe0ce49b44d1b856a33ac7038103042e3dfc041946b1a3646b439c955c9963002426586730a5253bc46490772b6e07fc84e42b1a4ce060a01fc01f0305002614c870d0ce614b4294803f2d460ac432383e119621b54b918667274a177c2e4944700120aec15a826d283d0026323945d015a540c65d91db00124c22658c52905620f8429682990daa5c8c33388c9274a177c2e4808301fe47bca81909c856314a433982b0913f528405842b187c248ca14fc8b50e8900fe294852d05321c3401f808b053e0f8436a9723274a177c08d8083197602b4a81429fab0e14b414c858b007e227ca3c8cb1011614a414f80ad05624da423388b51a3609144a842b18b161c3486392d5030e062cb839624853f0a64296858b007e227c38693531c16022c14f82b11e82188a705d3290695227e045861b0c321cdc39d8f7f27e651e40ef889f030d32c601f82990e1a19cc07f94f105364d4c658958b1c1532c607f9353251a022c2c5852d0e1a1cdc337873b023606140a19624807f14a414c867319620ad46758e071efe1b5446492790716444c85c83c926b648cc86e9535007d381e30992989a37020ca3691ad062e062a675c60f2ca132c629482990e1a19cc36a97230cce32c4323811b299632ec8f795029977142cabb4cb1919253bc91995b7081e091c0169523289a4372656ccb119d6397465681a11c0d32c665881950322066465d4cb19a36064c0cb8cb09cbb067c72e8cf299d733ac72e8dfc9e6f0f240ef4e0b917e0d2267bcf371c16066c67b4df59d6a) (ReplayFast.packedGroup 6 0x34346f880931bc134367118d0d03223ac2711ce311bfa024c7114e319a1a3b8270bce171c8219dc71b4e039f063f3433b8fc09a633c0c75981931be522be7a490cb115d32de76586771e09215665b81971c6109e613c885519a606746f04cb9997249e47014cb99972063c0c98d30843308649be4f1ba72a19f278bc6270c5a2ab278aceb11e0606c47294d519aa23ada772d7331e0d00fe01f90e49d4313542c94dc19b823ff2004c009248d3a760da81b11add35ce76684871ae526164c28fff2e4d360e1d682ad068d35b66b68d831c1935b60c98d6c9b2b03a407a8da68f831f04b0f447788ee36526cbce6d1eae06ec6cb4b678ab6155c5b34e579cae3ad272ec0ed01de3e5a446c88d1e7132c675b8cb11bed377e1e487410e861ac49754cd199a2063c6ef4e5b832a06446604e45a37a39146d481b11bb5391672281b50362064c6a14e45ab320674acd4dc18912370271cc9c51c4f127c4e34d519cb206c47854ca59aa253ac0c78ca4997f32fc7524dcda4ce061a6cec39b073e2aca665d0570691329666581ad19493616323920a9b0706647144d6d833e3ce26a0c2e5242134d60c78d129a3f0cac0174d0f81160e140c14d0d833e024c7544cf199e237da0fec1fd045d341e0c88ee699ef193415086228fd31fa47524cab8882417242ac85504f2065c6554cf19d6e064c7834cdb833a067c66d4ce98c9a0aea658c18f19cd329e7508e770cee3a42481c6771fd522fe6ce855b1b3a155c53b48af99e2068479748ab9a26350433b8d349103386472286771c71214e8088fa10cee40723e9c2a72af51bce75b8d81035a3962297c2e52411132667f89c484f3214c758416b8bd2020a087c8af11563db47c34103abea0eb2049c193033237a2004c2790206024c2c584cb09ae05ac00484c90a52083c46487390a5e043c1938325079a01cc37987d327be0b6c03393132a1d1f4e10780732926511c035905720fa10248c946f38126040c0b582790996232439c852f064a0f34004820f0b1632c495444c984f21354265809302424e4c0c341038126040c13c858511921ce4264452f8e1a1ae2264c66d0e1a4e4c08d844daa0a46b40a1c1851cde396a081c749001219cc0819021062644741d688c905ae56dc37994350b0a4d92081c093252a00240818279041e1614295852d0a52024c2c58673028623241d683cd2926436c12b9364828709e42c58009041e232429692a90126040c1e688c88207002413c820f0b0a040c23a84c902431b54933410384f2162c00486730242232439c866d041e161429585290e1a040c025844d06fa050c3e49748889b4dfc7c784e10d7207ec1c4832d2ad1050e39c866d0e1a0df47a6837f0f920d1c25e85f72dca169c7ad41038a5a14a4336870d0206125c24c90f91bfe4d5c02886130c42112422685df2a4e5b1445f9430824314ac09093290a5e56da090d11d001209e410780930b16161467b88c90e721f4c02581431f1e262c2708d7f1e2a2204090935b28c9050e88e837d028522060938f471b05086e10d88810332343a440cce903423c6a10dcf811e2e065c683409384f2024c10d84d50996043482288c90cda07541e48499089a062a10dc09304f2086c22088808437161413c809304362206336849903aa232210dc2790126418429685290cda162c731870d0c26086c2488f370daa56fa10dc4490c2619b4a9b84970096075404187450d621abcb62944504360d1a049c09304f20024107d4530cda12649ba844d0169050e89183468127162c13c870d0ce614b429587490126135c265947103b253e402580d12ee2415c83e840907c9024e29680930286045c08a9076812716143a4852b0b1609e4386867303b253e402580d1012611d41f78201a0ae4d8a049c0090e92162c13c867303b2012c29685290196020c068852b29f21614049864f0402138428585df041e16ca100c70d26c60fc482b409380121d242c5827903b60f241d681d9009614b429480cb010619cc29594f90b0a19b43868201117e13849fe88810faa024c1a448818ce648ca39bc4410c9211e2100c1d901aa012c264936320fa076406886b90402188a23bce9d1b9a35b21f0d52321b9002e0a7800a853f0bc4a0a847684f3002413c9453053e05aca3883e12a8a52ac045810d251a061479b818a87c30a7c0b584cb28e2002413c94530ce614ac38683e10b16076491a86d520ee39743a483250e6e40f4919947b004e41bca01807925ca347c48194c31dc91cde14f816b28e2002413c94530a56162c0ec874907c213544538d0d2a9a361471381991e810f86a9d829f8ce614ac2c28ca70b0a1d2413c80090e1a0eb4192888107c2490c1c387372b160a7a39bc70d0c1e186439b945e87c322042c285290e9200241f083ad0ce614ac88e86d50cce1724919935b207922062c285290e9200241d682792a8a02dc05a911d00f20094117956684f3161413c852b0ce614a4939847484f32204918874904f204a426a84cb0a56162c36a972324ce4394453829b1e833d044e5429ba5924a6414d8ee0a5933aa475881a119a54aa69d295b704560b9408190f8a533066494c5231aa7622026ceca5b0ab22952440c8810ce614ac2c28ca78cce1b5491a83e1274a17249b293291b39220633386d5246a002433988c90b0a0f8444085c905ae)))) (q (q (ReplayFast.packedGroup 6 0x555eb3592f08e4334fc69c87211a394fc632d950e889f159491f42e788a2113c173802ea11305f49f89088aaa33f1c73f84eb1f9d22e631588b88fc31f8430296608c131c24304554da5f621728acc71922b2151a9d4c3b92cb632ca753c6d127511f2e3e58ea69e8721547a1553b8d7654de2588294aa6b1b3418f9178aa1f155c8be473781aa1cdaa86c22b270d3d4e7a995dc8e6f19c418192d68adb15b439b51038ab2440aa03cd21280e3f2aa7cd14710d2250aa78c5d301fe4f2c9a954eb875a0c9c1088346a44746f43908d119a22488aa74d6291ea741046594d6d9ada3d4c7e54d119a2233d40c88cbca9b3568c0ee54c984ea0cac10154b19f5652c474154c1a51a4d4c058808f0aa1518635b9460a9630d4c7bb400b81ce002a7b7c2c905963dbaa50c6130c321a2aa4cc61728e3187424c546d8ab25982373c5650dcd4c6e314931a9207240c7c54e479d5606f4723546b9bb239947025461a0460e5aa2fd3c3056951365f794b117c9086617082191e215116040807d28894b86ac992e0831b49fc0c690bea88f0cfc15a54459b46518aa1cc6130c321a3a2f0c5e129b15086a108eb2a86f1254a748496a32718fc8c94a29877a28a2a18ceed036635f2a10ce751caa507e0db8e4e8de31bc435c46ed8c2a186c34742998dda058ca3e40b381fe0a6405941af9fd206bc74f4d559bba3552667c50b250200ba654ccf5199e32a2a0acdb71d0606b479e51078782441a79acfc91e6a065c68e5413820e50b29cec5cd273948ee2f386d1080648eaa03c1971e714a3e9479352854b0a94157540388da0b829fec6af09b54d0e9a18195033234f2551caa3032238f27a9cd6d1ea6064471f53f3812259fc656530f8d921b2c4d852ada61e4ab29f4c6e90d714f7e25c84dca73301ecadd52ad967e4ab45404adf845a0bd21dbcadf076d2b5e56b8ad886c70d8ca015395878626929bcc22d05dd07f612481fc947b4de49ca8a3ca5d31aec974539587862b829bcc3bb2d954db630a82ee8dc31af43705369a75a1a3a895c4390aae44aa9b2c65320aa150299cc0a3262704cca568cc703323332796c1971e5939c60be8e70a61f2dec1dd8a4aa5d70ed44d752e5aa6639f21b6c63529490dae1b6836aa59b4b346ce8a9b07422dfa966c9bd133e0e744e952c995b24aa69cc8af0a54f09a40175299821a00fa93cc1752b02084486c4e698d7e1a52409c43b10265a2a721c129025600bc1879250844745b41118b429b27364c0dc8e68975b184c30c869096d32da41ec8ba696d72fb45d683d916d5376e7218d3f031e3d5a6c8cddb1ccd0aa61548d90906f28ac41b8a34a46326f44e88015135d38460978b77167600545ef4d03a4f23aca56fd23107762b7a64ecd03058a0b2464e4d039a06328a6a4cd491c220b1c6a752799be6063c6724fbf823a5bbc7df839698a73a3c0d78fda975f2dec1ec8b3e96db314c5d983d916dd2b265648baf29f62db2939c04b00a2125a185ce6f09310c26184830b01050c3e186830f010548d61da8b3ea46328ec1dc8a2097472e8c58b884b16c9482e1dd8b7e8f671ecc43752098cc6569424a51d383be0e040ec51978c6a166a8c9d36f0d1d0dae1b58082a1d343a438d885d221e40ac430512396f60ee4576477985921de2888c0252ce12b7e1e18ade876f2eb454083b7165133466688e6c85af0b7416b85c89b17121c2418d8a9ef3127c65c4f518c5244426d4cda91ea23a640d68dc8987b18a461e89429b433de416282c91b4135be0de81bf1add432674290c91fd1447612b9488a1cb4774ba193e89fe745dc3184d359a6a386231ccff30c7206c4aa850db8882476286bcd971129432ea2994a903c138de71b8c689b2f3a746cb50c9837606f46dc4e9d9d3a474a83ac6bb24793a6e089930e9b973f9c74d81b91b9539f66b08e7ca0df091c86b488b82a6222a82ec62f267100160758004a06f198ca1040c581d2031280ec62d232d19e62ba8678824b052c0924d4183aa3502687c1191a1d04e60a581389ebb08fc7ae4dd982a637621ebc25107ad404633191fc8be317c410c4fff8c5657ba7fec657254d3a1e1c58e869fef0874a1c4fdd806a5b8a351c3bb0d453e5638890369c6f31cc0db8c6c98c7318c71b8c7699ef33dc6d481b703623a027a8c1b1036a35a267bd62f1ea1240e4818fdc92b75dd44ad83b717012686a2e8cf6933b03c40798f9487570eaca29499b9342267400a899a9fdf3bdc2438d7a9b070e046c14fcd8e224b327e0ccc5033a3742684cc9b033a351a681c2c71a05340668482cb1a013e0eaeb91d90a993e06b519061295d3db63568cf799ee41ba7aac44129413d36809936d1f453d2631082031cdd214e4298881033a22aa696ce43033a34fa551cf351ea2067c704445d88ba403c69c84591fed2156696885495332a8c1ec8a989e8f0ab483a8079043d33b67a38ced13d215ec4f94f4793fa28142b789f0984f309caad42e985d20b8cac54c27984e15d42b88c1e984f309c2bd8c389e83430c86486848bbf177c1704f379c6231cc9c54d29a8ee5044a294cb7996e3bda22ec45d1a52115c699445d88b611747f74eb59eaa3c7433b8f4a9c833a9475a86771d5938de0c98c709c633c0c759819719c9388e4ea8d0d939615c44e443059ea23d2c22d8cf486070c1418180828127) (ReplayFast.packedGroup 6 0xdd2176c39f2b222f745db87b3218507fe0ff839f0ab212c4037837683ff2f74abb8be282f707fc0bd81898e9e491a0bdc1ff02f60bb40c48bf717c20db65eb915b17964f64aca41898cca05ec0c4836d174e2e845cb85591f3e1d9443396db130241545d58bb10c7617acbb2436d96ee2dd42ac915d16e506260c4836d17b25d1c0978559073e2f347cf876510ce5bdc4c08ab5086e2faa1b6c18902f62f8a0c4c39f0d3e15640c48bc306da2ce20c4c39f0ab206242fa8843076a1d94b7b8b41152a1d5ca3a44378bd610da34fc17b178a2f3c708847b2bba21bc3b1903f073e4cfc38c8aab22822f6a23dc3b516750bb61768b7f05da07fc0bd847b165a31146198c4f2afe206c8a3883516dd11ee23d915b17ae1b245e5957f0eca21d48d58af088f7456c61d8b1b0d922d4c8d542ed83fe05ec56482ed08f62e9c5d08b9717625b6c82a447b96ee156423d8b8f15ba15d487590ed22de18bc5c18a9d15ea2e6a23dc5592d2617d4ac68b9285db0bb423d8b0117b11826352869f0d4e182429f4b018ab20e7c5e684ad0eca219cb7b898117ea1aecb0c969f156911ee176817b18610bb61cf82ed247a11ec60f8b010d7609841dc890088f715641cf86c90ae217d48278b0485db0e7c0bd8bc505da2c2c2cd8dfb0c6a18bc5608c0315ea30d2176cae9073e19642bd86c9235621cc13083b910de40fcafc891b0ec637ec38c86c90af60bb45ed4213a07a4904109847a85db0bb457a8aaa95a31cbc5ef4ac9927a07fa54bc39f0ab247740c4436d8aea0c7c1da906c85db413c571417b82f62dfc0bd8bf702f60db45b0817b15a20db45aa916d2bba21bc81f916d2d4615747bf926f05da2a5c6ce801515910bb63108665060e475c87182ed03aa4de2568c17b16fe0f3c0bd8bf706da2d841b688ff179645b4aee857b10e6322456884352d6a1894b518f7f0c4215ec364843508aa46ac436887307323674b609581043a2fa2568d28d177d23fe56a801516550b9e2ad92c682f72b440bd82e72d4615747bf86130c4223fc5c08b7516e2156caab8b72961b15ec3974ad185ce5a8c2ae8f7f251a0db4309862111fe04bc5ba8ad1251a2dc247fc399259a560447f821121c52b4631a969316fa3a245b942e785ce0db45cc8acf967200545ea4929a4ea2ad2173c2e706da04ba176c22d05d905ee332870f0c7e11142af90832a1611e4137925300ce05ea173c2e706da0e7c2ae928d159e19642bd8ad10c6a156ca528fc912520eb4b5590e295a35b545de4acf873e2b3c2ad92f110ba4bec59b4acf97fa00545a3472f926242dc98042e785ce0db43978b1310ef2c3c00a8ad08e5f2f641cf83b9251a32cc8a388770e5e465c604472f8d8658a21b6c75718710b9e397836d05cd1cbe1b6872f073e04bc436c3b91ea50db661c875706da0b9e1cf928d05cd1cbe5e68261073e1b2432d83b92c521cbc437885d207e21b23f0cb09160a0054567436d84c20e7c097865b0b364f1c31a928d16690b9e5798aef15ca2b8c32c857b06d907fe17381ff296a559c5eb87e115e2254640d9147267907fe173895103fe2dd48779077186e2fb45ae8b0d22964dc25aec6bb04c22d741d88900a0ef559c314839f11922f0c1d78bcf17aa2b9c35d95fe92a30b9c4a894b521de2dec3148b7716fa46945b9495185ce2544877907717da2f1c5ee839f20a941de83b90a72acf0f2c46450a7873e1aecb7c885d20b21b14853831f109655a457450a78c520e7c59b90a7167541de314839f1792429c5ef4951a96a0b9a0ffd7230daa15747bf84b921c625440ff9076a96b1b54ac350ef8e9a491a3d9c55b0f6541562ac8f9f0eca219c9804c398aba30be295858c8fb34154abf42e785ce1f625cccc4307b22d8a3ecc7d917b22e645eb4b6196c231025cccb99186e2e7460e8559073e43a25ccc629185e2e648778b8e985f52d41cf8c2f247a30e400a8b58a96b0e7c3298c2f247a2d64a9496730d7e2b04ac98c34a47b15648744c2f873e2d441da86cb24791f665ec8bd7185e2e745ae80150fb22fb2a0dc85d25f62ce2617cb7516720ed436594b485cf0b9c5fb8c2f025d30c65b48c4c96af30c41ec8b56985f5b6c5f88bcd0c521f648538be285cf0b9c5bf941b2acd2d565aa8c2eaacf5acc5f9541b97de1f648ad86c90ca61cb45a9c86f21ce1f865e5957f17c10b9e1738b530eb21f842ae928d16e62dc42bd970c96a71f643f0cb7b0ca61f8443790e716e63e7c5bb47e1a352434c5c847d98da2561a173c7e10eb20b9c3ec8bed17ba2b7e35d91828fb30e7c314865328da2f147448bde85cf0e7cb518f7f02ee188430c87d9075e4774ab382e7038e2b7a3ecc6c90fb215ec91e8bed002a2d4a91ec6290ca6430c91e886f0d3a506aa5ac39f296a430a3f0c6d12b0e0e7cad283b5167615648c1869d0fc156963689587073e56445e2857b0fb1568e2ad9249976e49245ed5593843a5cb2ac8c6c90ab215c495555879efe12e4467c6192bbe233aabfc56f2b2955de1cf86292186166cabac86f0ec62162ab4c85d221e218c38184b10ab256e27ffc1971ffd559e2ae859288f7193423d4e898af65292274c4eb09d23a2246bc8d72b951f5e2ac86a90bfa14f2354c54710ba443c2ac853d0a76182c35487d6aabb19a4ab854e9877253a2aadc76510ce4bc2940c4bb2501)) (q (ReplayFast.packedGroup 6 0x471c5f88ab504be2f02161c03b03fe17aa12fc62d04ba097c2ab8439014619d20ffc03b05e600ec00881ff05850e6e96d8d3883ff05dca1d81ff073615ae324856b2b56514c33491c087372f4c5da8aa90ca60a4e2ab84390c1a0e6c03841ffa8761c2c2b481ff0c92251cad593cb24060a4a0ffc56902ee15c41ec87bd177607fc557855701463c0caa287208f7b194cb30855716691ece13e8aec858700ec008817728761ecc01d801102ee50ec16187530f672fb43298bd50d9259842ab8bbd156255f41cd94e915dd05de830817705e61b7c3d9429387e60eac14947b397da0f645b2469f873659ca304c2f915cd09f613e8aee82ef5a642b48177238e42ac307864b25b61824309911a8c1319ccb9783131f42344c0cb8ecf1e42071ca6b42c38ad230ba149c4972382186ca9341778ea65a6470840118076215c008803b05e62dec01d801116e605dc36f8b8100222dd400887b30aea1954396886f21ce56520bdc62d05f2096c149417796ee2dcc0bd8f7f0c321884219969b02ee4a3425c856917022dd432a90d30af621cc3fb882316e2127c234848f05ee02e48eb826f216105ee5b98b7515b22e049468f7f0866195438290d30af621cc3fb8823079e5b1c6448b710c56127c161882a802300ec42b8010826b18f43aa8722802300ec1798011026a1b7c5b5413585e615a4a258135238e47cc85586130dbe3dfc5f686c3178e18242ba817b27f1182600a8b64826b0bcc3a9813482f71964439886f21ce05ecaca94f50aae301a0bdcc0f1586311c2cb95a0826b2ebc5f64011807615a40bd944b0dbe004485586131efe04d2008c0110dbe15a4a258609026b2d5c09a869e8dbf15a4366c753185d04d61ec865528962da421d8a99026a55fc5b1469f8caa31346218acb087604d4abf46098ea615a4a25969b0dce12e4946954516ae2fd41ec860909ba162c7bc8b4e8c130cdc1a088fb2b62438a2f5c753025d05ee01d85eb0c1215a4a258c2f02f518262b4944b0ea605ee0bd8bc3179e10ec2ba865317aa2aa4b31887310de40fc496417b82f615ec869886f21ce565470845eba2921d4c3e68acf02f63dfc219865321a621cc437903f125a560a2f4c6c30d962d7a0bdd6d1179100462b482f300222fc4576817b03ff0e641cd9367155d05ee5e3886d17a500464a0817b29fa4a340ff8569179a2f645f1843b2afe512c40b881b00222ad20ffc94103fe2ba457287d915cd07fe9e583990bd105ee2b4817b03fe18242f5869f16122c4c57f8b1d093e12c42b787f128962a4a34fc5691782512c299460987320e6ca5d9367154a2a9c5588a890e4a2ab22f5c9410bd22b8c572843515d2460457345e9a752309c82841ff82f607fc0974533979a2ad424f87bc83ff3dfc21986e7073225042b4944b0a663dfc219894103fe2bbc1ec8ae521a621cc437903f125a2a1a0ffd3a910da07fc3168abe8a672b9c9d481ff0c5630220ffc26107724d2a0bdc5690e161d4c29591b50e4e4eac9d784dd066e1b44a7640718d32182201dc03b16fe07fcab3803b02f607fc83080710a65178683782552b6d14ce5eb8af117c22efc4a8825e84df09bc9bc437b9a7a3f2c0cd8e3e8457198cb8c947728e107fe0bd803b03fd088e82d8e0e83ff41840ff8b6d06f6088c5eb41ff83fe19c4830923b0da2577c11590650ce2035488d94d70c3a56fc299422b845617a4ab845338c3a19c4abe80d503b250249c6938f1cde599c03b94eb2b0a20420ffc1ff16da23fc8058b4286f70dec62541ff83fe159c295858f03da07bc33486d1238247f41e781cb038e100c2048e1d0bd2511437f437bad6e313a0ffd06103fd08067fe887283ff2fdc5eb8af117c22efc1dc855712d500ee0bd81ff031201c401d8b71110e2df435d906116ee54dc5ba403b910e41840389567007501c6336870d26ea159c4a6927301a23d541f786d51192073c100858e80770e7c01d8bd516722b9c0388bb4807700ec35d839f06f618d42ad871f10ba443c82c825f15d2212c59d437b8d8a1aec1cf8bbb166a2edcb7c831f2ad100ee5f6803b0c520e7c3818bbd15de2d045ef825f04c2195c1d88439102e17ec41541ff86f605ec0ff8017025d0dee0bd81ff06f6005c830869f16e9005e3ab8533002d0dee0bd81ff20c20dec2998acf1c2215642fa9591076a2d02299c0d529ae49cc3ab85330bc245a41844017a4e614cc29590192762005c893437ba3ba0f3c1cf86cd0bd60dec901887704c2196c2cd93c70c5e2d6a2f5d0610bd51b3693987570a66406482945eb879e0e7c2f58a971c2117ae93987570a6640641d68fcf1f7215c49e6437b873e2b9c2cd863517690bb635d86de83ff0bb40ff8b8086eb0c0c8ea41ff85da5b6c0bd8bd920c207fcabe8bc106ea2f8a0ffcaf320c209845a286cd076207fa176c17b05da2dec8308b3f063e0ed45ee837b17a50dde089818a85db05ec1768b7520c2194c1bb886f0ec62ddc2ac86ab24ba2dc49018b7886ef194c2f542eda0c2194c176839f283618a41cf859b0e3a21642ac855b2afa300a176c6c906ee51b4abe847b05d91ece36186c9173d1a7e5bb8adf16f917ae8d48b76886f14ac90d4377873e0ddc5768bdd22465aa46594377873e18a4329859b28da2ba21bac5590962556cb4a42ed873e0bb45f18bc10ab212c414a806f0d3a) (q (ReplayFast.packedGroup 6 0x52e2168c7530bd221ac19283a727960e541c882590c3618841d78499017205ec32d962910e61f0c16882cf013f5cbc17c809e859f2f4c1678bdc8ad70e9c2f594548ac30e9c9e583250e2209ac32595971a1605d410892731eb513168db8ab68737072c24c430d84f20e0471542cfaa1e2eea100c56102fa575a0bdcaf315da2b9c574912b15c5027e55a8aa92a1e2a9201cc03b1bea005e01d8039013e05ec939863d0586080400b908917ee2f5c5598bbf17c2028c2b884b11a4a469c1cd88170eca42f4ab687bb10ea0bdc1cc97112351005e00b8bf70bd20f141d792730c7a2f5c578865b20c22f842b884b10e6a21bc87391a7177e08062b3954682f700ec01c809f059e0c340bd831323c2080484484c517ed08063ac830d02f647841898fa317ee05ec8f08bd715e215c41008be10d5e4f12186c7590e410b3e01d8039013e0c34306817b23c20c4c1679089098b2f5c1cd8be10ae23e22167c6d10c1a05ec83082cf098a2c4458d8b2722562bf2262c17b23c20802167c669059d080632d83af24ce19a4aef8bd717de2acc364862d04b613145f0857104021cd2262cab317de0ebc192871102fa112c9cb84c50ad643845df92db0732472431187b90446193c110956e861b027c5fb42cfa382073c18642c38cc6514c8e192da813f00e401d809f059e1a64383871f24e618f43ec82c28e0f00ec01c877f02f61f64383477f80761c8692c959703920db62ca836d0b251c7e06a88c1223646cc2dd94a08d330b3c097436d874a1354826927f042e5222167c0390d32005c01c803b059e00e401d860d06da1c1e46a877e8d33027c01c801700760b3c390870317e22bcc55a86290cae0e8412d906117c6156438387bd0f6e1eec432871f0d3220c4901974c8f7b5a043de470784b6195c3148beb0b2e260443287070f7b10dc5e047218c1a00ea04fc03b007249cc04f822daef2230488d822d1cdd027e01d8039013e1c843ac92730c7a1ef43ecc5590fb22bbc2fa8ae68fb317a432d87d917aa2aa459c86bb2d751f662ac85710bea1d9c3e2c3a115611ef63ac82c3a4e618f42f482c320c22ba2161c65b20c20b0c59d8aab17be0efc31b90748e4300ec01c87570c1a1c840bdc3c501aa42f40bd88c08e431d5c01c803b0e420db61b6865b0ca62bb21b6c36d17a62abc364857107421d9a1b6c5590c520db4437876324ba1c741d08aa9155a1aac9018aa486db597c1b647218eae1c843bfc2c316762ba45ee83bf21fa53dc43786bf0ec62f6c901881a8e4305f49cb90892bae4ac41d7855324e615ac1cc871d10ba40ac39086c90a67430c299460da4b20f14306409f8072027c097465d8ab24f5c33a463d8cc61c4413583a52b2e190487a9278813f00ec3ab809f059f0f1406a90bd118249640bdd021048e47d4a6c409f8eae00ec0d5860d0c7a0ebc8448be317e215643ab974b15e618a423f8657156a0e8412d931f187a21943dd87c310465a040bd96b9203a027c2e584232aba12a411087f90efe0b3a31ec75717e21d5cba5866920c22f8c57985590c521b4455a83a104b64c7c7fe88648c1b19a436895df24b2565c87a817502f2075431e85c92a3e183231ec3a504d64d6ca6b94428bd31b242f4460d881200ba299cb3f21fa2bb21b6cb3921fa2b9a01cc03b1bea00e2161c3a1155500e61618bf700720b0c1b6439b95e20efc5a143778d7659e2161c039007618343ec803a807300ec1cd803b058600e45f140658c7e11e201cc32502fa4e5cacb8bcd2c5a2f045798ab50f7a04bc21a85330cba096c5f8803912e208140328bea858700ec161837711aa2f1432c8455179e15ec869886f0ec61f1455583a10c7a1c6492447c5a4b20e94322959703921fc21bbc03b058623545e287c506ee206e5db8aab0ab64c821bbc03b11aa0dda3e2d259074a1914acb83af03921f1443787632d221fc67e78f57033249745ed47bd87320e843de47c58cb2434c3e290c08f9b0c1c332960e85870b0c3e6836d17ed1f36161803b0f9a1f662ac8bcd17b23e7c3b2886724ba2fac322932115691f36161803b0c1b15643e687d9154e2f0c1d0860c8fb3156421d923d0cb20e849148aa88f9b156492c83af078a1f342ba910322151f365e1896b15c90b0e01d82c307350c3629587cc858700ec161830c8f9b159c2c7430d864a2f8c49b817d272e58b4842959717822bcc09783990a665d3a161c03b064a0c3416147c58d962d6233ad31f26024bc455c42c385861c8433a839907422aac3dec8b121091c8646a8bce8ceb19642bd867511aa18f233ad0d310de1d8c38c88d51556568c98f463d9556592c5ef430d80764964acb81c902fa49641d78645074a24645e78bc517b61b242bd86590c5e1afc34a92c70aa6156c0d08199033e2edc7048cf5025602b42c785290a56020c3ac830d042e5452306d31f09621b242b887c486db14d41b6456b82fa3e34842439b91aa2f821bbc85d2056434c5e742c391aa2f1212fc85d205653fc59c403b8076215c0bbc177170205dc5ba825f007600440bb943b238e2dc454d80a32d3215a48558b770c1e15c42ab839a84bf05dc5ba8177170200eca1d803b0eaa05dc00896990ad62dec5bb912b16e107feb2983772a9505de01d8857007607fc0bb87550c7a4f94097417783fe2f640ff803b00220b0c4b281772852) (ReplayFast.packedGroup 6 0x21b468b8cd7184a08c412985790afe32d448c812712c6427a342d0230e561adc2a986851a721cac93584130fe11a16a308f8f075e0e6498d8c7482e72d4437a81730d092d46395818707a22d448c58cc096a31cac1d48d188d0b194c35b90230d0a2d4493f8399145a250c62185790afe21745ac902b27cd2d463958b511a730e3c1cc8d19882628b25a8c72b24d649fa342c5cb0c521caca308f8f075e0f541cc8a2d1286219442e882320561a1463a94ff05ee30945a8949302d5345e67094609693250c42e902b2252417c3658b4905fe2d62516c943198e2174815912920be1b2c5164d1594ee29bca878a5a9a17342c6c781b50362359a685ce951e9d34262ca874d17e131866308d109a0f21bc3b1925d139933e6b7d89bc99df27242bd89c699c318e4a1e8d7f1c81336e1cf8b7a98af0f4462b4cd7984a340a12fd0ff073249ac12f8bd7168615fc883425f998e250c621857f04bd335619293f724fd331e4a1885d205649b49718b3898eb194ca7f8c7521811fc668895e10fe12d3eb6b8b4e984316046104cc19cd64a4a304c609155132ce75481b11c99326e3ac8594992f4c0452c4c89a842391c73a941e98eb1b245164c61836e06fc5d54c57902251dc6234c4d8d8657f25d5cbab1b0d2d462c0857f16a1312e36186c914d9311e6238c4b036e06fc6b84c4ba8623aca623cc471d5606d46bc4c47a8623cf2621c57f07822ce261ec98b078226ba61dc5810afe279a61bc85d20b223d45a24b4f969e349261ac6530cb227aa155c2ab2af530c61ea8102984b51dc31c8145284e051a0f4c14d03d110ae21591cc8f0b4e7c3c24ab9a73e2ae22f0c0790bc115ae2b8856a92eb116c4ba4ac98ace47ba514d67d27a51a860d58a288a73023c564426f8cd609ba17fc555218a44a434b84390d420bfc29c4c1f9eda02c2251c711094525d60778974983b105c9f748e58c6e2392000c19d0001300ea1a834297fb00244e741e9835a07a25fad54508a64612394c94d0e512ec607f877f2e312eae6a3819b19352e7e5cf8cf6974f061c9a7909897430a147ee4b9fad5e3cb468a4b9b88da4da25ccd68701052e5ea04834697274d6c71a822e87bb04a41ee922c971f0eb408183252a92354a5c1c43924c51e563ca812496d718ec8484b69a6c21a4a519c50b09b911ae35a81192cb906ce75b81b31b0107ee23581fa946328c436386cb150528c651886c314652d969a1940696c719fc34188fe957f0aa471581b303723f0467b42a985522afc6844b61804a007c011826d21b12c065808df696bf336c6f448559e862154700819d19dd2d767618ea5032237925adc10d227d28ee5f68b3f1502005451d48c38ab23b8237dc6d30a0e142402886fb11852d5e739839688571dc444888d1085600f25aad25702f200ba371c6c327661b8a5a9c7a3297e23425a7ce2d031e3cf23e1c1750f861e8a5a3c5230a0d126e3328309093525464a8812e96270f14587c27122a50dee1bd8b0f0342067c6604b119dce3c1c0cf8df6961f34840ce8e289613159ca3b4b059c3e345c0c78f2e9603341c75b4aff911a396c67c819b1c192bf625b929f0a0d2b8625b85070a12137c1ed86b11f7d2b6e25b93e092332464757400b80163ec23f0c7e115b50b2e6d08f8b1ee20b2c6d34adf8a3a16523c2c785045d2b7630a919c959703fc5654acfa3ba04ba565c77f2b09002e6e48f9d1d32002c7bd4ac988ce36b2560ce3d033634e23bcc23f0ef12afe0cb8193192d2ae691595ce8c1b1834596497192e23b5223cc63f088e11e2551d15524a6454a3d3c0f10f4d15162a28f7e953b1164bb44a99884214548b084aa91ff1c44b0d486d9bb221b2159c8ff1d450a8615082b30c452a5e6eb8bec950f11d4abc8d292381260623a8e15218d25c67298d7b1d96002c75e49659daa33640ce8de692a31b0cae3494d8c961924aa244fb8a3a163a27bc4fb09ed251e6e08483090e36ea4a0cd8b1b1921b6732946b02a2374220fc1df03ba04f4ae2441d90da1074806841f1fd924666f7818f19c123fe6f1818f19a91f663ec8edc911712a4436c42110d921de96b91e705d51216445848510ed20c662b8c75031e318223ec8311cbd0a7e23e829e91f70b8479448c196e62f241ec8b368fe31fc470148b18116179a43bcf2502aa0564702486d8836108c7fa4859a6b6479c85d441d883a10947f847f19c2e064475a46e58fe23cc22f3c6e51eb204f40c5416b8bce05aa0adcb4316762cdc8748b4482a7054c6fe81571e61054e0ad81531c4120c66e9818f198d206e8728eda8fe338840c78d188fb33ab40c88dec8f87148425b86d30a0a05e47ca47bda90640d40e987b68f772a8c7e447b98842427a3dbc6d7222d1dfe07f976f27011d0e6ef803a8e6b562c27147219582028c601471f8daa22e201cc03b00721d241e487430c1e4e8a383cbf316fe0f645a1409f813e1a6601d803907921d24a37464f8e0a196c12d90328c7b5cbc5ee460d91fe2b822f5c3a124ba2ab22f4c3bf167515ae25893648ac3529c7f242d185a215d42b88c1c85a330942bd8c3682f705ec2ba857117850b3e6eb885127d908067528ecb032e335a0bdd6911789027e01c803b074e515401d803904020e9cab685610ad60b442f4886b06260c949e583e902f6196c167809f0ad2086a2f4c5890392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1234050855d0aa612cc257870d007212dc36b960d239625f488b83370e662f7c35d967910ca1fd44118bc5176e127c21a846908c60bdc39b972e896712342a984af09661aecb3c885d221e416401c84b70dae472c4be911724ce1ccc2d995db0eba2dc22d9c4b712fa0cdc38686d72786499c35d967910ba4164887886510461fd431484390f02127c4b690cf2b9211a423185cb05ee02742d9945f15591e0646483af16e61d761cf88d6896702845de84af091a1c3431480a10aa610e401c84b70dae58348e5897d222e499c19b84b310ca1fd441187331792127c234846305ee375c39bc09d28bd1cce336944f20fa075c24c44b3928649741d0839f175249d45504295887218a43819679052a44d4432448d8aba12342598c49182a10e43998c5123321652399ca7f0aa615e497344b3891a15745ee80a1091a12bc5258bed09661ccc2b98bd28e672f4c8f88bba895f028464d448d814212344e9855d1396326c4e8898b138a154c25984ae8c174f444e344af8d7659e442e910f2a862722246c0a10aba12345f0848d149e326c257848d0aa62efc2598b4317ae4cb440a8805102e1b142588573087204cc27a83fb0daa199c46488b9075e2f2c3d080b9092d12be5f9848d8aba123464d8a470aba2f7c2ae8b3b0aa61aecb3c885d20b223d45bb86d50cce232496783af15d21e3455592671fee0e94267904c891b154c24685950eb212cc2578a41095e10e435d967910ba443c302c87d148912be25986bb2cf22174887932d176a1aecb3c885d221e4cb482c9695095e04845ba88f5167114ee99696ff0a7a10e45fc448d8aa616543ac8a4d091a12ce36b91172572472a246cbbd091a15cc5ea448d88724a1c29e876510ce250c1d08be724ea2ac2200c10d0ffd0dd62bc8f5086bb2a143298d1484b3061c77d8c13093e30aa0d1ca8314ba47c453840a18142273c0d1855302e612dc3d186d31886499c5f78cdb17e22eec59f8b7b2a9a4bc20d1c259239615746848bef17ba068c59f4259979e133c621855d0aa607fe59f8bf10d962f740d18a7f182a097c1e08b828347030c2b8857914d5030e5259675177502862a980c3099e310c05081a30da6499c4ea89d30ca626bc4de83b50ff6497c4cf86bf24ea27320d1c4cf0aba154c4548c4313a904ae87582ff13ad028606184cf188626342ae8553002e04ac46886d3222e499c096853b0142068c0ff8be122da194c2ba8b430d965bec18f900b10b6232c4388259259a1f3c5e592c906ba1004110837483ff133c369926716fd068e2678c43002e1b4c09592670aba234408f85530c52068c1cf859b12862174433910f20b24bec3ce8b3b073e15d446b81a7166a2cdc56683af0146100439b8a9483472ddc2ba81a31286497439992cc834721748158b2f16e643f4a7f8ad9075e446caa5809903fd02862a984cf002e14ec5f18bf7099e005c36992672db623441fd84e50356047c2a9892910ca217443387f7221e41643ce860b034e068c0758935178200c421c96952076028425a84b30c0a0984131875d0f02207c05f848d0b05182e26780170da6499c5c0453b91a20fec3699267176614ec5f0860b10de1d8c4a1925d259a0e7c399d27516f1182ead4912908f61b2c598453b8ca63d448b6873310e621bc3fb90e7207e2e2c29e853b0c1653ca5c5cb8b116e4f445ca4bb38da6499cb6d8be318ea306c5d9917b16de10e494e929698eb18a44a1885d221e14f429d84390d361aa45c64b4f97ee2d3c5e04c438e1a4b445a89170931b030c4c68bcf8da64ae488b498d8aba154c4c6855d0aa62f3c5f5c41317d6194c5228a472a1e29025f5ca7114f22a1452e929b12512f3e5f58b5917c615cc5e78c4497d72fac6218be10ca65b24399886f0ec6331c92e83a117b649d45554c438ca659847a88bd697d72fdc5e7c9b31253250c92e83a112522faa5a8c3330de12d3e9508942936721748878a5117b22f8caa18bc08187030c4d8c74d0b29030e8e580c302e615742a9898c932b26cc2b889b0931b2754454c6530533272c4e2917d139105ce00b88a90075030e8c884af239615742a980c30b2a1d3414c895d13aa194c61e817292c73554acd495d8fe227f42b98a048fe315e42bf89f285bb280c4f1917d13f50a664c9898d132a26444cb857105fd05ce399886f21ce14ec4e540c382e616543a68bf70aba46440b985950e9a294425e86b70d6612bc8e5855301864e6c14c895d030e4d3ca82907b10520f8c0488477194a19dc6ae82dd071e0e644a1885d221e258ca4e8a6685bb49ac1ea87f105ba1264533495d9cae18e49c58cdf191219dc67082530fd1030e3a69191095e472c4ae950520f620a41f18085012232d44bd80e52a0a061c37a84850c521b6c6528d0b1abe108493f83991286219442e8823221e030c4b195f114cd258e29d8be28187146c40391770b9648ac6ad876f047e08dc11d8d5d0cf657646fc8657018636624aec6f50e9a46448e5895d12f60f44644495da3221adc35991cb28c225ec24286db0c724e2c65a891919be1f2c210851b101a0f5417282d50566049c342c0472e7905ce8c8855d0b2a05cc8c891cb12f505ce329872b239605cc68a825f19ae20a4688926b169d097e2bc895c82e71cac8e5855316a205cc9cd868512c6097c3f88b598af215fc5e74963883a) (ReplayFast.packedGroup 6 0xf644d74835896e207e4e293d1139643b44e347fb8d7647dc42e902b1262182a3ebc09713a600642ca8757012e154c3eb89d51c4627442d9863525d227042fa89c88faf16543ab87ff13aa08b61168ced0fae1fea116ce23045912ce2598a00845b31344e886bb0b6647dc42e902b0e5a196c11689a48fff27544e885b30ffe1fc63f889910ae2264a3ffc635187a4ba23ebc6bb0fae24c4437876323ee16ce2d989da8ff7278450090ed13d91f5e4f489e723e2275a3e2cc3d0e611ace4f08a01237e27e204bc55d012e005c2ca80190eae12dc3e286b32db61c1c1cf8e1116e243b43d047c58b2a00643ab86b30e0e006404b80170b2a1d5c25b86b3025e16543ab8e11247a1e869e888c08ecf4c049788c188d67025c231c8cd002d1006a008b54812f157404b42e38c821aca04bc7a10732025c00c82e30752069c38895132676565c92c864104d656048e590dd07aa260c86c8bf50b590b8e04b87a108c6006417183990aa62fdc5f08bf3177e1b0c2bc84390a7a1d9443a92df15e2498c1d7953924150b8e2a9839f05c604bc200872f16ed10062a983a107320c943b3871124ca43742008453269e0e3c1ea911f2a16189455590eb154d1d9e1cc86630ece4992171c39f07320b8c5be864104d61c4499d90992b2e06144c194ca8f4315743d080970f8a12dc5278a47247a4f4452147c594a21e862ae878108c6025c2a987a10f472f845f98bbf0af210e436196d724c51e863d08bb7177a1cbe2bc872e8f4312dc978885d221e40aca8b8bdf0d86591c9e88bc48f03118c09747678802050a3aec75d15a22f123aec72f247a2f22397c6c30d7640e4a8b46b3a4b2260c42f467f8b022f0a328ca43149e29145868a4c894751dc05a80b70c72008c03b814085c71f145f941a794260e8452741a395520e845eb40978aba068c2f5801908c6157404b81a3034e154c1718399094619441d444a38c8209ac2514651adb61e0412f42e38032157404b81a3034e0b8c20945ad8c82099c183909d25b10b8eacb864126760b8c26f86b30d6e12ec5b0802f2a3e08441a396670c724cdc64442e3aa6632cc31c834119120f4c1728960841331142b98c4e834f17ac0c3826b18ce5414320933b21b1068e04b80190b2a157423185530412068cacb81a707320ea4612875c834f0b8c61286411a06069ca9986650cfd068e320818721ba319c229908b2a161a040d183990f4233aa0d1c18721ba114c84586510b5a068c6258d150ece29843978a748b5b48442d687a190521dd426f45ad830e0e942d642098032025c320855d08c6198c3d1959704120e641d4933b18e61d74a3b8bb11e3212623aecd0325b254cc33fc3d3284108262a9820905c7068c52792750eb908263318641184a069e6818ee32a6618e4a10834126660f4c17182b8812f00642ae84630aa6025c0c383ad259a3b8c1048a67184e456c33c86bb0cea21748879059034e2e4455e904714c1082696683ad030e0b0c40895331966104a04bc0190b2a15742318553012e082433f853b8e6e14ea3c6ca6f0ae229da39bcb59082514ee3c68c45189e15cc54242098032118c2ae8595012e1cdc33f855d0aa61e843eb886f0ec619d41049477016a02dc0118077028218e453286591a2908262a9855d0f421f5c43787630cea439c68184cf0412196468a853b17c11f5e3eb9477016a02dc011827700ee57d40a083af0c72312c39847d78aba154c68184cf0412499c32c86c10e591cde00c84630aba165404b855308fe0b0c68184cf041219fe1cc93228413340ca9980410ce63b8c19b8341067a499c4ab8b330d8219fc5fb82090e6e2f82104ca1714fa296c0518cf519fa34dc699820926811cde02086390e6e0b5476b8eb31df23bfc766823f268119fe68195330cea2174815878d0e5a1cc432d83af2bea32241388a23143a17d450f40978e221e8c04b85eb82f6299a0d3d6e92a2e297a04bc1a72a8a154c99d8185012e0e646888ba7099e37341d786c10cfe1cc443790e70ec617ac2578be08cff5d145fb40978f42197ca6586870cfe025c5328a6f22ba29da04bc0910b5a49f404b87371852245c58d467f8cea2174887902b21aa19fc53090d314d119fe04892dd0b5a49f404b8b0321a62c2a2d6d2e51a21069e31d81a70cfe16b23d1c6632676050ea8281428f432fdc3c6c9b30ce9069e31d94cb034d1e061cf8b7516ee17d45be475d8eba291a0d1c1a315091d76625801d0d7617d481c87d71471007653d8a59003a29b239bc4af0eca21d457883c312d64b7c3618c408347068c53c44af8a7a210c21c8c0a891b43fc4bc446380321d5c2ca41a7a6760612050ca2f077e287a00cc0a1091a118c2578595234246643868bed0aba154c01c84b70dae58348e5897d24ce4f0c08f831d066e336c980885d10ce443c82c879d17462dec46b9643034e0ebc04e874500322be40518a8c88c7118c4e984af091a118c2ae8039096e1b5c4be911724ce1ccc5df960d179619543158435093e23240e98ba516862bc45bf8261106a31bc8594463891a02842ae855308c612bc39b89d11bea58344d786bb2cf2217482c89bd106a269239bc9cb13a237d44e289c90d7612c47b589c70d8a19b436a88c92c2a0ebc4d786bb134a1e344cf89bd24ea0c7c48f89cc8b6727942fa89d8896715c44fc44638c52)) (q (ReplayFast.packedGroup 6 0x42436b8595222e232404b873b12fa0454b0482e107b61b5c272870d027e485c03b814902b60f349e8818d016e14e4986418d99be246440887cb08420eb4b1a930d256632bc2dd91d9056603940238237213d056e195837d005e204404790b9016d025e04b8186828b19b418541098aba042403f85950e9a1d3c00c84d902b6063446440d9828e0514011807701b1063691c81870e1a1ce439d83cd0b924e9416b82df085e1dec91985a50c4614e440887b50759056e2ae84cd119219b40c3870d0e721ae40ad947720fa12620adc70d0e720f3435c807320fa415c1ed92d2821301fc2ca8019099a346c46440978e1a1ce4a9f4085a152242a03fc08500fe00642a9855d099a025c41b8707025e384400b81090d8606341cf801529d2056c2868acc831b1aec0c6885d221e40ac43087a0831b5c3c5b8410996fa0e7c91e93d11791025e00c84d90aba021404b8109002e0c94acb9259074a0d240ba817903a6084457e802e82a74bc464b4109864a565c32283a5068a437499883f8812f006426684d90aba021403f855308c6025a063c5e915d1030e1f8821e812f233404b40bf814644ba04bc1a70b2a0f9c3ac8097017e1cdc68182c30ca102fe52e8a8514f21d9c50c86350345025e2ca92672a0a4374aa28097248602fc1c387590d821c4432f80c3084e500c20785bf0d0e1f5417a8a4f014319d442e910f2056104c86a80a10e61030e32f832501864eb41fc85c526624412061c65f0c76176c23688ff0b8a4eec8d98452817f29745428a7914e210e4258865c812f49fc58286e51a224b2c210847d09d650b45348a5314de042421c865c810b165403f80190aba136426680c3002e234436982e124ce09340428399259a4acc10e86f50695021600b8771099a234417084d92b26005c36992670db60eb40a9808510221f6404b8edf28ee02d420f80e9031a493a042c15305c2166436992670db6074445881d30bce0394418883f160a1b9404296c70842493c4078807297e1f8c8bb8ea7018e02fc2ec8791047a366a126c0170ee21b4c93388d105c21b6c1268b5325650936b6d8017075a054c12688110fb2025c76f9477016a03a492781dd031b0214403818d079d093627281d11162054c6888b050dca493c40387730b06121c6508bab031e3532061c01909b215742ca87570db601fc2a982f1030e0d7406188d12b260b82061ca51049a030a1aec24d075a20443ec80971dbe054c05a957b01d2493c0428b5d100e45dc06080bf090e0b0416483d31f6d0bc600c84cd09b215742ca875700fe154c38882f114a2030c0b1c8d10ee20b8428881631d4d0bc638882d58732335212fc6d324cd030e20980c28347028c86892f8831b45dc16080be8187063453f8a7301862cfa0c6ca2d06b901fe12f81ab0032157426c807f030e06340d183070cca533c16a947707a2311a16ac42f03460c1c133864103560ae410e946707a238dca8541a383560f4c4ad8780831b06ac1d68c5680ff006426c855d04be154c03f9597031a0b5446681a285ab165413895f50cca1c443ab82c31a0620441cc837d05e20e14a0691b3092a033416a861308924da490483f507ae17bc01e8346870b18e428382e10c761f52178c1ab0a7506360d5818d07aa311c92d95f4834706ac25185eb1a05063638881ab0cc60b0c6818811064a049c1ea8c3115c21884a068494824f06ac39b8be30ae62f6203fc01909b2157412f81ab0aa6437403f864104d6049c3328307299e516c15c82b728ee49f4178412784be154c00c855d09b201fc0d595ec80ff06ac86e87112a8a068c093866504e20634a63845322ae447c03f863b07f106362728673035611fc0a181130a0e21b4170863b0faa03941c24127834655140d585950eae0f5409392110a7a0e640c6812f0af210962c08bc4831b04bc3ae87a2824f1394aa287110ce606ac23f86630286008c089850710da109417081270c7606341c387d5070b342c54c8ca4834755140d590dd2a0a16543ab81a308a648e41c2911f0d0e18ec341812707f201ec03f8081082247fc8ab821f10da359468584771aba32bc99882410ede1b746af4385835643742299545242206aca8283d50a7a0e145b1968926b608bc12483468a7b318441f41a383561c442ca86630286046c089853d04e21a5c30986632a8a06ac86e8b9b0d12068c41a849105b25a2241ac663236616fc17a41a3835649f4a2b8d111cfa08241d081a30afe2ad234bc663092a188c34394028a7b06ac3318143022611fcaa290dd0b2a1d5c29e86131736109633981ab0d123ccc9aa8477286a03946858ca5084a357c2559161292114f6331849509324d54a01418d8e2206ac0c69099107e4ca430a904918c1097e34b855d0aa62efc5f08bf7087215e429e92f51685082612f82088f03311ca3b92928d2f1e0434b47d78896570234bc5530aba1a5c5ee8bf116f6336c83546978c521f5c1ba865316ee0e7c35186970d3a595a3ebcbc12db62e0461b92f08f0300642ae855309b213342ca87810eb21c4459d8bdd17c62edc1e094ff10de1d8c45e8cd48f03165464d878103562cfc5f8857901851e061ba8711064a335447e839917b215cc5a74097902251dc6bb4019812e00643a78594812f157404b44a3aa8a128a04bc09713a61f5c04b88350f01217e4e88843937a) (ReplayFast.packedGroup 6 0x2a4c3ce82af135a027401d8559034a1474bb543d384fa49cc1b8920320c2159c2208b1b162a2a2c35f9411055e02ac4d383ef073e00ec82b84b712fa2b4ca948b1c876f0edc1ce89aa876f09ec1db820f04fa0dc41e9842b807626921e9c3b704f60dc42b3851d0b1e52ac1e790e5075a3b6a1dbc27d06e2159ca5b95ab08ea535c1f780d105ae269493985670076415c28e88fd0eb2163216bc8c9039e163c28e8699001226a213ed20320c2159c23f82d704fa09741db83d316462c6c593842b1356221c9ba8b2b288211d41f3885108c6209a1e9c3b704fa09ec1b89061238e4f2c3a4839906260f4c2298a272e96256c0c38ec488a7286c8358ae888570dc458d8a25165a28f44d591eb2d522c1a1dbc2d705e62bc213ec2d70ace0edca2091c304f90ede22082af0ada2a4213ec2d720c251049ba827d151628445498a910f5e41aa13ed44126ea0b5c90190610ace09f4a258b2c84fb2ba432683b714422894b95827c876f41ac1cc93cb15e10b5e229842b0ace110416b83b700ca51048e142d788a610ac1b8920320c2159c220846d164a0b5c5499411055e061c4d683e7073e1564209905d1dee0a9c33b8eca85af0dc416b884088db11b41dd8a1a88db10ac2368579143511b6b85898908561c4c1b892c920d50ede1b88b2914420edc2bc970b1351114e21592030ace1104443937528820abc23a806507ce114c12e839d08da2c84aed884088db1aec8ac885d08c74164aed902c88a72a345568a8f0b9a18042ac8998885741842b3844108a64dd42159441073a0abc5454453a0c22c7450f9203162a1afc3178453162e198c220856700ca51048e044538ca61a8c4d3442ba406418458a85670882221c9ba8b19288211d403283e72a822c5a209c39f11850bb635f9182853309b495342579bc237cc0da8d4483ff07640ed83cb01b5049e093841282a719a4a0740a19f663cac0d88e7a803b0064217855d0ace134c26a801d014211b42a987ff0e262fac0ff40a1a52a154c92387ff1aa210ac6cb401da48e095c23180190ace1574217855314621ffc00e83d514a249645188713034e028200ec5290ace1574296850f0e26154ca3a83090936069c349863b02a6172c431882105da00745414257a48e006426a85670aba4a54217855305320f543ff8d9728ee095a14cc453003213542b3855d252a10bc2a9947509460a643ff445388a60062231c019085e118a236c0091495118e2319247106d118e2ae8187252a322492383d088a74a546a8401d94ea00742b88a6c831b27540c689ca889333bc4ea442f8a560062215d4770531107e7f48f3f03623a1216bcad7241a1a8451f425f85ae097a1faca670cf215c42bc8a5e87af190484543859e665ce460143759cde5a74017435d88f62dda1a5c5cb228500662b48018865f08941ea430b8b5a0eb2178c13316850b7e2b98f0a85bb54cc31c42d78afe19fa16ac57b14890a6612b926b15fd097e5ec857d1799095e6ed8cd1037a349a126c891239a095c215422d8c525b320f5c39f16f9068e38891cd0ea21dc20c6c9cf2e62271a0b1d225135d04ae25081ea8033159c00c41218c8a069a072c32516ad02161cf86a880ff1cbc1ba8bec8033021403f801907ce154c26681210b2a274c3a689d11256039435d871710ca1fd48d089c51216182a090c55d00fe04844e989c913962744a9d89c4824326c404240e58c5218d44ef408580fe021442f8019099a157403f80e513aa274c2a989c50c6a272c875860a81cb157403f855313aa03944f18a0313f615c425891a30eca21d42ca87572cbe2822072c07f0aba27542ca87571c4627144e582ff139d021600c84cd0aba01fc2a980e5010a0b544ea8c4d0242278c50189fb05ba15c4258915d0cb6468c4f789a50eca579c43a87c4824327546268121031a21bc11687c4824333b43f884b32bce16cc35d89a511ee2652042c0e5003213342ae807f07ce154c090859504be1d5c4ea824d13aa388c3ab80852bce269432d8298810b04ac4ed89ff13e627a4042905e825730d409585fd0c5248a44fb412ba1d604ac4f5412180321c442ae807f0aa616543ab816313aa22a44e740e58032133426c855d00fe154c2ca80e50242068c16ac9d5103e274a0d1c1a3045a274a0d1c9fd141e2794502953b141904863ab87c30242068c126ca090ca60b720d1ce230e22068c4ff82d51691068e7a889ce82431c4450589fd141e279450284b1087214fc3b2886705aa250a072c019099a157403f8553024203944ea823703464f444c742378d861b2c4db41a3987a068c4f18b831405068e61e89d125561fec4ed40e58212039462681a310de1f120d1c0e521ce06342578a02831b1d8c87386b30b661aec8fb41218aba1c4409088d10da61dc4170811b242e3a9a090c6db09b2042487f886d0242275461e8fdb1c5a3f84741815b8842146c8bf935c82431c441c586d1238904264ae87f1132d03964fe8a0f13ca28148f88a0c812f185430d868a80ff01fc38680190aba136426680970b2a1d3408484e50dae5834b04897d1192445c93383db05c21ccc39d81d303ae415c0728539011a517498485ab075a382c05b40e5864e499c66f89191022039421083ad2c6a0cbc3238caf090a1f2c40e851505661a144064109899a048401d40978032133426c855d00fe))) (q (q (ReplayFast.packedGroup 6 0x12962528e7703623e8a257cc7f00624e2c68944a583563e8c0da81b71b4e3b3c7c592b90226485c0488183070249fa0c5d2590315128e2759768894323a46b5449b8e7a17aa24acbb50ae62972145c75705162242177c3d513060bba145cafb0da610dc3ab897f22ce0a2c25b852516a2472a21bc757086d12161dc89ba88fb1484907447ba99a0f041d98b8088ef16242c3850708db00ec3a19305002d118e0fc90a12bd1114e3a1830488930a1c0cd93c088574e348b943f580321642155cacb0efe0aaa1e9c79510990ede02691ce8757123c3fb95d087371c24a1f437d8c565722182c3ab002d0bb635d86c32c4d0b7e36182dda73a505a16bc1990e310b5600c858e84b30724acb421b8e9a4afa06fd25b23c6037a0bbd29927bd050e31b8546828315a40a18727074e15a40a187230c2647ec0bb851d007615a40a187230c961c9c8e391f305e61c2c296852b030e086c9c587d3016a02dc98b80232732050478686f314ae0b54539421b82ee147401d81870ad2050c391864b238e47cc179852d0a56086c16b8ee52abe07c407c939929ae096416e82de84b300247a683f504b10b7e6038c0f05be295a16bc03b05ae0bb455b800915750b5e5618009158d086e0bb851d007615a40a187230c96471c8f982f30a56143c10d8aa505da0b5c56142ed830e0b562ab8f06843705dc28e803b030e15a40a187270732471c8f982f30a56143c16e8bb714821cac16a821b170d0b56395906b05a90b760518ce685af285454f8ac5155a0eeca8042d5946e2e145c68b890af24c9a10dd06b1e0e155c60b417785e614745fe856902861c8c30991f305e614ac28e850f1efe275471189cf13a24c9c4e6414382861d2417985690a561474287821b02ed09f662689fd0d8a283210dc21b02861d242c582f30ad214b4295851d251a12e42a586e720c24bbc42f84a52a8a0e044e7898b138a38e42248c530609086e0a187490a56086c46a885e8437050c3a482f30ad214ac28e850f02ef272c4e789d113aa2724711856b264e10cc21c89cd240227120a1c7490b160bcc2b4851d028609f40bb83ab289623541d387292ada0c4c31e821a84fb1d24295812f0e92162c2b4852d0a3a0b5416e82d504fa1d242c585690e1614a4296852b0a3a12e42a591fb0dce418416892ef0c421864270825f244653c49c58d0f2a8a424c9b184a50b720f449c38acf28290b5628e82d705aa147416b87491166049a168d1fb0c2612e4168854a85af14ac526827d0286162c17985690a1e292c5208a470ca64c9cb3191fb20c2292443986130866290c3fa8823093e403c7ff8f4a85a30434938803e84fb050c3a4858b0ad214b428e827d251a17ac16b8a4682871d242b4851d06fa050c1d58a510a3a15a4179858b0e920df4168814307560bb4324853504fa0fd469884d708e610cc2b58a4a85db294452085710aae3c0a0a1c2d10a6a1d242c582f30ad214741cd818705da14742b482f30b161d24168839b06fa14a429a91ad21ba061c4759271074e183c3248cad07f204340a183f508ba29021cdc177289649c41d394b90c1e184c324894d115e32b4ab681d50932135c189821b2e9615c422e946909890b461be87490ad21474168839b0e5229141d3817687370df43a485690a3a0eda168c37d0e92162c17985690a5614741cd82d1076f29141d5d1e502ed0e6e28791bd09ae11d422e8c09180e294c606932702ee23ac60242d18a6a1d242c582f30ad214741cd8177289649c41d394b9078a183c30981d50626126410d860905a25d2a1cdc37d0a3a29121bec5350e92162c2b4852d0a3a0b760d5812705af06ac38582d727160b740c382ed929a49c216ec1ab05ba34c216bc1ab1c6246f40c390dd235a54149778129074e00bc79a80911b520b0e0d081992b3109f6385851d0ada4e2c17641a58ace0694a0e91c7134a07842b3941d0b1a546c296973705d9078634c8016834b06942b3827d096e14742c782c307562a1c16b820f2956514c1be846f092e0784281926715b107863b881e10eb249c41e742d78ace09f428e858f076e0b0c22095ab0ada4dbca6b80f903e20b5c1cd87710eb10ede0b39288875709f416192730ace14742c784c1096e110415780ab06fa512c82b897d0eb21dc447e861707350df61a68ada8587159c2208065266a51041db82c284fb0df43a782f3240641845748af315d609f4578437d86fa2bc490194fd0f650df61be8887240641845748af315d609f613e8ae686fb1c4c90190610ace1d649ba83ab07a62ba4389875908560df450d857315cd10ae34c89a487a74dd422082af134a1a64a2043ab8ace2a1a1bec3130e261d6433686d511924a4457680090b1e24e40e7944115121c3414183cd06fa53b47b089a485db480c2b3844111b21264a6b908d0c2e186ca93957884fb0bb44d241a5834a09f41b883ab08560ede220933501a2159c9ea83ef202218fc846903700ca198c93984b70a3a163c944839b1c86307c28443ab8ace551c0d2c27d06e2159c0d2870b0ada471c9e58749134a00eca2583ab0a3a163c9448497079e07bc19b940d2195069695481a504fa4dd42b382d6834b09f41b881a513464b0401d41a5834a2c9c596916b119506961db83d3240606945928b1f0d960ed4abb89a4834b1afc13e83710ace110438c952910ce) (ReplayFast.packedGroup 6 0xb5e00f88850c92156c2f091ac85a3007c44a40c9809e248a010c279195a0e0455f401f803e06ac025804d05a218e42c7855d2359007e064928d035601a40338021003e012c026818503e218e2064c0c905a301a40339424819306ac025804d0c7246b483080210356007c026804b0c72060c1b891ad009e014406497250012259c4ac91ed095e23ca064c067035601340258639235a176400f80b105ae135426b82d1076e1714064845c85af221400f804d0096019c05882d71c891766026804b0bb20b5c44281ab009a012c295894f0bb218e48d68021003e060c027894b00ce02c46d48e450996499c16883b720c21b044a98bb5001224ec31486bb0afa255432a8695033223722ecc0510096162c24b8985127517160258051092e22144c3895f0a8b156c2d9449d83723952027c04f00d2019c32881f0888b5dc41a2404f8c462214027801f004206142e2860b0e26192a027c5450aa647ec442860b093a15142ad86570b8a1c4c222893b076e005c2ec804e893b01440258663089612722a2c3b70a8a17143058713110a005c44a45458c46012c02685451b510b5e2c28d96809f2214305855b0cae225c5da893b0d921964396886f0ec62214305855b0cae013c473894505ae070232bc5c5126d19462e2860b0e262214325c3b7002d18ee0d88d888c47012c02686230c751926442855b0ab2225c814889c8b8b2214028804b009a24ac3a791b32212191486b88851256014402591b30e9e44242e2864587920042305c92f004221ac00f860b0306019c03481f10096013431dc6391129182e30585650269182e30581348c47013402581d88c17012c033806900d621ac03691e9009a07644428051009a11da2f7c6531e3517a680b971b2011179e364962a809f014402785db2d11178694688968bb316040649507112d0ede28e83b68b8b01a403381f08b7f1bd498841198232347c0c145b3928e401a2d5c3132e96003a2cad4890b2907ae4e881eb17e516962ed95b68b330c7c425952f06e515be42b81e08abf2cbc1cf89ae894b1b841af909683c35a5c25281e1139d153e66d89ce8a7f178418c453da0ae1ae229dc64d04d2188a252c8870949143612e839d29f20dca252c50d0a760c7c6fa866d0e1a5c8c36a88c922ca0ebc29f86290a7a27444d286bb0d8e195c8309697139600244e484b1084e0e649668ff7277e153c4e285092e1e247c43289cd104649d425293a68a9f19b48e081cf05a914fe4e9853dad2e078229dc50d16862d0435d853b2c1a520c3de8acd075e2cec1308901135d14ee34c89ae8a732a5c251451384da144c14c4521a68e4f6a289c111217d14366fa96970d3226f2284cc2313890eae32d9704817b160432c80bd07551336aa185552ab5131625b9350895f04cc2504243847e090c33d44a993aa272c83589bc894b0fc414c4073a8ba01ca251c313001d095e31c92b904ad11c67598ee3032206546f98ce5257211be9c5863888cf49dc98a86d7271910ae21584ff2529116631486bb073e109e2a7854687db150c0c243df887215aa112c42126f504ee275813a84330cdc35c41c58216144c28b86b8818f031c5f1415382f62f8c2b78bd8801f003c2c981531f3614740e241538a1e1634007c1531f3614740a98f9b001e39dc0b294791d9d07ee01d93dd002d07160078e7729023b3a0a9c00f1cee013428780191d9e004e08981c524ed003e7cb81531f3610840fd8da7001e3c842528593003201447c984ed002650b20a9c153001e3a820fdc04b02a6003c2c984d50031054e0078f2101e6129470c810702a634d40f341539c3207ec7cd800f0b262c240078ecf020e3c8407984a503ce003c2c98fa3043213bc7c9842909ca3c840968c7f03223e140a991d3070e08941d29544844b157c23890dd211d054e01d81872b5a054ca3d4219801e3c84079814d094a45d442641fbad0a003e0078ece8247009c1ef889e81833c442ef8218801f3e5c0078f910182369c6ca812303f6089470c8fa30b1a0ff47c9851d24710896091800f044a3e420fdc123001e3e440fd8e19044b135c2c641fb82463e847cb80c11b4e003c7c88c7f0296041c2668d13290e119c2378499092e163430d842707b6147484741238182369c0078f911f2e161c26c8fa31f3638640dd84eb0842504a060cf9718fe03e40e3948b127252bc689847f297a397470c814b020e03047c9841502463e843eb81fa8247116c0ce84a92c02048a0fdcf9701823e4c20a81c7127203e4a5e8e19020e31fca458d13025a161c0c38fa31f36141c89684ef021250b40cd81bd1f0a0e047c540c1838e24e407c94bd1c32041c0a58c7f2916344c72e94af0ce212bc0078f911f2e01141ed84911f463e0406082e123e64c341f68587030e3e6c11284eb0f722da40fd85ab1f4a08f47af43ed9cba3e5c7d0858d033a05bc87c81230462177c3c7913308463e92060cd130ace3e84a0e819d248e0422007c4c51c32052c7cb845918fe1424007948b1a2639740008fa10b0e3e8c2518f9a801f3e5c28484590836369c6ca84a90ffa1fe43f3917707da003c06081bb1f45142623f94af1b4e121c7d144cd833a4bfca4d44c59f463e5c22c841b0982369c6ca81bb090e51ca22cc45508b2521c68944c1821a071c0488f81030912cea3b92d528a50d961b287d12815)) (q (ReplayFast.packedGroup 6 0x54e23f8152891711841fa44698a3a4a52230c0131dcd10662f9807921010ffe11d8fa687cb03cc7e1431b86520d0a18bc42308423f442188fc685af13fc9ed40c383a24ae2016c02d01850a3e12a82d684ff06747168dd50376353a137d4c5063509a67768d790376393a0c8ceab032237aa116c6d3096e499a0bfd64d042a192a095d21f139d039e18182670c9a33a415b80ad042e013a05ec14109c502ee4e383ff043a02ec4e9831713a902ee1ff89d3051e27440738461051e271c32a80bb0e1e139436c92c3119a14849ac88e5133502ee07384610d861aec25c828f138e10d432a8e270c561154134887310e221bc3fa87f7104620843b19121045a19f481891f70bae175417b83990aa658ec0bf896d0d0602f44c589f5111226d42c080bb025505febb3899b0af60a1c13f8c59123502f625c83250d06563c886898b02fe02f42c089a50916123c1fd80b904de01ac017865d0c960f92134c9c719de24c2073c461138e389c35d86c3086a19543158269139215ec86985ef10e621c43fa87f710462084890848b091e25b411680490832039c2e585d7256626d400a89c311aa262c095c12b295909a638784b908d20e6435d845504d224c4439886f10461d8c11691f70b96154c959971f0b8109a62c0898b0aba14747bf96a32a46182c91686132a064a3c13444698caa18ac17694a526b215ec35c86d91391118610e89d4859b16042be89fc851f087414789d4857b499c1e8428f857a389c4e3843507fe0b341478317a1da272a147c55d051d0b3625b86d3059a15d436f8a02859b195416688730fee122c1fd88d0859b26e439642bd87fe33bc4e989c70da22724869887321da22e430c8f7f13950a3e25c86d30467233c8a7421da1de0ffc4e38e27043a1b54333831713162744119857711720a3c4e942338daa561c4e5421d886a26f410e89a50cde1b5492391650ac61d0c4c589c90afa22e440b876505c6272a10ec2c10e1a10d431586d50cce23241d782bd05ee487c4e989d10d761c944e69275256608741f385cb2b9220f43f9876308c25be404e8232857b098438484350caa18ac2348ffd107a20ec3ee87f310661efc2cb95f9059a27341cc92cd0442191c93a821d0b920f9c1ed93bf08c20a6415e46df919e3dfa289c74928a90ffe2b486df138e215c4e889d507fe15d42bd8581139627244c5963910850ffe4e889d5126221cc411896d139a190c938885e814b4bac4de405b9efe01acb51400d808a08ec1ff935d00b61e3c00680a4898f131c017410999da55f40844401908a10021f8d275043a4e9c1f893a10c3e144a3b3c2d5069a11d2296c6410a5a14a4187868e8b8312dc28e86d90b82136a3b2c5732dc11d76b37929525724dca3a8c4bd065a1ae23a5d3050ac6479238fcac11f91170617085c08a4314844df42078e9619bc3a4874d0e9e1d0c5be8b7b16fe2dd44de86bb007623b451a8865040e2ddc8308b730afa1c7a3a1c5630e851d2e33786d50e791d1ea99929512f613723a1d60d0e6f12dc28e86d72e424a22399c51d25124ae443c47278a3a5a8c2ae84c52512057c8ab44ed830213b2154c30d055206fc8de43b781560eda12bcf371a62047c12b47238f76258c389c19f1cf91c1e775913b1d551bce0a0921484d309a4ace46e797ba15e452542bd813a0af2372c52505a91b863a387268097198402546b38742050a354c587085d1a8e83385638b12161416a405184d6565c83987df209a4fec07f825300a21dd4294856285c71c3ca9188a723f612e435c80990021012e92c95970e1a190402594cb05c6476a350c06925a904662ae858c8023004408c453d802214f2289c0110a25084e008821285ab004416a43f580220fd214cc01105310dd6008837485c70044171401d8022007200cc011003110be008842e88030044200414580220512072c01101c90f7600883dc8d2f00445cc4695802228ca0b5c01102d51a2e008898084470044111468580224192341c0111ce119fe0088cce86d700441b5430980220c22187c011061d0c0e00883028cf70044aa9467980223d2233ac011199519760088cba8caf0044791465180224cba325c01123291926008948c886300442184623802243c2305c01121c5178600890de8bb3004486c440b8022102a2e2c0112199169600890b08a17004482b44ed8022410a257c01110311166008945087c7004481343b7802240921c2c01120450b5e008913685a3004474540c980223a1a041c01107c501b6008884680d7004470d406980223852033c0110a1501460089094805f0044017404f8022020a025c74f00960e94330863f0d221a2c12a951b020244b4188404d8e1a1b5c9ed404b80961984b07404b8e960c94b08863f00964dfcacb87850b4a0e12025d1090c7e198438694cb2a621b548ed401f91920f2c1e483af0ce61d240f0874d17962f245b98ae5166e0c7c22c401180d6012c3a4804b076e007c027806900ce00444508009244d012e02583b71229012e026804b00a2125c4884011910a01ac0258051092e0edc00883a728a9013616889370192434c43987f700960144026857b094222140358497076e004403683a71b8e4f2c27688b7121901b60a0806b8096014424b83b7003e2214034806700d601b40649723002e226445188a505ae16ccb98855d1139) (q (ReplayFast.packedGroup 6 0x1b414d833d1daa0d0475c8eb12572394c6718ef700c208ec075814d008a00c43b58415084604da030cef701e601b414d833d1daa0d0475c823b19c63ac407592b91ca60534022803106a23bac172813b004a07cc06b80fb04020a1403088391dfa1eac26b87691de104ee77b8eb119c600c49dd922b04023c1465b82850846508a079c06d05360cf476a83411d72338c75892b91ca605340228ebd06a603cc77e8ef70276106c26b8ef0827708ec075975881e7394c75e83530476338c7588e53029a01140188ef71e063c54079813a80c30534022842100c2427a0aac5eb1c61052e34c8304826b191418240f388421e643c99133044a03cc67941078f26089207fc07d00e9027629286fa80fb072ca63407580ea4abc01d407580760c14a5c95970d322e3a036c27901f2338c6f8806d03e2072c729807502963bf2036c2791be2338c04e816d12ca066c77080ff00fa01b204ec27902de3bf40b080611ca501f603e823f04763b2c04e8eb881ff03bc77b406d829209e40b08e531be2338c036810702de3bf4018897708423bda04ec2a3066a553c79981352ea501d608f809d03563d8427583d280db047c04e827903ca01b407c80ff1dd6055477e81e91ca6041c1a8835712ca3af40b68da308224cc47b086db00e907a608f809d00da09e40f3c0f903965cfa0aac2790297162c78340ff84f2073c0f3406d83ca047c04e82791af601b40aa814b1ca603fc10d414b839a106207fc14b02aa35ec071804303ca1e0c3cb884d09ca03fc0308efc81ff047c04e827903363b840198ef703d204049948ecb0df203fcaf98f0483d309048404155823e027413c806d1af607944b28155285e394c0fd82310f061e5c0f4884d1dfa1394120c58b08a508c608f809d1ec235ec0f28fef28fd07ee04e811f12ca09e40368155285e394c6bd81e503e205bc77e81e90f0608c20f4c3531d7a038c02181e500661e5ca688297026d055604e811f12ca055413c819b1dc201b46bd80e30086079401981011d963bdc0f780ff03f63af44b882c7262a18c4272878303d21db477e841509fa3bca0fdc11f013a066c77080ff1dee05546bd80e300860794019823103f61e0a118cd7b043751fc7f78f0283f71db49de8415026f04dc782406d9af607ec04e811f1dd607940cd8ee104f205b412081f106763ae41188ecb286a01b412986db0a62086c2088efd060a055c272828b0a320c6440382c11fe508c60b680e305ee0b241184241813a09e40b680e302023b2c19d82c91d7208c611c828509ce0bf465b85bf1e0d07ee04e811f1dd607946bd8c7104f225941a8834f1ca63af40b081fb00f204040f78ecb027e1de41648029022a045c65b8a1b1e0e42849f485b921761d1441b41fb823e027413c896506a2394c0b0834f1d7a05540f280e3008600cc0f881fb1d965494123841117260b04af5863100761e0c272852310161db477e83610a3107ee07180430ef208fc16486310f061f443b68369082217546ff8f0483cb07ec6bd80e303c907ee0d5811f013a079e13c80f9292e07c4840816112ca394c1a983511d7a14bc77541e5835631c408f809d1af6079477e8f61037610ac72941e5823e02746bd804304f207940d581e703d200360068e5283d3047c04e827902ae00cc0b084192abe259477b8ecb047e1ee20f3cd7b1dd606fc78141e589ca06ac09993151ca500360068d7a826f16ec77940ff847e08e44b2833b1d7101862758f02801b06ec781400180021184aa8800d00023f1c2308e7f031638a40a59448801b00047e384211f8500062308e7f031638a408380011e720f9400681e700c203fc7de40618002062c7e78fc3111a0794030800d1e720f942308e7f1c52041c0a5848309de0ff409b8daf0f3251dc3f6948e81ff062c0008b01111a079421481e9120a03fc25783ff1ec507a60f2800f046a09047b985bb1fa107960008f3907ca118473f818b1c52052c019804503ca36bc7e181fb0eda1e940f441e583ca3f0c0fdc00d00023ce41f284611cfe062c714810708363eec0f380010316134c6b641e5801a000479c83e508c239fc0c58e29029600cc02281e50ec2223458085d70f26514c0ea884d24b2139401d400d8b8200062308e7f031638a40a58033008a32140b785871f863f3c7e581fb2c3a06f407c8ee71f7224e4a4594af28ae0b94690837b08fe003c7b980ef08b6000411a956b1f7610542118fbd1fa24ddc9ab8fa71ec6213c00641fb9f9e3f0c2308e7f031638a42f987890f2621342778fbd085207ec4c58fcf0d0a08c4773878922ee1e3c2308e7f031638a40a58033008a071c0e48daf1f7203a4a6d913305920c5c7c241fb88c239fc0c58e290be61e243c9884d09ca161c58885ef007607240fd45f388c239fc0c581251c5117be2c3816f031641c41bd45d7831632149c5888c8b833ce42308e7f03623f3a247d28d176907ee8d881fa83173f0c773848f0b1a122c0c585211a423f3c2478fcb08c239fc26b8fbb083625d42608dae8a4303f4a6087748317123c7e58fcf021a122c2308e7f0392071c2c681ef1b5e135c7dd841b12ea348404594ab2982062a247c4611cfe122c26a8fc702a213647dd84c10ace3f3caa88daf290e348407184871539122e75083f488c31184245417b82f62f32230c4611cc63b9a230c46115bd) (ReplayFast.packedGroup 6 0xad42db833104f60f54b47940503ca1b44a6a86f1238a150c2f590131a7e40246e780a91ff503c692c82d52b2e072413580f10ac6001c1b182b5040a33a4a1d8e0719d64f3c3889597064a49fc48384c123760f843b891fb09320fe42f593fd08ba0d5c2e589c5176e2efc2ac918681e3001c368916681432d0c5fb8a4f17ae194c0e0400786c6001c135830d0d620e3c1ca80a107ca49fc1d786c10d5e0aec31282b5040a5914674943b1c0e33ac9e7871106e21d6400780f1060252f407c939909323dfc1f58bed17de2eec5f28bf102b2273c35e82e687d71d647a693e30bd50c061f7875906e23d5c0ac812f1eae430c2bc83010a920e8e26a801886032f7c9ce8bda82b32fc48f686e681e31d64000823f06e209ec078815907fa2fbc48e8bbb17ca24848a8830107d61f1ca2687b10ab60e8a1fec26b0d620e3c1d786c107fa430c09743fd90de1d8c1fe8be917722f9c35d88ed13990ff6439882d273a249c5f98925094e173ca9643ef94a2292452582dd14990f9693f826b2c8a50ec1f240a1800e49fc135830d0d620e541c783632c8a50ec05083e583921d6424540a1800e49fc135830d0d620e3c1d783632c8a50ec7038ceb279e4ae43ac800f1cf60f94050812f1492292c4878a4c87cb3ecca5e80f9273212647d78dab1f6a121c0dd867714c50c5e18b849518250da6ab6935a861b0da4003836304d65914a1d8711064a499c222875906190da693f8007800e4a14135964506c6001ca1d87590b290d8e36a835199d60d44135964506c60f2415a93cf22264d6c1b491bb292e17dcadb43d3817627121b4c3250e220da40a5927e858736a41618e7c86d333ac39e835104d60d8c2b183c9279e33a4192839507c2001cba49331288e0d961fc84e286c733ac9304361ab3637746a181b112c50d5e35c84cb0dfd0d46b189268869f5004888420984121e34542403f870200fa18cc7791af50c565da857d180102f62718315116a0b8c18c81870a3a02f4bb184751e0e3d8467f83508633138c18a816f03e203f41bd83a506310c5605e88b5062a005c3a0803a8633138c0b788b50a3a0c6480d8c95069e4c5c270947d05c633fc1bd8f0720f60c5c93e8091248e372c52e431989c6147405e88b506320d3c98b8cff05c60d465da88bf062e15cc2be8c13215a2fea1a7d28d150e55e424d43199a5a52ac7854317976a15fc2b88a5485b30a2c0b982d90b790c36267858c860b1d5c2a98c2e85fb14244e942e9861e1a3216cc3a70075007600e859285af01d4a42809285930ccca7642bfa51a272a15bc6331cd102b636484b1248a217438e85f90bfa48a2033d2810c9a4944033826d053204a434a40678c9a494415b82bb042e02ac05680670bc10a5e0e994c6848b1b54856424193c602ec504423b8b9254242e14239825e194c5b89673166908d60a0858c84630c4c095800e844f2dec91a8bf0844b3ddc7c482c71b6d086e3849534840318245e941ff876a232a0c8c1911db507ee1868cac83e71a1c1b1406b80d613b20f4c6990c8901cea65807283cb091423141cf8e1a119a0a6c5590e5d04d6265926680e3181c03841238e221d4208ed1630e6904464d0958481ff18fc23940f795b20e7c30640eb88621632044cfad1fc61b747f5407596be3b82036cd25194606ec66440618c9a1c343a7937500c207849c540618ac656aa01ac06101fe0184a2980eb054e5d5c036827b0356496408881e7006a01d43868c6318ee31e463d833d047232040ac90e505821e9a03ac06100da03dc03a806101d604440368035023a0224a3b8315251212dc1f784ff0a790476a299259011203dca3b810b066e502425b82d712fa178433f90e5044e547a01ac06128ee0444a95945301d6079c0369259054e5d5c79d87071eca3e1c078833d066e00d411c8fa902b250247f28c8708aa12dc47e82d7281a25f40978e111fbe3f542ba8049082e55ac7ec411180c203dc03694c700e904161ed812281d7018407580ff98e24e2a075c06128a601b498e80eb01fe0444082870d21ca321a088c06101d603fca1981e728a601b498e80f7092619b487280750a0e162c7f34105a8ee50cc22081e728a6512c326808901ee14ec89c91fd00ea0f6c1ba8129023903fe09a806128ee514c03680f703ce03fc30e810481ff079ca2994770c9a03fca25808901ee12cc3508443023a044436c8074823b0ca433a8345023a085c0b6836f098605ca09ac06128a601b4a3b80f70c2e18640759459020b07b432680e7211a2d1c03a40eb820a0184a29806d263a3cec0758092820b0184a29806d263a078c0498eeb01d703ac0ed40ffa4a20b64a8f40eba8a603dca3b940902be12dc04080e72866520c87240818102147c2f0406d80c2514c04480f718e24e2c0e781d7289601b40ff818903c101b60308c712716073c75881d71ca6053402294532b2e06aca3b83cf20960b941748ecb133a3af4a8f8ef10d163bdc11a8105292a04d43cc82be80c303ac030813500da31c407f829b066e1b640a5d77105a904d60a5813481d703fc758806d00c20a6c19e8ed502b20d0475c823b066e338c07581ab00623bac1b2815918e20d447299409281a07142728ef31dfa0124bb640ff80c2073c07c80fe827715d41ae413796762cdc2ba8b4480c301b4ba8806081e70b64852406181e6))))) (q (q (q (ReplayFast.packedGroup 6 0x38459982b51d8e3d7444587fd1d92538c72443fd82563044a5943f39d9652cc31e820108ba15cc11940958e1a4f6c94280f901ae52f404a83471726138c969877b28c50fb60958eca86a30f1c99492fd074a565c9a983508383199434794cf16d607021f5c6d10b8d0f8e7288e8f18a606b4a2b8dc28753046c1f6926684471bac37b844480e719a422587eb210e01cc204822285f706c466140ed81da0a1c17d43738176282a168c2d10a090dae338807286cb3bac66e81a11db50d8e29583f4868b2bcc1a28acd0d9614cc860865915ca5a5c573857f0466269400b886b00750d669c282d4868b56a497b873122162bb457786c915ca4744573433b85c2141a0b8c3f51d4205c217bc775058505c619281710d261f241a2948902e20c94349871107ea1bbc37c844482e3122c192834504820fd40b885930d520dba178c2f117ad00b6016802e853f087c0b44253993a340464f424f9ede367c1628da4805b00b4a70424184a6467a0c6c3450692093c1b5948882c7058c102818c82c70634395835f02c6158c3aa89cf121e505c4e6886f0c86090481f8399287649c419d899f137a38bc12e85cb06e61a74489418d8d861b6c395835f02c6274c35d829f031a269432d96290dc621bc2878763250a0c94a4b824f05ee0724acb899f02864af41cc8553072a17149bf904d04ee0bf4094867e85ef274c92c9089133e050c95e83990aa60bf49408400831b1b6c0b69285286a0c94a4b824903190a7e395884284831a8ca5d418daa920f149c182ea82c702941d7925926b205b411a9539067a058c08094c504de24f41b7416382da0ebc11a9539074e496413881032706454c1d7925902c608d4a9c83a704e2040ca55871113aa4d6400785630eb24fdc61e83e3217a071c85d936f04820bf40c6416393aa058c4ea8c3d075e49649ac8271072e52ac17b816d03de42f40e382eb22a6368c4e780bb138a0fcc14f42f3875a0002052c0a513a908d60b189d4836706cc777423386c608d45258233127e08d4525875704670d943958233148e0bcc2ba835885e70d9452686c3075208cc52382f3149e1aec95d42f3846a0bcc52543a9931608d45258233148e15641f5436594a2062611a818914950d8e11a8a4b06c606245284363846a292c1798a4f0a56293435d851d148a08cc1d48a46846b08d40a08a4f0466291c45d8a4f046a08cc523851d0a5629140048a4d0bea294211ac233148e08d45278363148a0d945288653235221bc87383fd14863e7c4c543fd86ca294411a8a4f0466291c1b1812705fe2904522920314921afc1d4d18313150d961d4883b06ca293496888870e9a172c521837d243629021b1c365149a1b4c25b83a910ba08d4527862907fa0d8c38e43fd846a0ff21d4c23507520ff61198a471176293a1d4d02b221e0d945268233148e0ea4522965f095a29444438a4287530d945268235149e18a41198a472d2e290c8758a510e9a47e4b1081a307990d9611a83fd10ba0d9482c910f149e08cc52383ff146a262c1d485592bb6235a1ffc3ff0ace08d45278233148e262c2ac83fd10ba0d9443188210db61aec3148325009a291422f86c514864dd416a9203006a130452494c309490ffe11a8a4f0466291c4c5855907fa21741b2910f148210e4192804d0c090ff652786bb0c5208cc52388bb0e2d0d9652886c30466291c815966327f20d660939697148508d62b486cd06b215a411a8749106d0d663a5835910ae29421acc98b06b21bccb9a882907fe29121acc23321ba262c523877506ca0ff49e58a410aae144c52883ff148a15a41ac922d2976284ca6193ad014634ea1ffc6530466291ca87856b148210ec2b68a4286cb0d94368870b11fa2914119810d269e061c4c58a470d72133c1fe93cb071e1b8452083af14a2155c2f343fd84660e9c0c343658d620ccc3a986fc846704842ae84b906ca1b5c11943658242527c5278365149615749c98a4309724624520800905aa3e0491f92390a8a262a1b2c18902410d8e93383a8824315741ff812107de28d41b18a4b07fa29441d4836487df12e4368926682430d8c52583fd149e18a45288a4d0eb21b0c000898b0752069c192812129be0fba1ffd6a307320d8c52583fd149e18a48308a4314a2194c1ff8a4d0eb252942bd8a450a3a131494489070b210ffe1cc836314960ff452790611486294425c852b09ba262c95c95f7148a434c437876312864a342ad8a4087fb0ff441b9061148629441b18a4b0ca60ff4526928d1482127c0a0844f07ce200c2328a4887fb1594366436386c60fae1798a4e86c70d8c830893d149a1aec5288a430e4e2914463966c87cb4ae4944436583fe28aa1b1d28d14810b6e8c79325287a0b6c32085d086af121c2418db0867f19c4039837486632fcc2ad8bbc861b15dc2bc8bcc860309a40de81bf1aad0b9e0df81bd1ad10aee26285ea856b3b5c76980f91da210846ba8cd912ea392a102c5690469079638f8e25033a34720e0c60f26d9066e7f281bb1b6905668f085590c7904c644088ab03360002078d59724b2001c0e4975f0a4249fa054c1311e9a2fb2003c0a90a56001a054c0f104d64f3c15a8331071e0b541ca81c919d20cfc8dd80a90ac60f841b240a985aa03c413582b506620e3c1ca95c301f2072400383630e2216347038ceb0932) (ReplayFast.packedGroup 6 0x1d4c00f87550ac600dca5d8399035e2ebca259583025e194c597885f039e598ca0b83bb21ca08cc01d80bf1c2204dc149957d1669073e597825d025e194c439886f21ce40fc8238233007602fc708926f207624b48728b35087655f446041af825e2df45a08bed0ca659cca258ab0806f007c3a9812f006e1d545f686532876560c0d7885e806f007c3a9812f0eaa158c5d781cf040208cc8c5890f282e4a9492a950110e608fc21080f50a1e20b442883e7006e48fc91684e31c22081c107801516ea477c5b8420f91c6466a103c5630ecd08063a9801f0eaa158c0e78baf04020504460885f025e00ec05f922d1c220f9c2ba88f08403007c3a9969703c300ec42f41cf96f20f6459e41af96fa1a7c5a0419387aa0e4c970861b0c4212620c4c01f0eb102162ae80850b1905de2b3941c82b313fc933414ba59a0bca0a1c143035e3d5a0a1c1bd036e39b205fd4c70286157405f41438aba426c8a78013027a12fc467851705a902fe84d801326d6163a04ac01326d60fd2037c71b0e3a1a6c34e85ff00de0de2038c5252b11018698c879b017d0136193951f04220d0c1248168803f02542b187490e1a007c8cc8085009a08cc030875d17ae0bc4038814517c101c629a8573030e3952030c3e50f6d01363a4801f012a4664042814b13a5007e04a874f00e2007c0268bdd1efe12e446791a10dae00ea026c74f003e050c5dd806100e2013404a8b7b02b20c7c3a481e1178e1b1c35d87032e1e21740bb910f0d4a5a548d041438e9e007c0308071009a02545bd8159063e1d240f08bc70d8e1aec381928d17ba050c5f2859702ee153c2a3417790ca218c4b4917915da12c4b068bd28287007c3a7928d17ba0184026809516f61aec57a9207155e452c1ce81430962218c42e88c92cb2086a0acc6350c6e18bc5dd8aaf15ea2f9200fc08500e2025400f89bd029700ec3db88c9039a0b52042c51d0011007e04a806100e201343a7874903c2007c2b18655010a576c16a81ef03c208744e286290d76232418f83cb134a109c1cc92cd0a7e019a042c6290d8e1aec386803b073e1b5cb0684b70a3a4a24916854704320b24432886310ba2324205882d1046208482c83af052e5ac42cc841307e22f6a026c74f00e2018435d8095165e2cfc314855f135e00ecb06804d159a0c74aed842680e3018404a874f0ac601c459f873700122ce43148b2f04661aec4d78145167615cc042414582ee5a8a038c74f00e2158c0308233012a05140a587371391052e35d9145063e0ecc36388f5246e1f6c31a86290c5e20845578bbb04262f92038c5630e9e02540308145063e08cc1d986c70d761c0c0a5928d00e22f744e58629246d01c618f83b300e1052e03085630e9e02540a282330766139418f86bb0e8e052c5dd8629246e27120a5c061076604cc18f86bb0ac61c3431a88ad02961ce491b89cb2a465a8c25c91fb013214f20a5ce831d0215f42ad9307138d0516119814516ee5a8c94690610e6643fc5b88b7316ea081c2be8133079a3fe4741414596f608cc46483cd040e2dc439b800916ea15cc099814b09c64ae40a28e9882970f9c1fb8b790b9a18040a2c559137901c625890630eca12c4ada40618e9a02545be874917e62d043a78bed0ac601845e48071177a052c119814517be5a8c39990ff17aa15f40998e99066208720a5cbc9177a10d45f6865517e618a45be814b15de3c7c4e881eb066217ec1cd414b97da583401d821c80e31d343a78b410e922fcc04a8b7d00c22f249468bdf028a08cc21d8bed0caa2df45f98bed0c5227440f5803b0ab201c41cd960d15dd051618f857707660512030c74d012a2df43a48bf316821d3c0f081890766052c901806117ce2104558414b8e9a1d245f9874f03c2062404a8b7d20c22f7c5a083b30cda0c7c5f68563177a15542868ab1029615cc5ea94830e860f320a5cbdf0aaa1c349438fe51e062f9c39c8d84828b4b144e84135991208ca095c00905a9048e1278224803f271c00f8bc6812b0254464411d84d212746be40e18a3a0b5204dc3252dd902562b183c9012a03843a6874f0e761ce4119838b07020f241e383af0e1a026c08e921d2652111416a411d879204ac08e936b05a904761c083c9078e1c3408e927f06a2046c091412b87161c340a54123aa425414328411d862604ac6ae409b8246026c6d4811d02961c8a04dd0ff2572044c8ab809b03f5047608e8199032606d46b092b91a99048ea20814b03f5047616a936b2ee21c4c79340e1812a0b541e4823301c202541e487390ac61c3409a851d04f24a5423740e1812a0b5428e8009234102561e4873924ce0c941e380950e9a46ec2c5873b0e9e158c3a4870d05c64f6c25d840f01c254149ff40e1879246ec39c926709760c9438693db081e0e1417183c71b7e525c942873b2b2e0e541898399023a03841f685b31d962a5c8f0863d04024c04432882d024652cc26692a314c5048e23a83f707ce13441678d2b1ec1038617180e102b204aa08ed317069a0472070c70d27b60b8c0708d731d8d038625d80e109a22e4c11d40e188ea1cfc5ff89d6812b1d341e49497250a46ec2c583c70e721cec3a785630e921c3423f832524ce073c83093db024612ec22695970626083c04a91c1092e12640a296e5068e19e4a7694bd0b760fcc1fe873f083a)) (q (ReplayFast.packedGroup 6 0xf4a0d9c1b313a107de00f89d483d721a498f41db89ca04cc87941c387a23a120d9c2691085062e2b18d9681ff19cc07f414d81d647ea09ed51d268904ee19483270a160f6c32b41378ab22d2a084c63907020b0a082c48d036503fe0c4853881ef158c25c9045231204dc50689e50eae0dca073c0e71d2613a474c40e781ce4054277900081cf13a4941408984b2496201fc58b011203e407e84d709aa11d429581ef2a6608cc67f8bbd176a27141cd8129248e2f042bf814d203634fc74f8dcf176e06840dc96a3031600fc7f440bd8c22187c15c839e811314ac26b858b0b0e02240b380bd020a03dc07f89c7130a51dca2994330a52039a07fc58709ae02f408280f70112162c92384cb0212261409e80eb01fe15244eb8ced027504f61cc80f7027a273a084c34d038e51dca19854b02123c2a09ec98503b627c44f6837d2312194c3148ced294904162148105081e2a1c694949929ae19a4ac240f79a52125a05ec58709ae11d42c584c90113162ca5e9247002d009e02e8cf101fa02c4047854d004e2c4498b82ad28ee02f42c6842d2d8619249be85df130a125c1d98f0680fb39640dd8d8080bb084c783404d8ace158c00b93b5015e147425b81ef00ba0314009942f255e052c02696ed09be0304794404d80ba005c057856303de0314a178013255e052c0268001075a07ac09e807d096e14749da84d924ea03dc25b851d080a1b643428505215e09b404491dd06065432044cc8d2e2e022207bc40529de37fc83f82cb01ed0316a63801680fb005c03e80ae80bb005c25b851d26a2158c2ae80170ace02bc28e83ed073e154c9da84b703de0fc41f982c104f613940d5942f03ce0a8c10c824f1b023aec7808efb1dde03a406284210386081c3c187870f5a202c40087e500be1454a6984ab0b061aec02e865303ee0a5210cc4b7130a140c78580c12396086462f848719210a8e151887687ef1b6410c43f3879e439477743f1802e004c9a843ed919a005a1d3c3a70945076e4c281da85c314ac91688d11e2217c417043e58a5620a426e43df837618ea076cfb31a7e03b474f43d983ae04fa04ec1ef013902ce340868701650f366598ee287971c3c263853c8413097c22e4037806e082217ec03705f9028601b80a081ef00dc07b430b806e0c2a0f5c03703d50f2601b8c20834f00dc0d34173806e05ca00bc037002d0f1e01b8b66877700dc6c14103806e040a1dac03724850ece01b8bfe875b00dcb6d43a7806e47820c4c03703110e7e01b83ac873b00dc559439b806e2efa1cac03716850e4e01b8af0870b00dc4e9437d806e27ba1bcc03715a90d7601b8b6e86af00dc5bf4351806e2f2a1a5c03716590cee01b8c44866300dc5fb432f806e30ca18ec03718350bee01b8bee85e700dc5a642f1806e281a174ccd305f6339216ec32d005d0b3661d82cd13e102be28e8018811b00dc05782a7011a040a167c03725990ac6a9184b90cea167c10a82b0856b0b344ae9061187627c214cc3e1012204340c2802f20c244f49c49210852f2b7404696dc84d3007c923424f9e16158c781419798d2065c62a423b896a1d6a11cc6810d0e532a112c55917c5087601b8be0842737dc0ce8ce6842326bc54a83a1247a5a5c59b420fa4b2565c1d281c902e1081e01b916d16d9076e4eb80bb13d503b60a780ec829700dc0a541a5834a26ba09ac1db026908161e8870684030cbc1e841e18532494a0e7d1b906ae36cc2448fd283870d745f141af8cbe013c2f282e8819349640649596817304cc27a81c307f602e465541a5876a53ec820882e828314d415f413ba036404c22b8ffa806f00dc10240eb8b262eb407594a0826f02fc341803a814702ec4f04073aafa069201bc7550ac6007c3a9812f006e01cc09b813b17a623aca1d83a723ca52e49e58aaf27d62eec4e7872901464c4c119956d0d061ecc9f88bdc827704dc03980370ea6007c4a8812f0ac650ec1d391e529720c9423293cb1e2e4fac1d790c302824e745588bbd17aa0f7c5ef86832a8a04ec4e84141955a2f445dc83df17b61a0caa289cd02774ce41194137803e1d4c0978951006e1d5459f8b410ac650ec1d394b9064a119478b83af05ba2cf2039c037074e158c8f294b9279601cc0a09735245a4f2419d4073806e158c47540378ea6007c09b813b08f601cc4608037017e04bc119858107a2073a01bc01f0ea604bc09d823300e623042c0813708f60f4438580370eaa158ca5d8399035e00545ba81330eba3a0a039c01f026e04ec119870b0ea600dc32187550ac652ec1cc81af175e512cac1807310de439c097801503c22dd42bf90612406384411c924d10bd078600f8137027611ec1e882330ea604bc05f8e110af2073e0c38eec82771c2c3a9801f006e190c3aa856329760e640d78baf2896560c09b807310e6208c0978015039e04ec1a5901d0a6e2b620e7c753003e078209dc753003e230409787550ac600dca5d8399035e04dc00a8baf2896560c3168951017e38442ba843b02762b64189864f05f231f209dc753003e230409780bf1c2215d438580370c861d542b194bb073206bc5d7944b2b0604dc039887310461fdc09d823906fa22dc2e583fb277104ee903803680e704bc00a9663282e439423d80731182434c09d80bf16e901ce09780730a6e38442b88b74826f) (q (ReplayFast.packedGroup 6 0xc1c00a40d98d1e005206ac6930029034e5798ae915ca43b457140d181a237d457940d1934a1cac1f640cd872655d41a240cb86560b72061c5751025027e2b18690810b007c042408180f60202046cd49113501fe0bf935e80971b54025406f8ab201fa034c1bd07bd01862e9808c80b30f0c1d5405783d2005a029c01f0e7901461d28050802b00541348bf0802b273c0298b3f0d960f0400a857905f61564955405380ae08cc4e78053002e1474130823300a6005c28e80570e220c9447e818907ea078c25b804d09b60f9c944811f002a0bec2ac8aaf02ee0e840308bba80af2dec029801505f6273c2ac8cdb00de21748879059044e235a029c23300ae08cc029826900b2005c4e7405995be07bc12689cf009a5072029c01f002a0bec5f890ed1776014c4e78be50ab248ba00acbdd002a235411989cf002a52d41b891ed0aba12e417d805917da1aec59f8bf125c621bc3b186b311da2abc5dd95212ab2499a00ac0690432027ca5a855d00b22cfc51d801502664ab438780690eba070a04fc0590311005602c8bed00d22cfc5ce8015187d016602c83ef17b9016604f86cf00b22f7204fc09f17ba04840348bd3013e2cfc1e892ad17ba01a409980c3019643fc830826d1d05032e2b1809f07a24ab45ee80692bae09b47418563013e01a43a340c38266076c7428105085e43fcaeb80d8813f0864034c0bf17b9016600f971f0e79015e2b78bc680ab07343b840538ace012681e821500924e4425e80692401012681e8215025201a488c4047819a535a01ec325068500a62be833a800f4e2c1e68811000b5d441d19751000a0e649c5829b07c22d94048810d002200bc0c18185069e515c003858f09ae5dc48fd928d0e72112c0d38727005211745da8133166900a612f81a6800b4ae49c580050982330c0d080350b123962002d2b927160014662819907463332002d2b9032a06841d18e66800700a401e804701ba00f417282c10052011c079934d0082000c02b8049257203640028fd719163e246928e2d0a02140c22480531f6e58d47b34005808e010495c803d05ca00a49a6800524ee04fc03b94e71a06232418a4005808e00142878029004658fc16a405380a6015402c8ba0800b00f4014804701e64d340208049257203741608005191e10ac80140058082000c02b927b1f3238ec69b84491f8a030c04f8329066a49dc1918f69050a0012061d0ff1dfd027e27e8c932819011e0208049005207440238eff24f63bd203cc1f90db242bc16840478a1e01040e582d4807b00f402081d1027900f60238029269a341401e8f13008e010495c8e13031e220a01ec02900820a54b1f4029808e027c020803d05ca00a201ec0c301aa4d6c464807901860354065803d01a20104024832f1fae1024206850b172d00f60208049049200f419784031fad030e02480d301863bd2069c04101a6035e98a929505a9034e248924a81531a4c38080a880f3030c020807901aa034c138819305ca5bbc1cb832d2cfa00bc203896e813f030c75f40798082027c0c9802983ae00a406b80232d2e051a014c07900ee08bc01483d88327030c09ec0471d7d027e020813d0186064cb7783210e22010444184910926027c1509452813f124c681810b257203441ba809e8643030c0248ef4827b03e40e5813c852b008c93b4193818601040c9829503ae4aba14ac711112611c444141938186010407c81cb25c209140c982e521ee4c52122c01f048904f693b802301ad030e061804103a20a52061c70f008204f481a81d106424e2c22580c3290601241ac8e33286e1f5c7eb8d2f01f20dcc0c78f4486b3010409e90350122044c24984fd06b20dd21b9c98b272a223a18ac98b111e0f0443d413d8642010418a81d101aa422409e8eed065f231419788df077223e2197c8c5077e0ec4484432380a6015402c8cf51e3a2e8478743218082075c05f8315a1fe25ec9a240c381861542181cfe91b9e06e474f42f190a652a478642cb8d0a148c00b426dab9a09b215cc57f062909fe1e4832e80db09fc03642ad8df24472151c5890d2108ae07e822a8337066c74041438286107a14ac091220109b65408c3f0afa30b2130c08905a9096605f8016847b15644cf421b8b760bd210cc03b034b06944e442138c52189c178420b8c9a49441db802e815b15c405641a584d226f41c289d5034a26941058dfb133d082e13489d509ca082c711857b0431082e0d289a5137a09a44ea86c9235621bc81f848504161a9c85a420b8416272c13489d50d9206944d289bd235621cc32d8261070a084c4e2891b043341844e34213857e082e0d289a5137a0e1413489d50d9246ac437876321ce21cc416887104f6196c130887f11061c2425891bf138a2bd44e685970c5e1afc92e882b12d245e42a9843f087a271c19183210eb650443d483e70b3a168c11e820a834b09a44ea838509ca26f410389cb1c4612c40d289cf2cbe0bfc43889c504262bd44e685970d7e086c4d7421384d2069410389cb13aa273cb2f886f0ec640fc1c289bd11a6267a0d2c26909ca081c71181a504d213941038e23139627541c28219042602b210cc38504d2275410389cb060e12c42728e230d920e64b3289cd0d7e43ec109c30510bd06964ea89bd059e06944cf4207840e41840a089ce840f24f40d941418282) (ReplayFast.packedGroup 6 0x9fc1e480288013001c06f8009262a49dc0158023022e1b6429e4009801a002403e8232801b0024003949701be4e2c07c81e72ea25d740f8814902de491c11980f3001a0b6c022400d846639640798ed906a60f541728ec08013001c2c58563003e0024ba89289000e03e47c1823301f600dc01a4009803e08cc004811d07a2158c00680df064a4f8c00f8563046603ecb5180368013158c00380df02c24c5493b8009022a1444a06801f04660624150830d084a2f8a022cf01001e39646738ed91df637dc2758045027208fc0834037846600dc5ac822481f72574aeb82cc81e733ec77740dfa0f231cc003823318da06f40df8c6503ce316a003c233000e1c4438683d11c6d00262a5909b12f5001e16a8233000e11a431c400781c2001c07982d50996499c36a823301e64ae416a84cb2716135c6a8858508ea3c542a5800905f90056295800a800f001c16a4009802a0552003c0f3257208cc07d81a5000e0e7c09a938b07a2002409082450762047c06f40fb81e64ae409a851d0032164400f83d081e70384091858f0856048c9c582792d4614ac0d29597046604d41748f15075e267c0a980fb0b2632fc00f82850512257413e80f303ee1cc4439882d05fa2b2419784750b960f9c2d089cc82a709e4b5182331e2a03cc17e90db00c9048e2b182331aa210ac00c40f383123542069c2eb01e6048c069839281e7054c0bd406981e601a46b181b51cc10476180811c84270d4424f839a83ab060c005419b833650520e9c0bf0309032605f89ca81771c4c6d440578b164f7a025cbe30ab2155c18e40158466095c1f7855b062d002e13587112b2e0e9484c80bb0312047c109837324a20324005938b00ae0f5c10c808300960af42dc801480af09ac1d283072131002e05d8189023e0e9410992510192158c113821704d64264acb87110356074c0ea817502fa0da4130826d2e9249fc26b94c70d16015c67682fd0015084e05d818902fe051c06e804b07b20982025c26b074a426402583d484230e9404481ff01e102ee1d2836d011202ec0ffd75b2abe059c93f40bb874a03c41b640a38176084c05189dd05be27920f5caff2716365a0dcc173034906be9f981a4833723846c940a9994e02a40de890301a9006e08f801b035d03fe0cd82e71b9206e474c40f79f823642079c069036e06fc6ac40cf846602fc13f80cf059a156c9468c00819f02fc119857f091e09fc2ad82cc819b0334167839d06620e54b468356819b052c0c4852b073e0b3c2b180550466033407989bd04b2005c468920516ee23bc25b86d3229a156464180ce81e703cc0ff8ab481e7062436d825d01e627545a280f7104a2f8c8a3855903d503ce3299673135e096400b82111675033e335853d0d720b24067827304365792066c05501fe43940798629059e0e7c7be973b243e166c06640ff81e6015456c8293059e43941cf8f7c80ab08cc134837100aa0f3c07f80d1047a23542b18189064a1c441d7822111fa005a110c629133e27544e589af11fa096c36594ff1c463d0483490c50b9608844e286d107d655c4a329578847b03fc0c4832501a21c4417c88fd00ae267a07fc32501a21c4407983af079a003c17c8a9529fe21bc3b183a7017e5cbc47e823d06ee03fa1d3c05704610a4e17c8a9a80ab08cc1e2829300aa015c4de4055878a052c0c480550dc90dc6149823306e20f141ab4371846609a41d38189070a005c11683ce85270fec134833107fa097431683fb06e209a41d782330ca60ffc10e829306a210ec167934a85270ffc10e865308020e6c149838488030dc4abe83ce87ff0dc412c820687fb0e741fdc26904660fec32983af11ca07fe54a8371059e07fa1fdc371029606242b1839f13aa05cc12c8be30da6445c0e9841287e70fecb8d8e970bd10fc611f876c87df5b3c01b4015ad4a0052151c2a3002908ae1158014816702cc00a414d829a0052026c67300990e9e33983a6847308e400a41af835e0052107c20f00290a5e14b80148383070400a40eb81d6005204fc09f00290c16182801485b30b6400a42ef85de00520b8c17100290fb649e8014812f025c00a43dfac0e0052137c67304dd08c6339823080ff01fc00a43db8ce6558200dc01b0029012e025801487b314b400a43d787ae00521e6c6730b550efe21b801485170a2c00a430b861600521dcd12500290ede99a801480df19cc03743b18b5a00521d6d4750029019603280148757506400a43a38d2e00521d0cb0f00290e5e589801486fb2a8c00a4375957200521b9d64500290d6623c8014868b1f3400a433baa7a005219ad43900290cbe8c98014865b1bb400a41f383e60052195d15300290c261848014861f0c3c00a4329a4120052191c6732ac90c869798014862b13c400a43138ebe00520d4c1a900290c1e4c1801485f75a8400a42dda6be0052168d68700290a868d9801485230a4400a429592660052136c5d90029097eaa380148493542c00a4227aa2a005210cd4cf002907a69fa801483b74f9400a41d7a76e00520e8d1af0029070e8aa8014834f40bc00a41998bb600520cac5ed0029062633981888327179400a418f8bc600520c1c757002905fe344801482ef1a1c00a41478d02005209fc665002904f633180148243198400a411f8c820052082c63f002903ce339831281bb)))) (q (q (ReplayFast.packedGroup 6 0x4d2203dc051034a007493492130461019e02982330afe417c4378763075e019c2a9807f010a0e6403d40858e3201244e6407b80a608cc4d781330afe014400e8a291d3d019e2bf905f10de1d8c43888050f9e21cc41186c90ca618a438b83770d361a744d7813309e64bb427a8417048644c2029c9c900a3014c00e80510a4a0fd40f7824c80a7019c05f805280cf08b4028c05f01920e1402882330af20bfc32981b3001608dc4cf872d10e630f44e889c505da159c02489731399017e13489d480a309a409781b30356032400583850c5200743298055046254e41cc89d1294a15d429b89c6803b007c03d807f00be007411982b513920e142b1804903ee417c43a879f10de1d8c43888050d92062429581a5139a1c641cc82bf0a6a12c42b584330876271c02889af187a02e4042405180ce0a94028407b80be007411982b51392158c1c2807b009207dc683905e80f7017c00e8233056a0e141e9906113aa3d444e5401d93aa007402f856303120694192871100f655b411180850422163a042c235134a158c0c4805f034a0c943888385243e088203dc5630312194c02f81a5070a0e641d289c9133e14ac4e58e230d56021457b89c480bf062429280a3137a275402f8563014a26bc67c86cb063e21c43e784b709ba1dc40af812d06b60d7c23e82d503de05aa02fc18913aa194c29280bf0ac61b6c11984e5070a1c0c61e80a3137a01ec1e8888310fe272c4d784a91dd631ac774857919f21b2c18f92b510b61c5402f886f1092252413182650476201a051c22d031102169878653070a0adc4e6407f87a6418417e407b840e061a035c0052615016e002818680af0d0c18d82dd064e11ac33d80030efa23ec01d404387e617a474684eb200900d60b3955e80570944125401587020042006d4c50f920352002c4b90aba47ec0068005251a548c01596a3014e03ac22880572376162c26d83f9033201fa006c015001a00d42ae852b028900d6002801523764a3400a800d0aba47ec295805b187248fc17195230c260fe437482150b5d00768308140802b003405f88d503710036830800d04d2005412c939707a5005605f800520c208cc0019315295e00540c48010802b0624006800307160e0405f80052dda00fc08c4011860635bc0088db8801b418400280bf034a00ec00194af262a08cc0c4800d11924634864401183763a12006c0bf034a00ec04283d0800b02fc1348035001a00548308003269a44f490883df0aba548c25c91fb000a06bc185839f053a5b12002d061002a000c89e800d0aba164c8fd83352a464d341ef921104661c3c03581d5003a0d3c6a094c928b6004465680050412037c79a4011802a00348308003227a48442ae85932a4601ac0ea801d269a08cc1668010803b000c1da938880230f7c2b1952323f627144cf833508ba516c141400da0c24a341e98015006a000c83082d5008602449a682330022158c26a801d001a3442008c0030e1e548c2c9801104460622021c03520c2005400182d501224d340219111034a56b491083cb021a15743e086eb0311010e830928d07a600d42ae80030702418400a91ff00f64d3411980d72a46103c0218855237a07ec65c8483037a06dc0678e6680870a640014035814e5a8a00ac0350256010c11980d70316035c0198639035649aca9182d501ae00cc1d78639006a4184074838b00d6005407784cb09ae46242a4963b0a56184c16180a3042a16d2077c0d70c72548c074806b03020ac200ac0d7002a03a631c81ab034a03a405d8b5b06c100d606b802b008608cc01a80328087035c05381d8806b035c31c81ab0056418416a80ef0ac6060ca91947b01e639f407a804301d20b0c0ea82cd04fa07dc4e3899f2c8e1c1432c803509420a1c140828d10e653740d683e318ba12046de40f58056022c00883d103aa4a341f440f38c7206ac015926a81df035c6cb40e98c7206ac88881a51c8a132c08685a481bf0ae45da40d78aba0b540b280d729ca182a053c25902fa081a03ec3c307820de2003c187000d01a62ac855b176d018e1e3813705e5014e0c38002808b064c0c7804e8087566465481b1036a326201ac94111b500ce034819a805700ac46487390aba0532015c12100a500a676a83191d95008e2c4809c80133bb400482331192531c00b81a50c46388a004c1ab0007001c00480031dfe162c78540038012037c01580031df203a40778d7d27163392001c0350052001c00480330006008c0b3834d0086339477c806310023c2c0c48e79049d008e01a8007001200cc0018df300461dbc28d88090f16010c0b081251ca9010e0148009000e525caaf8ecd047e0dbc76b4023801200d401480070066008ca4b91bb0086557c0f884591d9a3be407c8d7d1e16339400185631ec2093c4ea8163014e3b5c1f887768087143c001816102da395476b8f0b0dba158c0c48f092512138c77c817f1d9a08fc8af8c1d08fe48e477a40358012055c0a88df325723952015c00908423be2014c007001200cc00186db0052162c0c18eff1df210840158ecd01ea19dc78486f51dae057411f876e806700cc0188df3069a3392001c043000635f2015c009000e00a477c858b1dfe093c0c185630db60f6caaf814902c2059c72a8df302b63d840cf82a71dc500a60048f0a8047002400f8f0a801b) (ReplayFast.packedGroup 6 0x4400a800102ce0cf40018189001e07bc0b5847c803f004400a80010ac6007c01b858b02ce000c0c481ab001e07bc36984b70a0a01c4933810b03ce033491682e1229a528c105813b04823c4201bc0110063000c017c0e1001d0046000801f005e005c11990ff002a04342b181890db600ec2c581670a421304a4b80052abe54149a78039067a49ac07f8355006e004411780411a4a3a0c7f08fdb1f123eaca588031029e10841b340398002007c0178017002a043401d8005030a0264a82805b04220c94a4b94bd0a42162c0c48c6721fe158c5d383d500720aec01f8047176a117426893f70085011e0008563002a007c017801718ce062401d8521292e016c1928211000a54140868185013200fc8dd83e1297a2e9c1ea8039081e162c0f1823321fe039c02594ad00c5010e000801f005e005c01d80052a0a525c2c5818900b6084401e8ea7043d00fe23a920109a253b410f93f7274100ee000801f005e005c00a803b000a1dd201dc001003e00bc00b8015021a01ac0008563003e00bc00b8233007643fc042403b8076000400f802f002e08cc87f856307a246340d78b9e8077000400f802f002e49ac00a810d046643fc0028185012200ca017c51d005e004c16a402f80021dc40c44015800200540c4800f0ac623ba011cedb1dd6067c6f54015800200540c4856307ca000a00ac001004600142c58563003e0624017877109ba05cc001950520f6020c048801524d601f42f594d7040100560008023031200bc3b881730006162c2b184dd20f602440029505010612f49a7949700b608cc88a801f071e03fc00a803707b61584157804b0782018a017c0010312008c2b18013000623bc00740238002158c00f8023046600bc0028007007600fc65681fb24d60e1c029822d00b100fe0008023000a001c01d8563005e0f84633823301164e2c74d8185019601ec01985b1077500ee0c48000805f000c011c00f0002158c4778188802b000c00295050466016c0008563003e49ac1c380ff06aa01b4008c0490ab2031a004c3cf21ca0022000c04d002a001400080230466016c001871104d24374a82810d0eea00bc0488d970022059caaf838107aa03c4a5e91bb17c600e4a63803f16b2103c2c68d3f0086159c3904039808e0daa011c04d001e12dc03882690045003e01c8016800309a400780010045003e000804d002a0014119805b00061c44134800b21ba5414086802f013202446cb8011014e3a740b3955f07020f541c5800f292e04bc33b8169053e01bc2bc901f0b4e4464050833f042500060268015000a1b6c01d871104d20144119800321ba54140868775005e02446cb801102ce557c1c083d50716068c295800f00020b04093858d01da3d3426786f080a3005c04e86e4809b005495c940904d2147456f858d03de0934026403b80b61dc401d4023802e0134a0e40158046016c01d805103de093400a802300b609a402640518046016c56f803a80471c4401180510466000c04a8055070207aa02ac0510006025411980230285014600a8023003209a4054804c804709a400a80510356022400b805500460394369804c804709a40288017002a004c011804c80a3001400195050026525c119832500a200441c0927f2dda07fc1a4975f01e204c42ee821e80a30c940018013046600542c38711000a24e407c975d012209c493f8347075249f41d283232ac616e402840158b26163400a801303ce000c23680a9039a09a427e84ff092e261407288c0802b164c2c68015046602fc6fa80bb059502fe119851d007502ee0f78089064a09bc3e482f0802b05bc0d5805b0006525c8dd93830c9200541bd40b9a31a0812056c05303f502a62928172814f3a446e281bb202502960cb8c7081474abc1674085821200ca03fc2a9195901f638f81e5033e068465e407b81760d8202dc05b000501ce02f82ce80cf57ac185405f84920f3a02cd0ff2605014e8de81b7037a03da028c0a901a9012603e834b077a0d7200ec385003a01240d280510016060c08f81da80a3014c024805f000a1fc40d2801d00b2019c62687c510de439c02890c51392271425882fb08661502033c005139600741df81830092014c02f80050fe2019c364807280b3012400e89a500f60efc02889c900a608cc02f805910de439caa189c480f7017c02982330786267c31b8049000a1fc40d28c4d25be21cc41689d10d764ba44e589c90aa60bf4258807b0186271a03dc01d020a1c4409e92032b5611040d489cd03e60a52033c0491391014e02481a5003a014c0338183041e267a033c049034a002c4cf4053935e00140298067003a0efc0c1805f0d9601244e489cb00e7271425891bf102a201418a40678092343402f405393a2014402f863704f6001402481a5003a27242fa855305fa014c1cc956d134a43f4439825f134a1c0c00e89c70876428c19d89cc80a7017c39580050092388cb2794a500e619644e34051800a272a024c8cd00be00741f69230803b01440d2801d0092014c1e28231001602241b14053870a01440d2925900a227240d2826913aa012400e82312a720c941cc962d1396388c17f80ad0c0627142a9885d010901261c2826913aa014c31482330afe417c437876300ce028c03d83990e321c744e68553009201fa051c23300a20074b3e89af187a)) (q (ReplayFast.packedGroup 6 0x24001800101aa005400b8321064a496400d8346802f002400580150002004406a80130032000c1928347002e006eb7880052a09005e000801103ad0056000801101aa07b40f780448027004400c800900020c94006801a80230044000801302da060ca1a4013800205dc0a3800300121c4411c817f0b160064009907b0ac61372009c10100320024001808902ea071c192927f00560d1ca62838705ea07e401640118032002400180010022004c04481c7072e034419294ab068e21640468253033a158c08740138032000c00980090e22000411981d50ac6162ca55800526e6555408d8695002e0d6400a40118022007e000949700370fb494240118022000a00cc0030032004600980108033000c0b39383021a004c0048001006a525c1d08269000a55540c2822f01320edca6380190ace034a00cc0050002000c086816700264e0c0c28099297a08cc0f48015803e03fa004c2690006001c00980c500b5001e13480030012158c00a8233012a050c0028015000649f40048005002a001c000856302e10056004856315be003a004c00909f6003a004c233002a000c00492b9021a00cc00bc06b000500560018009021a01ac1e8800900064ae41198381000a0bda004c0030002002400a82d903060efc182828b046643fc00b802119ee55141d683d4802f000c00082d9051643fc1198711271602b200ac0090006002c00b9329295207ec00a82332432014a00ac0090016005c0019329295232b41c383b526620c943888179002a0064257858e8033003c00082d50a4e13dc1568da306520ee406d40158016000c99494a9195a0ed400a4017802e002400c81fb0006002c93f8387076a08cc00d809100a6000c08981d300b1006e03f823280330024005927f00060ed4a2994a900ee0054119915700650056001800f02ea077c2c7851709f23f32004c01700b5000e00480030ac6005400bd28b001d00560018563002a006cacb8269001202e2001c0150002047c0048003027e03741a2809f004d000e00a80010036565c134811f0032005c1e781d12c92000a00dc0150002000c0f681ef0046158c00d40238006003c004928a802f005400480010756006487280610321005600b839f064a005408180230012000c0079549039a07bc015928b03da07bc00480010b1211dc0068d4b01a9008e004802928a6005c1cf800323a60b5400784f902b1005e001800f0012005c0578092802f005495b82cf0006000416c8269001207bcb7686b5002e069c1e7881a802f000400182d900125bb40f681ef002a4adc167800f04d2005c03a8587265607340f3832b2a220e8a00cc009079e43949494015802a000416c8002802f0f3c167881a802b188430f8001002e005400c8023004a07bc0014025801200941cf838304e200ac13a80230c361854000800303da00bc3e480d8805f0004942804f065a0d1c0ca96f08057531418840258046009400b861b0c2a002400080a300ea00ac08082a28057000c01180092dda1adc358861b0c2a00042b1809f001e161c0f69511012e352c282402581fa494a011c0170012008c012881128a6077400140258046005c30d800900020e7c1c1827504ee00941a3802b016a01847a38291052e16a42b1957280570024014c2790ac632c2012c023073e09c400b80150c42186c30f861500124ca4acf81fd02220acc3f482c501a2000a011c017002a188430f80010033002c124826921c9005e0048269002e008c012838924fe026c99893290126063400c4025800209a400b86210c36187c30a8009079e01cc13982d3013e0b5a011c6210c3e0004005805e802f0dfc1e78267073d005600480150ac61c1c2c580032512003a00ac0030012005401187070c42186c30f861503de044402e40158c36187c30a80090002027c155809700064a4c12a800f03da07bc342828f0fdd002600480030ac6003c9da8001002a00640f780170036052a00bc003119a003a00ac4d5001300c40b3800104d2005400b84b705b2426c00480fd005208aca3b80b70162147490294c701120094047858d0182073428281c30d5a0dd487280b3039e0ecc08787e0805300c4014858b02ce00041348015002e12dc00480fd0252020494085e103c200aca2994c7039a57d408182cf1db64394184837c805702ac33f82292a3d00a600a8269283a005a00ac031069a0026018800300020024032800f03de188430c8443088e12dc075850b0b160f742f0820d040600ac12382908013000c004829b066e029400a81d9038a0b52004c015000200bc16c826903de00dc01c8ee102ce06ac0008ce31af63b2c043803b1daa00a411f836528560734160897100124d6c01e403b9d960ccc99894471b460b3c75e9549058e034201cc00f006e059c00082d9286a1474453802f002a16340bb817f028e00e401d83250672015a01dc00105b250d40f7800f068654649024039801e000413482d9054216cc2838f29039a0e444604037805e00540b3800f03de00dc01c803b04d20d0419b833d007e12dc93386d9001d00fe000839f079e4394004827b061e321c6da8fa91a463dd47b281c50822038c0fa8fde80770004033403980020b44a9240378682003c25b83f70e2202f2017c8a7003f01a410e85570735005601781cb0023531c00740018022000c00780e1003e) (q (ReplayFast.packedGroup 2 0x724000826907aa07541d6400b8012000c00281c9070207fa002c0150202004c00880190012000c0008269002e002c192927f00560d1c0068387027e00140bc8175038e003c165807905e9001600480190026005c0088001064a00341a3800500020024005955503ae087a00bc00107d9005600980110032) (ReplayFast.packedGroup 1 0x7400380090e22000c000800503920e041c5838d003e09a41ea800b001a49fc01e975103820bbc2dc94ed062500360048003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32995 : (runProg 6 (evenMask 217) (s32995,get4 s32995 0) p32995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h32 h64 h78 h90 h91 h96 h104 h106 h111 h112 h115
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s32995 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,Z7823,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4880 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1796,Z5662,Z1796,Z1796⟩,⟨(R u53 Z2726 53),Z7075,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1084,Z5053,Z1084,Z1084⟩,⟨Z1978,Z6520,Z1978,Z1978⟩,⟨Z2894,Z7261,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z377 68),Z4398,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1208 u32 32),Z5259,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2230,Z6806,Z2230,Z2230⟩,⟨(R Z3104 u122 122),(R (R Z7391 u13 13) u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z645,Z4714,Z645,Z645⟩,⟨Z1476,(R (R Z5520 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2421,(R (R Z6931 u13 13) u64 64),Z2421,Z2421⟩,⟨Z3384,Z7648,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z4933,Z917,Z917⟩,⟨(R u4 Z1836 4),Z5723,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),Z7132,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z237,Z4108,Z237,Z237⟩,⟨Z1110,Z5112,Z1110,Z1110⟩,⟨Z2034,Z6721,Z2034,Z2034⟩,⟨(R u57 Z2921 57),(R Z7292 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4455 u32 32) u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u57 Z1253 57),Z5300,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2271 106),(R Z6847 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3200,(R Z7433 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z672,(R Z4765 u78 78),Z672,Z672⟩,⟨Z1520,Z5558,Z1520,Z1520⟩,⟨Z2583,(R Z6970 u64 64),Z2583,Z2583⟩,⟨Z3467,(R Z7684 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u4 Z989 4),(R (R Z4979 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1900 117),Z5814,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2783 117),(R Z7170 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z303,Z4182,Z303,Z303⟩,⟨Z1129,Z5157,Z1129,Z1129⟩,⟨(R u121 Z2123 121),(R Z6747 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2999,(R (R Z7331 u13 13) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z541,Z4490,Z541,Z541⟩,⟨(R u90 Z1331 90),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2321 u13 13),(R Z6883 u64 64),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R Z3260 u111 111),(R Z7468 u104 104),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z728 u13 13),(R Z4818 u78 78),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1572,(R (R Z5597 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u115 (R Z2660 u113 113) 115),(R Z7023 u104 104),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,⟨Z3538,(R (R Z7756 u104 104) u111 111),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z5004,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1947,Z6132,Z1947,Z1947⟩,⟨(R u117 Z2834 117),Z7193,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z334,(R (R (R Z4318 u32 32) u91 91) u96 96),Z334,Z334⟩,⟨Z1167,Z5233,Z1167,Z1167⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6774 u13 13),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R Z3074 u64 64),(R Z7358 u13 13),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4590,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1403,(R Z5479 u91 91),Z1403,Z1403⟩,⟨(R u112 Z2377 112),Z6907,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3325,(R Z7528 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R Z757 u111 111),(R Z4846 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1700 65),(R (R Z5630 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u115 Z2697 115),(R Z7053 u13 13),(R u115 Z2697 115),(R u115 Z2697 115)⟩,⟨Z3596,(R Z7788 u111 111),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R (R Z7831 u64 64) u111 111),(R u1 Z11 1)⟩,⟨Z877,(R Z4899 u78 78),Z877,Z877⟩,⟨(R u115 Z1803 115),Z5677,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u53 Z2732 53),(R Z7079 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4027 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1092,(R (R Z5060 u32 32) u96 96),Z1092,Z1092⟩,⟨Z1995,(R Z6589 u111 111),Z1995,Z1995⟩,⟨Z2903,Z7274,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z402 1),Z4419,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1215,Z5267,Z1215,Z1215⟩,⟨(R Z2238 u111 111),Z6820,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7395 u13 13) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4734 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1484,Z5529,Z1484,Z1484⟩,⟨(R u112 Z2496 112),Z6937,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3412,(R Z7657 u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u115 Z947 115),(R Z4952 u91 91),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u68 Z1853 68),Z5730,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),(R Z7136 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z251,Z4122,Z251,Z251⟩,⟨Z1117,(R (R Z5118 u32 32) u96 96),Z1117,Z1117⟩,⟨(R Z2052 u48 48),(R Z6728 u111 111),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2928 57),(R Z7297 u13 13),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R Z4460 u32 32) u96 96),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5309,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6860 u111 111),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3209 u122 122),Z7442,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z678,(R Z4780 u78 78),Z678,Z678⟩,⟨Z1535,Z5574,Z1535,Z1535⟩,⟨Z2602,(R Z6989 u111 111),Z2602,Z2602⟩,⟨Z3488,Z7701,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4985 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),Z5833,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),(R Z7176 u13 13),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z315,Z4199,Z315,Z315⟩,⟨Z1137,Z5190,Z1137,Z1137⟩,⟨(R u106 Z2164 106),Z6755,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),(R Z7338 u13 13),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,Z4499,Z546,Z546⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z5445 u91 91),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R Z2342 u111 111),Z6888,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u112 Z3293 112),(R Z7475 u104 104),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z734,(R (R (R Z4829 u32 32) u78 78) u96 96),Z734,Z734⟩,⟨Z1595,(R (R Z5605 u32 32) u96 96),Z1595,Z1595⟩,⟨(R u115 (R Z2665 u113 113) 115),(R Z7031 u111 111),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,⟨Z3547,(R Z7763 u111 111),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z5021,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,(R Z6236 u13 13),Z1959,Z1959⟩,⟨(R u117 (R u115 Z2844 115) 117),(R Z7199 u111 111),(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4334 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1175,(R (R Z5239 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2194,Z6781,Z2194,Z2194⟩,⟨Z3083,(R Z7365 u13 13),Z3083,Z3083⟩⟩,⟨⟨(R u68 Z586 68),Z4610,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5487 u91 91),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6913,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3351,(R Z7558 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z4851 u78 78),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1718,(R (R Z5641 u32 32) u96 96),Z1718,Z1718⟩,⟨(R u115 Z2701 115),(R Z7058 u13 13),(R u115 Z2701 115),(R u115 Z2701 115)⟩,⟨Z3635,(R (R Z7795 u64 64) u111 111),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R (R Z7839 u64 64) u104 104),(R u1 Z15 1)⟩,⟨(R u90 Z895 90),Z4904,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1818,Z5684,Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z7098,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4070 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1098,Z5071,Z1098,Z1098⟩,⟨Z2016,(R (R Z6672 u64 64) u104 104),Z2016,Z2016⟩,⟨(R Z2909 u104 104),(R (R Z7282 u64 64) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4428 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u96 96),Z5283,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2252,(R Z6826 u111 111),Z2252,Z2252⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7409,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z664,(R Z4742 u78 78),Z664,Z664⟩,⟨Z1496,Z5534,Z1496,Z1496⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6942,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3418,(R Z7666 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R Z4963 u91 91),Z970,Z970⟩,⟨(R u68 Z1864 68),Z5751,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),Z7154,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4140 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1121,(R (R Z5124 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u57 Z2095 57),Z6738,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z7303 u13 13),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z506,(R (R Z4465 u32 32) u96 96),Z506,Z506⟩,⟨(R u90 Z1316 90),(R Z5423 u91 91),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 Z2285 112),(R Z6870 u104 104),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3234 u64 64),Z7448,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z712,(R (R Z4804 u78 78) u91 91),Z712,Z712⟩,⟨Z1564,Z5585,Z1564,Z1564⟩,⟨(R Z2609 u113 113),Z7002,(R Z2609 u113 113),(R Z2609 u113 113)⟩,⟨Z3498,(R Z7727 u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3859,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4990 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z5871,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R (R Z7182 u13 13) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z322,Z4218,Z322,Z322⟩,⟨Z1153,(R Z5213 u91 91),Z1153,Z1153⟩,⟨(R u106 Z2171 106),(R Z6763 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u115 Z3027 115) 121),(R (R Z7347 u13 13) u104 104),(R u121 (R u115 Z3027 115) 121),(R u121 (R u115 Z3027 115) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4506,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1347,(R Z5455 u91 91),Z1347,Z1347⟩,⟨(R Z2347 u111 111),(R Z6895 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3301,(R Z7483 u111 111),Z3301,Z3301⟩⟩,⟨⟨Z742,(R (R (R Z4835 u32 32) u78 78) u96 96),Z742,Z742⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5619 u32 32) u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2680,Z7038,Z2680,Z2680⟩,⟨Z3583,(R Z7768 u64 64),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),Z5028,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,(R Z6280 u13 13),Z1970,Z1970⟩,⟨(R u117 Z2848 117),Z7223,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4355 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,(R (R Z5245 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2210,(R Z6787 u104 104),Z2210,Z2210⟩,⟨Z3087,(R Z7373 u13 13),Z3087,Z3087⟩⟩,⟨⟨(R u68 Z592 68),Z4638,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R (R Z5509 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2413,(R Z6917 u13 13),Z2413,Z2413⟩,⟨Z3357,(R Z7577 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4858 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u106 Z1746 106),(R (R Z5649 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2707,(R Z7064 u13 13),Z2707,Z2707⟩,⟨Z3671,(R Z7806 u104 104),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7849 u111 111),(R u65 Z21 65)⟩,⟨Z903,Z4920,Z903,Z903⟩,⟨(R u4 Z1828 4),Z5706,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R Z7117 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4080,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1104,(R Z5101 u91 91),Z1104,Z1104⟩,⟨(R (R Z2027 u104 104) u111 111),Z6714,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2916 57),(R Z7287 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4440 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1233 u96 96),Z5289,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2267 u48 48),Z6843,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3180 u64 64),(R Z7428 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z668,(R Z4751 u78 78),Z668,Z668⟩,⟨Z1500,Z5551,Z1500,Z1500⟩,⟨Z2560,Z6946,Z2560,Z2560⟩,⟨Z3427,(R Z7679 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z4970,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z5793,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),(R (R Z7162 u64 64) u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z281,Z4158,Z281,Z281⟩,⟨Z1125,Z5135,Z1125,Z1125⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6742 u104 104),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z7316 u13 13),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨Z517,Z4470,Z517,Z517⟩,⟨(R u90 Z1322 90),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2316,(R Z6878 u111 111),Z2316,Z2316⟩,⟨Z3244,(R Z7452 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z722,(R (R Z4811 u78 78) u91 91),Z722,Z722⟩,⟨Z1568,(R (R Z5592 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u115 Z2648 115),(R Z7008 u64 64),(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3528,(R Z7740 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3866,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1023,Z4999,Z1023,Z1023⟩,⟨Z1937,(R Z6017 u111 111),Z1937,Z1937⟩,⟨(R u53 Z2820 53),(R (R Z7187 u13 13) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z329,Z4238,Z329,Z329⟩,⟨Z1161,(R (R Z5222 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u106 Z2180 106),(R Z6768 u13 13),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u115 Z3039 115) 121),(R (R Z7352 u13 13) u64 64),(R u121 (R u115 Z3039 115) 121),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4540,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,(R Z5473 u91 91),Z1363,Z1363⟩,⟨Z2358,Z6902,Z2358,Z2358⟩,⟨(R Z3312 u96 96),Z7503,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4840 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u1 Z1668 1),(R (R Z5624 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2690 u51 51),Z7048,(R Z2690 u51 51),(R Z2690 u51 51)⟩,⟨Z3591,(R Z7783 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3959,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1070,Z5035,Z1070,Z1070⟩,⟨(R Z1974 u104 104),Z6388,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2880 u64 64),(R Z7245 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4367 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1186,Z5254,Z1186,Z1186⟩,⟨Z2219,(R Z6792 u64 64),Z2219,Z2219⟩,⟨Z3098,(R (R (R Z7385 u13 13) u104 104) u111 111),Z3098,Z3098⟩⟩,⟨⟨Z639,Z4682,Z639,Z639⟩,⟨(R Z1472 u13 13),(R (R Z5515 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2417,(R Z6923 u13 13),Z2417,Z2417⟩,⟨Z3376,(R Z7604 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),(R Z4873 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5654,Z1761,Z1761⟩,⟨(R u53 Z2721 53),Z7070,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3689,(R Z7814 u64 64),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R Z7824 u111 111),(R u1 Z8 1)⟩,⟨(R Z859 u113 113),(R Z4881 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u115 Z1797 115),Z5672,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u53 Z2728 53),(R Z7076 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1087,Z5055,Z1087,Z1087⟩,⟨Z1982,Z6556,Z1982,Z1982⟩,⟨Z2896,(R Z7262 u111 111),Z2896,Z2896⟩⟩,⟨⟨(R Z384 u104 104),Z4406,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1209,Z5260,Z1209,Z1209⟩,⟨Z2235,Z6809,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7392 u13 13) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4719,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1478,Z5523,Z1478,Z1478⟩,⟨(R Z2426 u48 48),Z6934,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3385,(R Z7649 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,Z4934,Z938,Z938⟩,⟨(R u4 Z1837 4),Z5724,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7133,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z248,Z4116,Z248,Z248⟩,⟨Z1113,Z5114,Z1113,Z1113⟩,⟨Z2040,Z6722,Z2040,Z2040⟩,⟨(R u57 Z2922 57),(R Z7294 u13 13),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4456 u32 32) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1254 57),Z5301,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2273 112),Z6852,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3205 u122 122),(R Z7438 u104 104),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z675 u13 13),(R (R Z4769 u78 78) u91 91),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5562,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2585,Z6978,Z2585,Z2585⟩,⟨Z3470,(R (R Z7686 u64 64) u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3830,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4980 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),Z5815,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),(R (R Z7171 u64 64) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z304,(R Z4194 u91 91),Z304,Z304⟩,⟨Z1132,Z5168,Z1132,Z1132⟩,⟨(R u121 Z2125 121),(R Z6748 u13 13),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3000 57),(R Z7333 u13 13),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4491,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2328,Z6884,Z2328,Z2328⟩,⟨(R Z3261 u111 111),Z7470,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z731 u13 13),(R Z4820 u78 78),(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1573,(R (R Z5599 u32 32) u96 96),Z1573,Z1573⟩,⟨(R u115 (R Z2661 u113 113) 115),(R (R Z7024 u104 104) u111 111),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,⟨Z3540,(R (R Z7758 u64 64) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),Z5008,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1948,Z6156,Z1948,Z1948⟩,⟨(R u117 Z2835 117),(R Z7196 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1169,(R (R Z5235 u32 32) u96 96),Z1169,Z1169⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6775 u13 13),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R Z3075 u64 64),(R (R Z7359 u13 13) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4591,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1404,(R Z5480 u91 91),Z1404,Z1404⟩,⟨(R u106 Z2379 106),Z6908,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3331,(R Z7530 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z758,(R Z4847 u78 78),Z758,Z758⟩,⟨(R u65 Z1703 65),(R (R Z5631 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u115 Z2698 115),(R Z7055 u13 13),(R u115 Z2698 115),(R u115 Z2698 115)⟩,⟨Z3599,(R Z7790 u64 64),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R (R Z7834 u104 104) u111 111),(R u1 Z12 1)⟩,⟨(R Z885 u26 26),(R Z4900 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u115 Z1805 115),Z5678,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u53 Z2735 53),Z7080,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4035 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1093,Z5065,Z1093,Z1093⟩,⟨Z1998,(R Z6592 u111 111),Z1998,Z1998⟩,⟨(R Z2906 u104 104),(R Z7275 u111 111),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4422 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1218,Z5277,Z1218,Z1218⟩,⟨(R Z2240 u111 111),Z6821,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7396 u13 13) u64 64) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4738 u32 32) u78 78) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1485,Z5530,Z1485,Z1485⟩,⟨(R u112 Z2499 112),Z6939,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3413,(R Z7659 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z950 115),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u68 Z1854 68),Z5731,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z7141,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z264,Z4134,Z264,Z264⟩,⟨Z1118,(R (R Z5119 u32 32) u96 96),Z1118,Z1118⟩,⟨(R Z2055 u48 48),(R Z6732 u13 13),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2929 57),(R Z7298 u13 13),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4461 u32 32) u96 96),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u121 Z1279 121),Z5310,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6862 u64 64),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3211,(R Z7443 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z705,(R Z4782 u78 78),Z705,Z705⟩,⟨(R u90 Z1544 90),Z5576,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2605,(R Z6991 u64 64),Z2605,Z2605⟩,⟨Z3489,(R Z7702 u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4987 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1911 117),Z5835,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2788 117),(R Z7177 u13 13),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z316,(R (R Z4201 u32 32) u96 96),Z316,Z316⟩,⟨Z1146,Z5191,Z1146,Z1146⟩,⟨(R u106 Z2166 106),(R Z6758 u104 104),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3012 57),(R Z7339 u13 13),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4500,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z5446 u91 91),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R Z2344 u111 111),Z6889,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3295,(R (R Z7476 u104 104) u111 111),Z3295,Z3295⟩⟩,⟨⟨Z736,(R (R (R Z4830 u32 32) u78 78) u96 96),Z736,Z736⟩,⟨Z1599,(R (R Z5606 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2666,(R Z7033 u64 64),Z2666,Z2666⟩,⟨Z3548,(R Z7765 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z5025,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1967,(R Z6257 u13 13),Z1967,Z1967⟩,⟨(R u117 (R u115 Z2845 115) 117),Z7200,(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4338 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1176,(R (R Z5241 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2196,Z6783,Z2196,Z2196⟩,⟨Z3084,(R Z7366 u13 13),Z3084,Z3084⟩⟩,⟨⟨(R u68 Z587 68),Z4614,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u90 Z1435 90),(R Z5505 u91 91),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u112 Z2388 112),(R Z6914 u111 111),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,(R Z7561 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4855 u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1724,(R (R Z5642 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2703,(R Z7059 u13 13),Z2703,Z2703⟩,⟨Z3637,(R Z7796 u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R (R (R Z7841 u64 64) u104 104) u111 111),(R u1 Z16 1)⟩,⟨Z897,(R (R Z4908 u32 32) u96 96),Z897,Z897⟩,⟨(R u4 Z1822 4),Z5686,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z7104 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4071 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1100,Z5072,Z1100,Z1100⟩,⟨Z2022,(R Z6680 u111 111),Z2022,Z2022⟩,⟨(R Z2910 u104 104),Z7283,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4434 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1230 u96 96),Z5284,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6828 u64 64),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3158,(R Z7420 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z665,(R Z4743 u78 78),Z665,Z665⟩,⟨Z1497,Z5539,Z1497,Z1497⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6943 u111 111),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3422,(R Z7672 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z4965 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨(R u53 Z2760 53),(R Z7155 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z277,Z4142,Z277,Z277⟩,⟨Z1122,(R (R Z5125 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u57 Z2100 57),Z6739,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2940 121),(R (R Z7304 u13 13) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z512,(R (R Z4466 u32 32) u96 96),Z512,Z512⟩,⟨(R u90 Z1317 90),(R Z5430 u91 91),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 Z2287 112),(R (R Z6871 u104 104) u111 111),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3235 u64 64),Z7449,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z713,(R (R Z4805 u78 78) u91 91),Z713,Z713⟩,⟨Z1565,Z5586,Z1565,Z1565⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z7003 u104 104),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z3501,(R (R Z7731 u64 64) u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3860,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),Z4993,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1919,Z5872,Z1919,Z1919⟩,⟨(R u53 Z2808 53),(R Z7184 u13 13),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z323,Z4222,Z323,Z323⟩,⟨Z1157,(R Z5214 u91 91),Z1157,Z1157⟩,⟨(R u106 Z2173 106),(R Z6764 u13 13),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3028 121),(R Z7348 u13 13),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4508,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1349,(R Z5460 u91 91),Z1349,Z1349⟩,⟨Z2348,Z6897,Z2348,Z2348⟩,⟨(R u112 Z3302 112),(R Z7485 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z743,(R (R (R Z4836 u32 32) u78 78) u96 96),Z743,Z743⟩,⟨(R Z1603 u96 96),(R (R Z5621 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2681,Z7043,Z2681,Z2681⟩,⟨Z3585,(R Z7776 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),Z5032,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1971 u104 104),(R (R Z6284 u13 13) u111 111),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2859,(R Z7224 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z352 4),(R Z4356 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,(R (R Z5246 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2212,Z6789,Z2212,Z2212⟩,⟨Z3095,(R Z7379 u13 13),Z3095,Z3095⟩⟩,⟨⟨Z595,Z4642,Z595,Z595⟩,⟨Z1469,(R (R Z5510 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2414,(R Z6920 u13 13),Z2414,Z2414⟩,⟨Z3359,(R Z7596 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z811,(R Z4868 u78 78),Z811,Z811⟩,⟨(R u106 Z1749 106),(R (R Z5650 u32 32) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2709,(R (R Z7065 u13 13) u111 111),Z2709,Z2709⟩,⟨Z3672,(R (R Z7807 u64 64) u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R (R Z7850 u64 64) u111 111),(R u65 Z22 65)⟩,⟨(R u90 Z905 90),(R (R Z4924 u32 32) u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u4 Z1831 4),Z5707,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z7123,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z225,Z4088,Z225,Z225⟩,⟨Z1105,(R (R Z5102 u32 32) u96 96),Z1105,Z1105⟩,⟨(R (R Z2028 u104 104) u111 111),Z6716,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2917 57),(R Z7289 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4446 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1234 u96 96),Z5290,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6844,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R Z3181 u64 64),Z7430,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z669,(R (R Z4753 u78 78) u91 91),Z669,Z669⟩,⟨Z1508,Z5553,Z1508,Z1508⟩,⟨Z2576,Z6949,Z2576,Z2576⟩,⟨Z3455,(R Z7681 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3826,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),Z4975,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1885 53),Z5794,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),(R Z7164 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z290,Z4166,Z290,Z290⟩,⟨Z1126,Z5137,Z1126,Z1126⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6744,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2947 57),(R (R Z7319 u13 13) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z518,Z4472,Z518,Z518⟩,⟨(R u90 Z1325 90),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2318 u13 13),Z6879,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3246,Z7457,Z3246,Z3246⟩⟩,⟨⟨Z723,(R (R Z4812 u78 78) u91 91),Z723,Z723⟩,⟨Z1569,(R (R Z5594 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u115 Z2649 115),Z7018,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3531,(R Z7747 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),Z5000,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1939,(R Z6040 u13 13),Z1939,Z1939⟩,⟨(R u53 Z2821 53),Z7190,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,Z4251,Z330,Z330⟩,⟨Z1163,Z5224,Z1163,Z1163⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6769 u13 13),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3052,(R Z7353 u13 13),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z564 4),Z4546,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,(R Z5475 u91 91),Z1364,Z1364⟩,⟨Z2368,Z6904,Z2368,Z2368⟩,⟨Z3317,(R Z7509 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R Z754 u111 111),(R Z4841 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1689 65),(R (R Z5626 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2693 115),Z7049,(R u115 Z2693 115),(R u115 Z2693 115)⟩,⟨Z3593,(R (R Z7784 u104 104) u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3991 u78 78) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1076,Z5044,Z1076,Z1076⟩,⟨Z1975,Z6480,Z1975,Z1975⟩,⟨(R Z2881 u64 64),(R Z7247 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4368 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1203 u32 32),Z5255,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2223,Z6798,Z2223,Z2223⟩,⟨(R Z3099 u122 122),(R (R (R Z7387 u13 13) u64 64) u104 104),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z640,Z4686,Z640,Z640⟩,⟨(R Z1473 u13 13),(R (R Z5517 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2418,(R Z6928 u13 13),Z2418,Z2418⟩,⟨Z3378,(R Z7627 u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z843 65),(R Z4874 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5655,Z1765,Z1765⟩,⟨(R u53 Z2722 53),Z7071,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3690,(R (R Z7816 u64 64) u111 111),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R Z7826 u64 64),(R u1 Z9 1)⟩,⟨Z864,(R Z4882 u78 78),Z864,Z864⟩,⟨(R u115 Z1799 115),Z5674,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u53 Z2729 53),Z7077,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z175,(R (R (R Z4000 u32 32) u78 78) u96 96),Z175,Z175⟩,⟨Z1088,Z5056,Z1088,Z1088⟩,⟨Z1984,(R Z6568 u64 64),Z1984,Z1984⟩,⟨Z2898,(R Z7264 u64 64),Z2898,Z2898⟩⟩,⟨⟨Z387,Z4407,Z387,Z387⟩,⟨Z1211,Z5265,Z1211,Z1211⟩,⟨(R Z2236 u111 111),(R Z6815 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7393 u13 13),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z647 u78 78),Z4722,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1479,Z5526,Z1479,Z1479⟩,⟨(R u112 Z2492 112),Z6935,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3386,(R Z7651 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u51 51),Z4935,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u4 Z1838 4),Z5728,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,(R Z7134 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z249,Z4118,Z249,Z249⟩,⟨Z1114,(R (R Z5115 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2042,(R Z6725 u104 104),Z2042,Z2042⟩,⟨(R u57 Z2926 57),(R Z7295 u13 13),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4457 u32 32) u96 96),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5302,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u112 Z2274 112),(R Z6853 u111 111),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3206 u122 122),Z7439,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z676 u13 13),(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨(R u90 Z1531 90),Z5564,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2598,(R Z6979 u111 111),Z2598,Z2598⟩,⟨Z3471,(R Z7687 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3832,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4982 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),Z5816,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),(R Z7172 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z306,(R Z4195 u91 91),Z306,Z306⟩,⟨Z1134,Z5169,Z1134,Z1134⟩,⟨(R u121 Z2126 121),Z6749,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3002 57),(R Z7334 u13 13),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4492,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R (R Z5442 u32 32) u91 91) u96 96),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2330,(R Z6885 u13 13),Z2330,Z2330⟩,⟨(R Z3263 u111 111),(R Z7471 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z732,(R (R (R Z4826 u32 32) u78 78) u96 96),Z732,Z732⟩,⟨Z1593,(R (R Z5600 u32 32) u96 96),Z1593,Z1593⟩,⟨(R u115 (R Z2662 u113 113) 115),(R (R Z7026 u64 64) u104 104),(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩,⟨Z3545,(R Z7760 u111 111),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3877,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1043 53),Z5010,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1949,(R Z6172 u13 13),Z1949,Z1949⟩,⟨(R u117 Z2836 117),Z7197,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4322 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1172,(R (R Z5236 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2189,(R (R Z6776 u13 13) u111 111),Z2189,Z2189⟩,⟨Z3076,(R Z7360 u13 13),Z3076,Z3076⟩⟩,⟨⟨(R u68 Z581 68),Z4606,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5484 u91 91),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u106 Z2380 106),Z6910,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3337,Z7535,Z3337,Z3337⟩⟩,⟨⟨(R Z779 u32 32),(R Z4848 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1706 u113 113),(R (R Z5639 u32 32) u96 96),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u115 Z2699 115),(R Z7056 u13 13),(R u115 Z2699 115),(R u115 Z2699 115)⟩,⟨Z3613,(R Z7791 u111 111),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R Z7835 u104 104),(R u1 Z13 1)⟩,⟨(R u90 Z892 90),(R Z4902 u78 78),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u115 Z1808 115),Z5679,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u53 Z2736 53),(R Z7081 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4038 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1096,Z5069,Z1096,Z1096⟩,⟨Z2000,(R Z6600 u64 64),Z2000,Z2000⟩,⟨Z2907,(R Z7277 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4424 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,Z5281,Z1221,Z1221⟩,⟨(R Z2241 u111 111),(R Z6823 u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7397 u13 13) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z651,(R Z4739 u78 78),Z651,Z651⟩,⟨Z1487,Z5531,Z1487,Z1487⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6940 u104 104),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3415,(R Z7661 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u115 Z956 115),(R Z4957 u91 91),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u68 Z1859 68),Z5749,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R Z7142 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z270,(R (R Z4137 u32 32) u96 96),Z270,Z270⟩,⟨Z1119,(R (R Z5121 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z2056 u48 48),Z6733,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2935 121),(R (R Z7301 u13 13) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z493,(R (R Z4462 u32 32) u96 96),Z493,Z493⟩,⟨(R u121 Z1280 121),Z5312,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6865,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3232 u64 64),Z7444,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z710,(R Z4783 u78 78),Z710,Z710⟩,⟨(R (R Z1550 u78 78) u96 96),Z5583,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2607 u113 113) u122 122),(R Z6998 u111 111),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,⟨Z3491,(R Z7704 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4988 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),Z5836,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2789 117),(R Z7178 u13 13),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z317,(R (R Z4202 u32 32) u96 96),Z317,Z317⟩,⟨Z1151,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1151,Z1151⟩,⟨(R u106 Z2167 106),Z6760,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3015 57),(R (R Z7340 u13 13) u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4502,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1344,(R Z5452 u91 91),Z1344,Z1344⟩,⟨(R Z2345 u111 111),Z6891,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u112 Z3296 112),(R Z7477 u104 104),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z737,(R (R (R Z4832 u32 32) u78 78) u96 96),Z737,Z737⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5607 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2677,(R Z7034 u111 111),Z2677,Z2677⟩,⟨Z3550,(R Z7766 u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z5026,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,(R Z6260 u13 13),Z1968,Z1968⟩,⟨(R u117 Z2846 117),(R Z7201 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4346 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1177,(R (R Z5243 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2198,Z6784,Z2198,Z2198⟩,⟨Z3085,(R (R Z7367 u13 13) u111 111),Z3085,Z3085⟩⟩,⟨⟨(R u68 Z589 68),Z4626,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u90 Z1436 90),(R Z5506 u91 91),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u106 Z2391 106),Z6915,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3353,Z7574,Z3353,Z3353⟩⟩,⟨⟨(R u112 Z791 112),(R Z4856 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1734 u42 42),(R (R Z5647 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2704,(R (R Z7062 u13 13) u104 104),Z2704,Z2704⟩,⟨Z3647,(R Z7803 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R Z7843 u111 111),(R u1 Z18 1)⟩,⟨(R u90 Z899 90),Z4913,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1825 4),Z5703,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z7109,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4072 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1101,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1101,Z1101⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6700 u64 64),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2911 u104 104),(R Z7284 u111 111),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4436 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1231,Z5286,Z1231,Z1231⟩,⟨(R (R Z2264 u42 42) u48 48),Z6839,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3177,Z7423,Z3177,Z3177⟩⟩,⟨⟨Z666,(R Z4749 u78 78),Z666,Z666⟩,⟨Z1498,Z5540,Z1498,Z1498⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6944,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3424,(R Z7674 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4966 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z5790,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R Z7159 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4143,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1123,(R (R Z5126 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u57 Z2102 57),Z6740,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2941 121),(R Z7305 u13 13),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z514,(R (R Z4467 u32 32) u96 96),Z514,Z514⟩,⟨(R u90 Z1319 90),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2295,(R (R Z6873 u64 64) u104 104),Z2295,Z2295⟩,⟨Z3237,(R Z7450 u111 111),Z3237,Z3237⟩⟩,⟨⟨Z714,(R (R Z4807 u78 78) u91 91),Z714,Z714⟩,⟨Z1566,(R (R Z5589 u32 32) u96 96),Z1566,Z1566⟩,⟨(R (R Z2611 u113 113) u122 122),Z7005,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,⟨Z3503,(R Z7732 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),Z4994,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R Z5968 u13 13),Z1924,Z1924⟩,⟨(R u53 Z2809 53),(R (R Z7185 u13 13) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z327,Z4224,Z327,Z327⟩,⟨Z1158,(R Z5220 u91 91),Z1158,Z1158⟩,⟨(R u106 Z2175 106),(R Z6766 u13 13),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u115 Z3036 115) 121),(R Z7349 u13 13),(R u121 (R u115 Z3036 115) 121),(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4512,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1353,(R Z5462 u91 91),Z1353,Z1353⟩,⟨Z2356,(R Z6898 u111 111),Z2356,Z2356⟩,⟨(R u112 Z3304 112),(R Z7486 u111 111),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨Z745,(R (R (R Z4837 u32 32) u78 78) u96 96),Z745,Z745⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5622 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2683,Z7044,Z2683,Z2683⟩,⟨Z3586,Z7778,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3885,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z5033,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u104 104),Z6312,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2869,(R Z7235 u111 111),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z353 4),(R Z4358 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,Z5250,Z1181,Z1181⟩,⟨Z2215,(R Z6790 u111 111),Z2215,Z2215⟩,⟨Z3096,(R (R Z7380 u13 13) u111 111),Z3096,Z3096⟩⟩,⟨⟨Z637,Z4678,Z637,Z637⟩,⟨(R Z1470 u13 13),(R (R Z5512 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2415,(R Z6921 u13 13),Z2415,Z2415⟩,⟨Z3373,Z7601,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),(R Z4870 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1752 106),(R (R Z5651 u32 32) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2710,(R Z7066 u13 13),Z2710,Z2710⟩,⟨Z3675,Z7810,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R Z7851 u64 64),(R u65 Z23 65)⟩,⟨(R u90 Z908 90),Z4928,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1833 4),Z5721,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),Z7128,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z228,Z4092,Z228,Z228⟩,⟨Z1107,Z5106,Z1107,Z1107⟩,⟨(R Z2029 u111 111),Z6718,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2918 57),(R Z7290 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z436,(R (R Z4453 u32 32) u96 96),Z436,Z436⟩,⟨Z1235,Z5291,Z1235,Z1235⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6845 u111 111),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R Z3182 u64 64),(R Z7431 u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z670,(R Z4754 u78 78),Z670,Z670⟩,⟨Z1509,Z5555,Z1509,Z1509⟩,⟨Z2581,Z6967,Z2581,Z2581⟩,⟨Z3456,(R Z7682 u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3827,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),Z4977,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1888 53),Z5795,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2781 117),(R Z7167 u111 111),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z301,Z4167,Z301,Z301⟩,⟨Z1127,Z5140,Z1127,Z1127⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6745 u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2948 57),(R Z7328 u13 13),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z532,Z4478,Z532,Z532⟩,⟨(R u90 Z1326 90),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2319 u13 13),(R Z6880 u64 64),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R Z3258 u111 111),(R Z7458 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z724,(R (R (R Z4813 u32 32) u78 78) u96 96),Z724,Z724⟩,⟨Z1570,(R (R Z5595 u32 32) u96 96),Z1570,Z1570⟩,⟨(R u115 Z2658 115),(R Z7019 u111 111),(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3534,(R Z7753 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3873,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),Z5001,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1942,(R Z6089 u111 111),Z1942,Z1942⟩,⟨(R u53 Z2822 53),Z7191,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z332,(R Z4314 u91 91),Z332,Z332⟩,⟨Z1164,Z5226,Z1164,Z1164⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6770 u13 13),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3072,(R (R Z7356 u13 13) u104 104),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z566 4),Z4548,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,(R Z5477 u91 91),Z1367,Z1367⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6905,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3319,Z7510,Z3319,Z3319⟩⟩,⟨⟨(R Z755 u111 111),(R Z4843 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1692 65),(R (R Z5628 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2694 115),(R Z7050 u111 111),(R u115 Z2694 115),(R u115 Z2694 115)⟩,⟨Z3594,(R (R Z7786 u64 64) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3994 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1077,Z5045,Z1077,Z1077⟩,⟨(R Z1976 u104 104),(R Z6481 u111 111),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2883 u64 64),(R Z7254 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4370 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1205,Z5256,Z1205,Z1205⟩,⟨Z2224,(R Z6803 u111 111),Z2224,Z2224⟩,⟨(R Z3101 u122 122),(R Z7388 u13 13),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z641,Z4690,Z641,Z641⟩,⟨Z1474,(R (R Z5518 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2419,(R (R Z6929 u13 13) u111 111),Z2419,Z2419⟩,⟨Z3380,Z7643,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R Z4875 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5660,Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z7072,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,(R Z7819 u104 104),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3725,(R Z7827 u111 111),(R u1 Z10 1)⟩,⟨Z871,(R Z4892 u78 78),Z871,Z871⟩,⟨Z1802,Z5676,Z1802,Z1802⟩,⟨(R u53 Z2731 53),Z7078,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4018 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1090,(R Z5058 u91 91),Z1090,Z1090⟩,⟨Z1986,Z6588,Z1986,Z1986⟩,⟨Z2900,(R Z7269 u111 111),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z389 1),Z4410,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,Z5266,Z1212,Z1212⟩,⟨(R Z2237 u111 111),Z6819,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7394 u13 13) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z648 u78 78),Z4732,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1481,Z5528,Z1481,Z1481⟩,⟨(R u112 Z2493 112),Z6936,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3390,Z7656,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z944,Z4936,Z944,Z944⟩,⟨(R u68 Z1848 68),Z5729,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z7135,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z250,Z4120,Z250,Z250⟩,⟨Z1116,(R (R Z5116 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2046,Z6727,Z2046,Z2046⟩,⟨(R u57 Z2927 57),(R Z7296 u13 13),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R (R Z4459 u32 32) u96 96),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5308,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u112 Z2275 112),(R Z6855 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3207 u122 122),(R Z7441 u111 111),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z677 u13 13),(R Z4776 u78 78),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨(R u90 Z1533 90),Z5565,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2599,(R Z6981 u64 64),Z2599,Z2599⟩,⟨Z3472,(R Z7696 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4983 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),Z5824,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2786 117),(R Z7173 u13 13),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z311,Z4198,Z311,Z311⟩,⟨Z1135,Z5171,Z1135,Z1135⟩,⟨(R u121 Z2128 121),Z6754,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3003 57),(R (R Z7337 u13 13) u104 104),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4498,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5443 u91 91),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2339,Z6886,Z2339,Z2339⟩,⟨Z3291,Z7472,Z3291,Z3291⟩⟩,⟨⟨Z733,(R (R (R Z4827 u32 32) u78 78) u96 96),Z733,Z733⟩,⟨Z1594,(R (R Z5604 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u115 (R Z2663 u113 113) 115),(R Z7028 u111 111),(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩,⟨Z3546,(R Z7762 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),Z5011,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1957,(R Z6224 u111 111),Z1957,Z1957⟩,⟨(R u117 (R u115 Z2843 115) 117),Z7198,(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4324 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1174,(R (R Z5238 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2193,(R (R Z6778 u13 13) u64 64),Z2193,Z2193⟩,⟨(R Z3077 u64 64),(R (R Z7361 u13 13) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4608,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1419 u32 32),(R Z5486 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6912,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3341,(R Z7536 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R Z780 u48 48),(R Z4850 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1712,(R (R Z5640 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u115 Z2700 115),(R Z7057 u13 13),(R u115 Z2700 115),(R u115 Z2700 115)⟩,⟨Z3620,(R Z7793 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3730,(R (R Z7837 u104 104) u111 111),(R u1 Z14 1)⟩,⟨Z894,(R Z4903 u78 78),Z894,Z894⟩,⟨Z1813,Z5683,Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z7095,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4047 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1097,Z5070,Z1097,Z1097⟩,⟨Z2001,(R Z6644 u111 111),Z2001,Z2001⟩,⟨(R Z2908 u104 104),(R (R Z7280 u104 104) u111 111),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4426 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,Z5282,Z1224,Z1224⟩,⟨Z2242,Z6825,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7408 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z663,(R Z4740 u78 78),Z663,Z663⟩,⟨Z1495,Z5533,Z1495,Z1495⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6941,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3417,Z7663,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),(R Z4958 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1860 68),Z5750,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),(R Z7144 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4138 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1120,(R (R Z5123 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2083,Z6734,Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z7302 u13 13),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z500,(R (R Z4464 u32 32) u96 96),Z500,Z500⟩,⟨(R u90 Z1315 90),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u106 Z2282 106),(R Z6866 u111 111),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3233 u64 64),(R Z7447 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z711,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z711,Z711⟩,⟨Z1553,Z5584,Z1553,Z1553⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z7000 u64 64),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,⟨Z3495,(R (R Z7722 u64 64) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3858,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4989 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z5837,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2805,(R Z7179 u13 13),Z2805,Z2805⟩⟩,⟨⟨Z321,(R (R Z4203 u32 32) u96 96),Z321,Z321⟩,⟨Z1152,(R Z5211 u91 91),Z1152,Z1152⟩,⟨(R u106 Z2169 106),(R Z6761 u111 111),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z3026 121),(R (R Z7342 u13 13) u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4504,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1346,(R Z5453 u91 91),Z1346,Z1346⟩,⟨Z2346,Z6892,Z2346,Z2346⟩,⟨(R u112 Z3298 112),(R Z7480 u111 111),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z739,(R (R (R Z4834 u32 32) u78 78) u96 96),Z739,Z739⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5617 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2678,(R (R Z7035 u64 64) u111 111),Z2678,Z2678⟩,⟨Z3575,(R (R Z7767 u64 64) u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z5027,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1969,(R (R Z6269 u13 13) u104 104),Z1969,Z1969⟩,⟨(R u117 Z2847 117),(R Z7212 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4354 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,(R (R Z5244 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2207,Z6786,Z2207,Z2207⟩,⟨Z3086,(R (R Z7369 u13 13) u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z590 68),Z4634,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5508 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2412,(R Z6916 u64 64),Z2412,Z2412⟩,⟨Z3355,(R Z7575 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u112 Z793 112),(R Z4857 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u106 Z1743 106),(R (R Z5648 u32 32) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2705,(R Z7063 u13 13),Z2705,Z2705⟩,⟨Z3651,(R (R Z7805 u104 104) u111 111),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R (R Z7847 u64 64) u111 111),(R u65 Z20 65)⟩,⟨(R u90 Z901 90),Z4919,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1827 4),Z5704,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),(R Z7115 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4076,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1102,(R Z5100 u91 91),Z1102,Z1102⟩,⟨(R (R Z2025 u104 104) u111 111),Z6713,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2914 57),(R Z7286 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4438 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u96 96),Z5288,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6842 u104 104),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R Z3179 u64 64),Z7424,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z667,(R Z4750 u78 78),Z667,Z667⟩,⟨Z1499,Z5541,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6945 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3425,(R (R Z7677 u64 64) u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3809,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),Z4967,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1877 53),Z5792,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2762 53),(R (R Z7160 u104 104) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4154,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1124,Z5134,Z1124,Z1124⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6741,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2944 121),(R (R Z7306 u13 13) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z515,(R (R Z4468 u32 32) u96 96),Z515,Z515⟩,⟨(R u90 Z1320 90),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2296,(R Z6875 u111 111),Z2296,Z2296⟩,⟨Z3242,Z7451,Z3242,Z3242⟩⟩,⟨⟨Z715,(R (R Z4810 u78 78) u91 91),Z715,Z715⟩,⟨Z1567,(R (R Z5590 u32 32) u96 96),Z1567,Z1567⟩,⟨(R u115 Z2645 115),(R Z7006 u111 111),(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3527,(R Z7738 u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3862,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),Z4998,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1935,Z5992,Z1935,Z1935⟩,⟨(R u53 Z2810 53),(R Z7186 u13 13),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z328,Z4230,Z328,Z328⟩,⟨Z1160,(R Z5221 u91 91),Z1160,Z1160⟩,⟨(R u106 Z2177 106),(R Z6767 u13 13),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3037 121),(R (R Z7350 u13 13) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4520,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,(R Z5463 u91 91),Z1358,Z1358⟩,⟨Z2357,(R Z6901 u13 13),Z2357,Z2357⟩,⟨(R u112 Z3307 112),(R (R Z7487 u64 64) u111 111),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨Z748,(R Z4838 u78 78),Z748,Z748⟩,⟨(R u1 Z1663 1),(R (R Z5623 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2684,(R Z7047 u104 104),Z2684,Z2684⟩,⟨Z3589,(R Z7779 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3886,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z5034,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1973 u104 104),Z6336,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2878,(R Z7237 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z361 68),(R Z4362 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,Z5252,Z1182,Z1182⟩,⟨Z2217,Z6791,Z2217,Z2217⟩,⟨Z3097,(R (R Z7384 u13 13) u104 104),Z3097,Z3097⟩⟩,⟨⟨Z638,Z4679,Z638,Z638⟩,⟨(R Z1471 u13 13),(R (R Z5513 u32 32) u96 96),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2416,(R Z6922 u13 13),Z2416,Z2416⟩,⟨Z3375,(R Z7602 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),(R Z4872 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1755 106),(R (R Z5652 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2718,(R (R Z7067 u13 13) u64 64),Z2718,Z2718⟩,⟨Z3684,(R Z7812 u111 111),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3752,(R (R Z7852 u64 64) u111 111),(R u65 Z24 65)⟩,⟨Z913,Z4929,Z913,Z913⟩,⟨(R u4 Z1834 4),Z5722,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),(R Z7131 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z236,Z4107,Z236,Z236⟩,⟨Z1108,Z5107,Z1108,Z1108⟩,⟨Z2033,Z6719,Z2033,Z2033⟩,⟨(R u57 Z2920 57),(R (R Z7291 u64 64) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z440,(R (R Z4454 u32 32) u96 96),Z440,Z440⟩,⟨(R u57 Z1248 57),Z5299,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2270 106),Z6846,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3183,Z7432,Z3183,Z3183⟩⟩,⟨⟨Z671,(R (R (R Z4755 u32 32) u78 78) u96 96),Z671,Z671⟩,⟨Z1510,Z5556,Z1510,Z1510⟩,⟨Z2582,(R Z6968 u111 111),Z2582,Z2582⟩,⟨Z3465,Z7683,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3828,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),Z4978,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1891 53),Z5813,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2782 117),(R Z7169 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z302,Z4175,Z302,Z302⟩,⟨Z1128,Z5145,Z1128,Z1128⟩,⟨(R u121 Z2121 121),Z6746,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),(R (R Z7329 u13 13) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4482,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u90 Z1328 90),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2320 u13 13),(R (R Z6882 u64 64) u111 111),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3259,(R Z7460 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z725,(R Z4817 u78 78),Z725,Z725⟩,⟨Z1571,(R (R Z5596 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u115 Z2659 115),(R Z7021 u64 64),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3536,(R Z7755 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1033 53),Z5003,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1945,(R Z6100 u64 64),Z1945,Z1945⟩,⟨(R u117 (R u115 Z2833 115) 117),Z7192,(R u117 (R u115 Z2833 115) 117),(R u117 (R u115 Z2833 115) 117)⟩⟩,⟨⟨Z333,(R Z4315 u91 91),Z333,Z333⟩,⟨Z1166,Z5231,Z1166,Z1166⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z6773 u13 13) u104 104),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3073 u64 64),(R Z7357 u13 13),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4552,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R Z5478 u91 91),Z1394,Z1394⟩,⟨(R u112 Z2376 112),Z6906,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3321,(R Z7511 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z756 u111 111),(R Z4845 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1698 65),(R (R Z5629 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u115 Z2696 115),(R Z7052 u64 64),(R u115 Z2696 115),(R u115 Z2696 115)⟩,⟨Z3595,Z7787,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1078,Z5052,Z1078,Z1078⟩,⟨Z1977,(R Z6492 u64 64),Z1977,Z1977⟩,⟨Z2890,(R Z7256 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4372 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1207 u32 32),Z5257,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2225,(R Z6805 u64 64),Z2225,Z2225⟩,⟨(R Z3102 u122 122),(R (R Z7389 u13 13) u111 111),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z644,Z4692,Z644,Z644⟩,⟨Z1475,(R (R Z5519 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2420,(R Z6930 u13 13),Z2420,Z2420⟩,⟨Z3382,(R Z7646 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),(R Z4879 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1788 u51 51),Z5661,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u53 Z2725 53),Z7073,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3692,(R (R Z7822 u64 64) u104 104),Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32995 ok32995)
