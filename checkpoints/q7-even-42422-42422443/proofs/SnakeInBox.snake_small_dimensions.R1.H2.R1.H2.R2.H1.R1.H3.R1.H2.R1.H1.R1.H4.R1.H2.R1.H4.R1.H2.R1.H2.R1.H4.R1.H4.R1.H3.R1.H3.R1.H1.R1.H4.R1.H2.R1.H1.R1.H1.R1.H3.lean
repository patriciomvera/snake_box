import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s30821 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 6789194534027151147028) (lf 90117)) (node (lf 88255274414894044227608580) (lf 963869282075574300) (lf 8560262135479863541828) (lf 88255274414894044227608580)) (node (lf 55531042021443) (lf 927840487741177908) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500738633) (lf 1022420479841370138) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1384593) (lf 9060728860) (lf 990900779739562006) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 126451891093532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 102262635233338) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 1022431477373730878) (lf 974947) (lf 974947))) (node (node (lf 10805715087) (lf 102263507681338) (lf 7969741125347505913888) (lf 10805715087)) (node (lf 12550840499) (lf 8456503326) (lf 12550840499) (lf 12550840499)) (node (lf 114912791199888) (lf 119855223881812) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211529) (lf 6493992581253686394892) (lf 3211529) (lf 3211529))) (node (node (lf 12416458905) (lf 7516979207) (lf 6789194543922755797030) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 810743598491795502) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1558312547387064394) (lf 1022398488668962828) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3309881) (lf 6936696425724523053070) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204359) (lf 3539315) (lf 8560136008302017871892) (lf 1204359)) (node (lf 15503515811) (lf 102262098051100) (lf 122060556402776) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 98962758172724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811083) (lf 1022435873407041568) (lf 811083) (lf 811083))) (node (node (lf 10403045515) (lf 9060679710) (lf 7674566195271317061658) (lf 10403045515)) (node (lf 130304812884109) (lf 918833285130780702) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 112157702914124) (lf 130306960629901) (lf 130306960629901)) (node (lf 1728691) (lf 124809469624400) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 112158642372615) (lf 990893083829141536) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 810742498980167724) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 981902372954128470) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293461) (lf 7231952416195958210572) (lf 3293461) (lf 3293461))) (node (node (lf 119859250946186) (lf 126452897923174) (lf 990896383437815856) (lf 119859250946186)) (node (lf 33538661785629) (lf 918829989548884014) (lf 33538661785629) (lf 33538661785629)) (node (lf 14832853197) (lf 1044959917515800588) (lf 14832853197) (lf 14832853197)) (node (lf 3162439) (lf 990895281644470286) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 3506559) (lf 5903651740395191353366) (lf 1220741)) (node (lf 12416524455) (lf 1035941170838618140) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 8043699252721969889338) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 1022420480646676518) (lf 7584194661) (lf 7584194661))) (node (node (lf 918813498284261508) (lf 94565516541959) (lf 999895884634652698) (lf 918813498284261508)) (node (lf 97318524510351) (lf 112155823800350) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606508239) (lf 1035940072535146572) (lf 131406606508239) (lf 131406606508239)) (node (lf 16577781975) (lf 6051198665889813790732) (lf 16577781975) (lf 16577781975))) (node (node (lf 83572884127876) (lf 8926298196) (lf 990900780410650656) (lf 83572884127876)) (node (lf 12416606375) (lf 981879282807242796) (lf 12416606375) (lf 12416606375)) (node (lf 119311441649815) (lf 119853479100506) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211553) (lf 990900779068473356) (lf 3211553) (lf 3211553))) (node (node (lf 18144022454295) (lf 5637390364) (lf 990906279579484216) (lf 18144022454295)) (node (lf 69823216607263) (lf 981880384332185646) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892579) (lf 124809469083662) (lf 1892579) (lf 1892579)) (node (lf 3391829) (lf 999917874062229518) (lf 3391829) (lf 3391829)))) (node (node (node (lf 204817) (lf 117656804573212) (lf 999889287296352278) (lf 204817)) (node (lf 12550774955) (lf 117656200593436) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 102262098264122) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 1022420481854636088) (lf 8523735119) (lf 8523735119))) (node (node (lf 927820697673220230) (lf 837768495663366196) (lf 8560145018799807512602) (lf 927820697673220230)) (node (lf 62125695688745) (lf 126450682986526) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412365) (lf 113258154164302) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941693) (lf 6789095450437302304780) (lf 1941693) (lf 1941693))) (node (node (lf 2214797335) (lf 117656804786262) (lf 990888686051000356) (lf 2214797335)) (node (lf 1107989974287171734) (lf 94565516967980) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526426882133) (lf 8456536160) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391789) (lf 7305586271203111387150) (lf 3391789) (lf 3391789))) (node (node (lf 53328528777241) (lf 94564711235612) (lf 122060556173372) (lf 53328528777241)) (node (lf 12685025441) (lf 837768492375031860) (lf 12685025441) (lf 12685025441)) (node (lf 131407143297191) (lf 1022405086409916438) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 6051252713483388846100) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 990888684977258516) (lf 155655)) (node (lf 774711505958748292) (lf 1035926877187244060) (lf 999913479773749318) (lf 774711505958748292)) (node (lf 97926090784102505085681668) (lf 98962758074420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638249640) (lf 1022435873004388378) (lf 15638249640) (lf 15638249640))) (node (node (lf 1646761) (lf 102263641554974) (lf 990910675344359446) (lf 1646761)) (node (lf 103915460059301) (lf 8456699932) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386380) (lf 1035930176393625658) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811059) (lf 1022431477776384068) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 102263507845178) (lf 6936768493214165762080) (lf 11879456909)) (node (lf 1466531) (lf 8456536094) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 8053850196) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 7674584201973245181964) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 126452897726564) (lf 990910676418101286) (lf 1269787)) (node (lf 105016045559963) (lf 7896044228741662457902) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350227) (lf 1022407284762116108) (lf 122610379350227) (lf 122610379350227)) (node (lf 3473723) (lf 990879888481452046) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3424633) (lf 7969876226739257507860) (lf 1335435)) (node (lf 2751782949) (lf 112155823800348) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 98964503003188) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 1022408385884373028) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 810742499852582956) (lf 8560009910810986151962) (lf 13624369291)) (node (lf 8707709976289488486540) (lf 98963563118622) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 963882477960216652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121131093) (lf 1044959922616074328) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013756563) (lf 113258758144078) (lf 7969840204539308245024) (lf 12013756563)) (node (lf 103916265447589) (lf 837764095133827116) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486623764) (lf 981902374967394390) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227927) (lf 7969840193544191967244) (lf 3227927) (lf 3227927))) (node (node (lf 33537319477275) (lf 8926511216) (lf 8560172052492199690288) (lf 33537319477275)) (node (lf 1548475) (lf 963865983540953134) (lf 1548475) (lf 1548475)) (node (lf 14967062742) (lf 1022405085873045518) (lf 14967062742) (lf 14967062742)) (node (lf 3342663) (lf 990896381156114446) (lf 3342663) (lf 3342663)))) (node (node (node (lf 122887) (lf 9059942428) (lf 990876590483390486) (lf 122887)) (node (lf 15637749925) (lf 117653516222492) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 918836587021303866) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 124809335062566) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 94567060717612) (lf 990893083426488346) (lf 1171471)) (node (lf 131403519221903) (lf 112157702848542) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439694991) (lf 113256140800078) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528440164409) (lf 7231790286609372577804) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1237015) (lf 8926396500) (lf 999913477223612448) (lf 1237015)) (node (lf 16577454265) (lf 94566053740588) (lf 16577454265) (lf 16577454265)) (node (lf 135804653068487) (lf 119855223930970) (lf 135804653068487) (lf 135804653068487)) (node (lf 3359011) (lf 122060555780108) (lf 3359011) (lf 3359011))) (node (node (lf 34636831121431) (lf 6711132188) (lf 990896384243122236) (lf 34636831121431)) (node (lf 12819325103) (lf 95665565466670) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 1022407285298987028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359063) (lf 5903633724897170210836) (lf 3359063) (lf 3359063)))) (node (node (node (lf 598041) (lf 8926298140) (lf 990888685111476246) (lf 598041)) (node (lf 12550758563) (lf 119854821228572) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 963872581281824826) (lf 6107521035) (lf 6107521035)) (node (lf 16040911023) (lf 1022435875017654328) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 98964972798004) (lf 990906277566218266) (lf 1187857)) (node (lf 11216124826914795094032) (lf 117654187327518) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53331750395921) (lf 1035941172046774350) (lf 53331750395921) (lf 53331750395921)) (node (lf 14093884496544902529086) (lf 990876589812301836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825410069) (lf 119855693725786) (lf 8560118002699601379364) (lf 3825410069)) (node (lf 1405154423310975000) (lf 94565517000748) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66526963769417) (lf 8053981280) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457327) (lf 999881590177972238) (lf 3457327) (lf 3457327))) (node (node (lf 10805772432) (lf 94566456066076) (lf 990900782423916606) (lf 10805772432)) (node (lf 1515697) (lf 837768495193604148) (lf 1515697) (lf 1515697)) (node (lf 9076870067985174806694) (lf 1022420479572934678) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 7674566191972782178324) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3457393) (lf 7969822183543728963604) (lf 286731)) (node (lf 1368103) (lf 918836583665713180) (lf 1044956073117417542) (lf 1368103)) (node (lf 112163408068740) (lf 963869282746941492) (lf 112163408068740) (lf 112163408068740)) (node (lf 15638003880) (lf 1022407286104293408) (lf 15638003880) (lf 15638003880))) (node (node (lf 1812045835) (lf 9060384798) (lf 1044957169407819798) (lf 1812045835)) (node (lf 97318390243469) (lf 94566053412894) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 102263038017594) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007267) (lf 1044959921273897028) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 963882479503720524) (lf 990888685782564896) (lf 14027202705)) (node (lf 1482805) (lf 8053981214) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 8053882964) (lf 6107586579) (lf 6107586579)) (node (lf 3293453) (lf 7010510422517748121612) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 8926462052) (lf 6936804530807277813808) (lf 50031738740763)) (node (lf 855787295844221082) (lf 837765195719196718) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733373595) (lf 1022420478901846028) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244349) (lf 7305658328797149446158) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1597603) (lf 3187075) (lf 990906277163565076) (lf 1597603)) (node (lf 3288670245) (lf 1035940071326973980) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 98964503035956) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958115) (lf 1022424878559035428) (lf 1958115) (lf 1958115))) (node (node (lf 42334217805837) (lf 94566926155820) (lf 999889287564787738) (lf 42334217805837)) (node (lf 34637904994343) (lf 102260219002910) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 112157703012428) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852433461) (lf 5903597691702104670220) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004465171) (lf 113258758389838) (lf 7674701306558673305632) (lf 29139004465171)) (node (lf 103915996881045) (lf 918828887621337132) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587207) (lf 117655798022230) (lf 48934106587207) (lf 48934106587207)) (node (lf 3375389) (lf 7674701295563557027852) (lf 3375389) (lf 3375389))) (node (node (lf 18143888187405) (lf 8926511224) (lf 990910677089189936) (lf 18143888187405)) (node (lf 12685058221) (lf 95665028497454) (lf 12685058221) (lf 12685058221)) (node (lf 193520556769360) (lf 1022418280012775438) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457357) (lf 990899679691046926) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171591) (lf 98959536390151) (lf 6789122477532624715798) (lf 1171591)) (node (lf 1400875) (lf 7516880924) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 927843785336537146) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 846773493613166640) (lf 15906480301) (lf 15906480301))) (node (node (lf 81604190059559036492267526) (lf 95666437914670) (lf 7969840201240773361690) (lf 81604190059559036492267526)) (node (lf 7010555477762724118670) (lf 113256140750878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491791) (lf 113258154065998) (lf 131406606491791) (lf 131406606491791)) (node (lf 13872496543863466033208) (lf 999880490532110348) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84023517438318590189256710) (lf 9060679764) (lf 8560262115688654241824) (lf 84023517438318590189256710)) (node (lf 12013854871) (lf 963864886311043116) (lf 12013854871) (lf 12013854871)) (node (lf 9076798002144061571270) (lf 1035947769116541018) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260709) (lf 7010429358823966933006) (lf 3260709) (lf 3260709))) (node (node (lf 34636696870927) (lf 8455962652) (lf 990899682778054716) (lf 34636696870927)) (node (lf 12819308721) (lf 95665565499438) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076771388835266596) (lf 1022420479438716948) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359067) (lf 5903651739295679725588) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253511) (lf 8926396444) (lf 990895282181341206) (lf 1253511)) (node (lf 26941055131685) (lf 7516979228) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 981886979791339578) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 1022424880169648188) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957263) (lf 98963563118599) (lf 122060555894810) (lf 5435957263)) (node (lf 11879702673) (lf 119853210615838) (lf 11879702673) (lf 11879702673)) (node (lf 101553901283135817486237712) (lf 117654455763028) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 14093884496544902529086) (lf 6493974566855176880140) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5973155865) (lf 119855828041818) (lf 999902482375606308) (lf 5973155865)) (node (lf 1515701) (lf 1035922480349102124) (lf 1515701) (lf 1515701)) (node (lf 103972048137830297584074776) (lf 126452293746788) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3260721) (lf 6936669404126758780942) (lf 3260721) (lf 3260721))) (node (node (lf 11476967587) (lf 95664222879772) (lf 990910678028714046) (lf 11476967587)) (node (lf 4765294659) (lf 918833286473154612) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 1022435872735952918) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424613) (lf 8560009907512451268628) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 7674692292762348781588) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 981886979388424220) (lf 8560262142076933308496) (lf 10847144904496058220550)) (node (lf 56630687883331) (lf 981883681256456244) (lf 56630687883331) (lf 56630687883331)) (node (lf 909411) (lf 1022420480244023328) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 9060515870) (lf 6936696432321592819738) (lf 9597722763)) (node (lf 130304007577741) (lf 95663954444318) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960662733) (lf 963882476215369804) (lf 130306960662733) (lf 130306960662733)) (node (lf 2023635) (lf 124809469542470) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 1035940073541779532) (lf 7231952427191074488352) (lf 1812127763)) (node (lf 33538930286629) (lf 783720899873718316) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 126452293746772) (lf 14698569923) (lf 14698569923)) (node (lf 3178773) (lf 990888684440387596) (lf 3178773) (lf 3178773))) (node (node (lf 120409073868939) (lf 126451354222597) (lf 7969840213335401267248) (lf 120409073868939)) (node (lf 1548349) (lf 918829987132964910) (lf 1548349) (lf 1548349)) (node (lf 999920078253867162) (lf 1022431474018287628) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 990888684574605326) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3383707) (lf 8560262109091584475156) (lf 172037)) (node (lf 7046832169) (lf 113255335444508) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 98964503134260) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 124809469263908) (lf 1859755) (lf 1859755))) (node (node (lf 81000834017453136398098436) (lf 94566926286892) (lf 6936768489915630878746) (lf 81000834017453136398098436)) (node (lf 34637770711055) (lf 102262098051102) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 112157703045196) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147495) (lf 7674485122781442850828) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 6443139077) (lf 8560145022098342395936) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 918828890439909420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110882003) (lf 117656200708182) (lf 122610110882003) (lf 122610110882003)) (node (lf 3408159) (lf 7969876222341210996748) (lf 3408159) (lf 3408159))) (node (node (lf 10477894764999764770828) (lf 98959536406556) (lf 7674692312553558081592) (lf 10477894764999764770828)) (node (lf 1564735) (lf 963865985822670894) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 1022425976594284558) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244369) (lf 999907978457432078) (lf 3244369) (lf 3244369)))) (node (node (node (lf 57349) (lf 112159246352412) (lf 7969714098252183502870) (lf 57349)) (node (lf 3959775267) (lf 117654455762972) (lf 3959775267) (lf 3959775267)) (node (lf 14564335817) (lf 981886979388637242) (lf 14564335817) (lf 14564335817)) (node (lf 7584211023) (lf 1022431476434206768) (lf 7584211023) (lf 7584211023))) (node (node (lf 113809185431691) (lf 95666572230702) (lf 7674701303260138422298) (lf 113809185431691)) (node (lf 8781505959783715618958) (lf 117653516222494) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 981897975176052814) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007277) (lf 990874390789013516) (lf 2007277) (lf 2007277))) (node (node (lf 14429642899) (lf 117656804655190) (lf 6789194542823244169252) (lf 14429642899)) (node (lf 855785096216887446) (lf 8486484153190006341676) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061472918) (lf 119855224127578) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227943) (lf 6124994650483552600078) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 94563637493788) (lf 8560226102284798001212) (lf 1318945)) (node (lf 1564833) (lf 1035923580263383086) (lf 1564833) (lf 1564833)) (node (lf 108203214782563847118798886) (lf 1022435872601735188) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490139) (lf 7674539170375017906196) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253509) (lf 8053293063) (lf 999903580947726358) (lf 1253509)) (node (lf 33538124849165) (lf 7517011996) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 981886981804605498) (lf 14698504387) (lf 14698504387)) (node (lf 974965) (lf 124809335242812) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 98965107179572) (lf 6789140497428692369440) (lf 3288604689)) (node (lf 1466419) (lf 119855223881758) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 117656200593492) (lf 114912858316945) (lf 114912858316945)) (node (lf 3449251) (lf 7969714092754625363980) (lf 3449251) (lf 3449251))) (node (node (lf 14563877015) (lf 9060515936) (lf 8560172045895129923620) (lf 14563877015)) (node (lf 1531963) (lf 94566456688684) (lf 1531963) (lf 1531963)) (node (lf 119311374549144) (lf 126452293828710) (lf 119311374549144) (lf 119311374549144)) (node (lf 3473717) (lf 990876589946519566) (lf 3473717) (lf 3473717))) (node (node (lf 55528894308389) (lf 837768490630152220) (lf 7674737355146901635140) (lf 55528894308389)) (node (lf 14161600707) (lf 927840484922605620) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 1022405086678351898) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359079) (lf 7674584206371291693076) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 6936768486617095995412) (lf 155653)) (node (lf 99517413499043) (lf 981883680853491740) (lf 122060556238916) (lf 99517413499043)) (node (lf 55530505183301) (lf 963869282075836468) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738601) (lf 1022424877887946778) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646737) (lf 94566925828126) (lf 999907978994302998) (lf 1646737)) (node (lf 97318390292645) (lf 126452293746716) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 102263037886522) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 124809469476926) (lf 974931) (lf 974931))) (node (node (lf 11879456911) (lf 102262098051077) (lf 990883188224344096) (lf 11879456911)) (node (lf 12148170915) (lf 126450683117598) (lf 12148170915) (lf 12148170915)) (node (lf 114912791167120) (lf 6711672916) (lf 114912791167120) (lf 114912791167120)) (node (lf 3227913) (lf 6936714439023520940044) (lf 3227913) (lf 3227913))) (node (node (lf 14563942553) (lf 9060728928) (lf 8560081975002093977638) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 810743598894448686) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1558312547387064346) (lf 1022399588180606988) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3359035) (lf 7010483402019495477262) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3252619) (lf 7969849205141493235732) (lf 1335431)) (node (lf 15503581351) (lf 102262634922012) (lf 1044956074325377112) (lf 15503581351)) (node (lf 118211393167559) (lf 1035926877187604532) (lf 118211393167559) (lf 118211393167559)) (node (lf 811051) (lf 124809335013408) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 8926511134) (lf 7969714100451206758426) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 98961684070430) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 112158239785036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1108019663920054450) (lf 1044959922079203408) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 112159246762060) (lf 8560118000500578123808) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 810742499382820908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 981902373222563926) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326229) (lf 990893082486964236) (lf 3326229) (lf 3326229))) (node (node (lf 981886983751221386) (lf 8926462064) (lf 999903582692556848) (lf 981886983751221386)) (node (lf 1423171020843745308) (lf 918829989951537198) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 14832845004) (lf 1022398488803180558) (lf 14832845004) (lf 14832845004)) (node (lf 3211591) (lf 8560136005003482988558) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1351813) (lf 3539327) (lf 6493947550754970746902) (lf 1351813)) (node (lf 15637749927) (lf 113257214492700) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 918836585008037946) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 1022424878693253158) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046280383705464964) (lf 94566926450732) (lf 8560081968405024210970) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 963882476215304222) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609573945487) (lf 112158240014412) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023655) (lf 6493920523659648335884) (lf 2023655) (lf 2023655))) (node (node (lf 810731505810817156) (lf 126452763508820) (lf 999907979665391648) (lf 810731505810817156)) (node (lf 12416606359) (lf 94564443127852) (lf 12416606359) (lf 12416606359)) (node (lf 122609976631495) (lf 1035947767908532314) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244321) (lf 7969930265536739541004) (lf 3244321) (lf 3244321))) (node (node (lf 18144022454287) (lf 117653515780124) (lf 999913478834225208) (lf 18144022454287)) (node (lf 1564859) (lf 981880384734838830) (lf 1564859) (lf 1564859)) (node (lf 1859779) (lf 1044959917650018318) (lf 1859779) (lf 1859779)) (node (lf 3424597) (lf 122060555796494) (lf 3424597) (lf 3424597)))) (node (node (node (lf 335889) (lf 119855827861532) (lf 7969741119849947774998) (lf 335889)) (node (lf 11611234443) (lf 119853210615836) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 102262635135034) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 1022424879901212728) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 918833288956182580) (lf 999906879751094298) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 7516880926) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434573) (lf 113257214672974) (lf 62127843434573) (lf 62127843434573)) (node (lf 1810621) (lf 6936669403027247153164) (lf 1810621) (lf 1810621))) (node (node (lf 3825410071) (lf 117656804851798) (lf 999895885305741348) (lf 3825410071)) (node (lf 1107989973884518550) (lf 94566053838892) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526963769431) (lf 126451354222688) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440941) (lf 7674521152677973508110) (lf 3440941) (lf 3440941))) (node (node (lf 10625473221738958618640) (lf 1035922479140667420) (lf 1044956072446328892) (lf 10625473221738958618640)) (node (lf 1548465) (lf 837768493180338228) (lf 1548465) (lf 1548465)) (node (lf 135805189808295) (lf 1022407285433204758) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 6493974571253223391252) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286727) (lf 3375473) (lf 999895884231999508) (lf 286727)) (node (lf 810740302977712260) (lf 98963563118620) (lf 999917877820325958) (lf 810740302977712260)) (node (lf 97926681079912863791333380) (lf 98963563380788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541313192) (lf 124809334964250) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7379454317793767374980) (lf 112159246352414) (lf 999917874599100438) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 94564442800158) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 1035930176930496570) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 679987) (lf 1022435875822960708) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 927853682484691020) (lf 7010555469509138186272) (lf 14026940557)) (node (lf 1466515) (lf 126451354222622) (lf 1466515) (lf 1466515)) (node (lf 6107603027) (lf 8456503380) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 7969732107153134878732) (lf 3195149) (lf 3195149))) (node (node (lf 32437673631771) (lf 8926396516) (lf 8560262118987189125158) (lf 32437673631771)) (node (lf 105015911276699) (lf 837765194645454894) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 1022408384273760268) (lf 122610379350219) (lf 122610379350219)) (node (lf 3506491) (lf 999887087736193038) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3449251) (lf 990899680093700116) (lf 1597579)) (node (lf 3288670247) (lf 963882476215304220) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 1035926877187637300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 1022413883442593828) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 810742494416699399) (lf 6936714446720102334490) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 98964099989534) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 963882478497087564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121131061) (lf 15235530972) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 113258758176846) (lf 990895282852429856) (lf 14161240211)) (node (lf 103916265447573) (lf 837764095402262572) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 117654455844950) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3277079) (lf 990895281510252556) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 8456634375) (lf 8560181059691454447664) (lf 15944730714125)) (node (lf 103916399665325) (lf 981880382318870574) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967062734) (lf 1022407284896333838) (lf 14967062734) (lf 14967062734)) (node (lf 3375437) (lf 999903580410855438) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 94566925828124) (lf 999883789738131478) (lf 188423)) (node (lf 12416589993) (lf 119852807913500) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 927843783457488954) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 124809469280294) (lf 7315497005) (lf 7315497005))) (node (node (lf 25840603766799) (lf 810743599364210734) (lf 999900282681229338) (lf 25840603766799)) (node (lf 96218744414351) (lf 112158239719454) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491847) (lf 113256409235534) (lf 131406606491847) (lf 131406606491847)) (node (lf 66527500640313) (lf 7674512144379207122956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 47830836387863) (lf 7516880903) (lf 8560226086891635212320) (lf 47830836387863)) (node (lf 12416508055) (lf 94566456393772) (lf 12416508055) (lf 12416508055)) (node (lf 122609976533143) (lf 1035947767908565082) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178789) (lf 1044956069225103372) (lf 3178789) (lf 3178789))) (node (node (lf 34636831121423) (lf 126450682544156) (lf 999903583497863228) (lf 34636831121423)) (node (lf 12819341489) (lf 95665968119854) (lf 12819341489) (lf 12819341489)) (node (lf 64328208785445) (lf 1022408384810631188) (lf 64328208785445) (lf 64328208785445)) (node (lf 3424599) (lf 6789077440436839301140) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598057) (lf 9060515868) (lf 999895884366217238) (lf 598057)) (node (lf 12550758539) (lf 119855223881756) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 963872582355566650) (lf 13893214411) (lf 13893214411)) (node (lf 16040714415) (lf 124809335210040) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973581) (lf 98962757812231) (lf 999913476820959258) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 117654455762974) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192777) (lf 113257751642190) (lf 62128917192777) (lf 62128917192777)) (node (lf 1720444884832141374) (lf 999883789067042828) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5972893717) (lf 119854284357637) (lf 7010609514903689986084) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 94566053871660) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 8456634464) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178801) (lf 5903651735997144842254) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 918829986595848220) (lf 999907981678657598) (lf 2617548835)) (node (lf 1515681) (lf 7600977391653600460852) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 1022424877619511318) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 7969714097152671875092) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 990893083023835156) (lf 548875)) (node (lf 56628003282983) (lf 927843783054671900) (lf 1044957172629045318) (lf 56628003282983)) (node (lf 112163609419908) (lf 963869283820683316) (lf 112163609419908) (lf 112163609419908)) (node (lf 909421) (lf 1022408385615937568) (lf 909421) (lf 909421))) (node (node (lf 2885787659) (lf 117656804573214) (lf 6125039693076896153626) (lf 2885787659)) (node (lf 130304007577765) (lf 94566456066078) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 102263038083130) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 1022431477910601798) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 112159246516300) (lf 999895885037305888) (lf 1204243)) (node (lf 31339638579237) (lf 8456634398) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 8456536148) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 6936768482219049484300) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 8053882887) (lf 7969822198936891752496) (lf 50031738707987)) (node (lf 855787295844155546) (lf 837765196256067630) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 1022421578413490188) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277117) (lf 7969741115451901263886) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 999913476418306068) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 112157702848540) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 1035926877858742324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958091) (lf 1022425978070679588) (lf 1958091) (lf 1958091))) (node (node (lf 80999653353768227677749252) (lf 94563637493767) (lf 7010510430214329516058) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 981886979388424222) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551622) (lf 112158239883340) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007221) (lf 6124958620587021942796) (lf 2007221) (lf 2007221))) (node (node (lf 46731190509587) (lf 117653516222471) (lf 7969849211738563002400) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 8043699245025388494892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 117656200675414) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391773) (lf 990896381021896716) (lf 3391773) (lf 3391773))) (node (node (lf 33537319477269) (lf 9060728952) (lf 122060556075056) (lf 33537319477269)) (node (lf 1548469) (lf 95665565368366) (lf 1548469) (lf 1548469)) (node (lf 193520556769312) (lf 1022420479036063758) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490125) (lf 8560172033800502018062) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 98965106622492) (lf 6936696430122569564182) (lf 1237127)) (node (lf 3154485291) (lf 8053751836) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 927843785873408058) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 1022420481317765168) (lf 1957999) (lf 1957999))) (node (node (lf 81605370651179753903570950) (lf 95665028186117) (lf 990895282449776666) (lf 81605370651179753903570950)) (node (lf 8781505959783715651750) (lf 113256409186334) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 963883576666538062) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1040507) (lf 8559955859918876213260) (lf 1040507) (lf 1040507))) (node (node (lf 10256777027746147745798) (lf 8926511188) (lf 122060555943968) (lf 10256777027746147745798)) (node (lf 12819161239) (lf 963864886713696300) (lf 12819161239) (lf 12819161239)) (node (lf 8191327264458147414166) (lf 1035947769519194202) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309861) (lf 999880490666328078) (lf 3309861) (lf 3309861))) (node (node (lf 34636696838159) (lf 810742494416699420) (lf 7969930291925018607676) (lf 34636696838159)) (node (lf 12819308705) (lf 95665968152622) (lf 12819308705) (lf 12819308705)) (node (lf 65427989127207) (lf 1022424877485293588) (lf 65427989127207) (lf 65427989127207)) (node (lf 3391835) (lf 6493947549655459119124) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384583) (lf 7516422151) (lf 999902481436082198) (lf 1384583)) (node (lf 33538393350181) (lf 8053850140) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 981886980059775034) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510795824) (lf 1022431477239513148) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731789) (lf 98964099989509) (lf 1044956070164627482) (lf 2214731789)) (node (lf 11879686313) (lf 119853479051294) (lf 11879686313) (lf 11879686313)) (node (lf 101553901350691461298454544) (lf 1035945568885194836) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162371) (lf 6789122472035066576908) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 119855693889626) (lf 8560145024297365651492) (lf 10268893333)) (node (lf 12416622761) (lf 1035922480751755308) (lf 12416622761) (lf 12416622761)) (node (lf 14564376776) (lf 8456634468) (lf 14564376776) (lf 14564376776)) (node (lf 3309873) (lf 7010456380421731205134) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 95665028186140) (lf 999917877283455038) (lf 12013838499)) (node (lf 13356277955) (lf 918833287546896436) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 124809334931478) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457381) (lf 6493992585651732906004) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 7969840197942238478356) (lf 1138821)) (node (lf 10847144907794660253702) (lf 102261024309276) (lf 122060556337232) (lf 10847144907794660253702)) (node (lf 56630687948871) (lf 8486484157588052852788) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007727) (lf 1022424878290599968) (lf 1007727) (lf 1007727))) (node (node (lf 10403029131) (lf 126452897726494) (lf 7010483408616565243930) (lf 10403029131)) (node (lf 103915460010125) (lf 95665028186142) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 112156629172300) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 1044959921408114758) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 112157702848519) (lf 7305739403486046912544) (lf 10134659219)) (node (lf 33538930286613) (lf 810742497369554988) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 8053981268) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 999895883695128588) (lf 3195157) (lf 3195157))) (node (node (lf 102264984453258) (lf 126451891093509) (lf 990895283926171696) (lf 102264984453258)) (node (lf 33539064504365) (lf 8043699246124900122670) (lf 33539064504365) (lf 33539064504365)) (node (lf 999920078253801626) (lf 1022435872064864268) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195205) (lf 7305739393590442262542) (lf 3195205) (lf 3195205)))) (node (node (node (lf 303109) (lf 3408255) (lf 122060555845652) (lf 303109)) (node (lf 7046897705) (lf 981897974504865820) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 98964503199796) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 1044959919126413348) (lf 1663147) (lf 1663147))) (node (node (lf 112711552835723) (lf 94564711235591) (lf 7674638252865355120666) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 102262634922014) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945543) (lf 112158239916108) (lf 122609573945543) (lf 122609573945543)) (node (lf 8121147479) (lf 999877191997177868) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 6443139079) (lf 7674728328156437577760) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 927836087949836332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1035945570093285462) (lf 122610110881991) (lf 122610110881991)) (node (lf 3490079) (lf 990899679556829196) (lf 3490079) (lf 3490079))) (node (node (lf 10478020867438799962132) (lf 102258473943068) (lf 990895284463042616) (lf 10478020867438799962132)) (node (lf 34638576082975) (lf 981880382721572910) (lf 34638576082975) (lf 34638576082975)) (node (lf 827491) (lf 1022431474152505358) (lf 827491) (lf 827491)) (node (lf 3260753) (lf 8560181040999756775438) (lf 3260753) (lf 3260753)))) (node (node (node (lf 139271) (lf 113258757996572) (lf 990879889018322966) (lf 139271)) (node (lf 3959775243) (lf 1035945568885194780) (lf 3959775243) (lf 3959775243)) (node (lf 15638077641) (lf 102261024522298) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 1022435874480783408) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198713999) (lf 95666438078510) (lf 7969849208440028119066) (lf 113811198713999)) (node (lf 8781505959233624260750) (lf 119852807913502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 981897975981359182) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007261) (lf 999881590043754508) (lf 2007261) (lf 2007261))) (node (node (lf 963853893275631750) (lf 117656804687958) (lf 6936768495413189017636) (lf 963853893275631750)) (node (lf 1107989974287270054) (lf 981879284820557868) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798001593970114710) (lf 126450683117664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 6493929531958414721038) (lf 3260711) (lf 3260711))) (node (node (lf 18144022470673) (lf 963864884028997660) (lf 990910677894496316) (lf 18144022470673)) (node (lf 12685090993) (lf 95665565597742) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563297027211302) (lf 124809334915092) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3539291) (lf 990876590349172756) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384581) (lf 9060679708) (lf 8560145016600784257046) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 8053882908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 102261293056058) (lf 14698504331) (lf 14698504331)) (node (lf 958563) (lf 124809469460540) (lf 958563) (lf 958563))) (node (node (lf 5436088337) (lf 98964973010996) (lf 6936714450018637217824) (lf 5436088337)) (node (lf 3959857203) (lf 6711672862) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199944) (lf 119853479051348) (lf 114912791199944) (lf 114912791199944)) (node (lf 3514795) (lf 990879888347234316) (lf 3514795) (lf 3514795))) (node (node (lf 10805780629) (lf 126450683084807) (lf 990906278237306916) (lf 10805780629)) (node (lf 34638710399003) (lf 6862999539014284247086) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311374549144) (lf 126452293894246) (lf 119311374549144) (lf 119311374549144)) (node (lf 3522869) (lf 999883789201260558) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 918833285130780700) (lf 7969930296323065118788) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 927840485727911988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 1022407285701640218) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408231) (lf 990882087907393556) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 548869) (lf 3506539) (lf 7674638249566820237332) (lf 548869)) (node (lf 99517413531813) (lf 98962489376796) (lf 1044956072983199812) (lf 99517413531813)) (node (lf 55531042054213) (lf 981883680853753908) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642313) (lf 1022425977399590938) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1384601) (lf 95666571690014) (lf 990906277297782806) (lf 1384601)) (node (lf 103915728511147) (lf 8053981212) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531386436) (lf 102262635266106) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974899) (lf 1044959920871243838) (lf 974899) (lf 974899))) (node (node (lf 14026940559) (lf 102263507779642) (lf 8560036935707285307424) (lf 14026940559)) (node (lf 12148170899) (lf 7517011998) (lf 12148170899) (lf 12148170899)) (node (lf 114912656949392) (lf 126450683084884) (lf 114912656949392) (lf 114912656949392)) (node (lf 3260681) (lf 7010501415318493364236) (lf 3260681) (lf 3260681))) (node (node (lf 14564139161) (lf 126450683117573) (lf 8560118003799113007142) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 7600896323561772761134) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1558312547386998810) (lf 1022401787203895308) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3391803) (lf 7674566188674247294990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3375481) (lf 990896381558767636) (lf 1597575)) (node (lf 8486285992611741450374) (lf 102263037575196) (lf 127558248792168) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 98963563479092) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 124809469231136) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 9060728862) (lf 990879889286758426) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 98962489376798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 112158642438220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 124809335472216) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 113255335444487) (lf 7010609512704666730528) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 7600896322462261133356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623812) (lf 981902374027870294) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162391) (lf 7010609501709550452748) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 9060679792) (lf 7305793455477668479024) (lf 18143888236565)) (node (lf 12685107381) (lf 927837187193028654) (lf 12685107381) (lf 12685107381)) (node (lf 122610245099727) (lf 1022399588314824718) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260743) (lf 7674701296663068655630) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1613957) (lf 8926167047) (lf 7010456384819777716246) (lf 1613957)) (node (lf 11879653541) (lf 113257751363612) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 918836586081779770) (lf 5973352521) (lf 5973352521)) (node (lf 7584194605) (lf 1022425978204897318) (lf 7584194605) (lf 7584194605))) (node (node (lf 918828891447050372) (lf 94566926499884) (lf 6936804518712649908250) (lf 918828891447050372)) (node (lf 97318524477583) (lf 981896874993221662) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 112158642667596) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023639) (lf 6789068428839538032652) (lf 2023639) (lf 2023639))) (node (node (lf 98966046916740) (lf 126450682986503) (lf 7969930276531855818784) (lf 98966046916740)) (node (lf 12819308711) (lf 94564711563308) (lf 12819308711) (lf 12819308711)) (node (lf 122609976631447) (lf 119854284406874) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277089) (lf 990906276626694156) (lf 3277089) (lf 3277089))) (node (node (lf 34636831121435) (lf 119852807471132) (lf 990910677626060856) (lf 34636831121435)) (node (lf 12819325103) (lf 95664223289390) (lf 12819325103) (lf 12819325103)) (node (lf 1859747) (lf 1022401787740766228) (lf 1859747) (lf 1859747)) (node (lf 3473749) (lf 1044956069359321102) (lf 3473749) (lf 3473749)))) (node (node (node (lf 598033) (lf 6442680327) (lf 999890386807996438) (lf 598033)) (node (lf 12550791339) (lf 119853479051292) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 102263037788218) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 1022425979412856888) (lf 7449731119) (lf 7449731119))) (node (node (lf 927837190414786694) (lf 98964972666932) (lf 999907979262738458) (lf 927837190414786694)) (node (lf 11215841098488869093392) (lf 8053751838) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192783) (lf 113257751543886) (lf 62128917192783) (lf 62128917192783)) (node (lf 134156258083004) (lf 7674539165976971395084) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 5972893719) (lf 117656804900950) (lf 8560081973902582349860) (lf 5972893719)) (node (lf 1515577) (lf 94566456492076) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 126451891093600) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457325) (lf 7969669057857863204878) (lf 3457325) (lf 3457325))) (node (node (lf 87046200935750735069642768) (lf 94565516541980) (lf 1044957171957956668) (lf 87046200935750735069642768)) (node (lf 1548449) (lf 837768494254080052) (lf 1548449) (lf 1548449)) (node (lf 9076870068535266394310) (lf 1022408384944848918) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473761) (lf 6789122476433113088020) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548871) (lf 3408241) (lf 6936804515414115024916) (lf 548871)) (node (lf 810742502000967812) (lf 98964099989532) (lf 8560262136579375169606) (lf 810742502000967812)) (node (lf 918844288368394372) (lf 98964100251700) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108541313192) (lf 124809469181978) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1138699) (lf 113258757996574) (lf 122060555862038) (lf 1138699)) (node (lf 103915460059277) (lf 94564711235614) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531337228) (lf 1035930177333149754) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 111830139851395718072385586) (lf 124809335308356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 112159112200268) (lf 7674638256163890004000) (lf 11879587985)) (node (lf 12550824099) (lf 126451891093534) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 126450683117652) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 990882087370522636) (lf 3244301) (lf 3244301))) (node (node (lf 50029859676187) (lf 7517011975) (lf 1044956070969933862) (lf 50029859676187)) (node (lf 105015911211163) (lf 837765194913890350) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 1022413881831981068) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522875) (lf 8560009904213916385294) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3473785) (lf 990900779605344276) (lf 1335443)) (node (lf 3825541159) (lf 112156629106716) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 98963563511860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941707) (lf 1022418281489170468) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 837764097616855084) (lf 7969732114849716273178) (lf 1155085)) (node (lf 8707709976289488437388) (lf 98964502642718) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 963882478899740748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852564565) (lf 127558584336488) (lf 7852564565) (lf 7852564565))) (node (node (lf 7748434236364146507923) (lf 113258758275150) (lf 999902482107170848) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 837764096207568940) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486509076) (lf 1035945568885276758) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293463) (lf 999902480764993548) (lf 3293463) (lf 3293463))) (node (node (lf 33537051025429) (lf 9060728944) (lf 7969930285327948841008) (lf 33537051025429)) (node (lf 12685107381) (lf 95663954755630) (lf 12685107381) (lf 12685107381)) (node (lf 14967029966) (lf 1022408384407977998) (lf 14967029966) (lf 14967029966)) (node (lf 3391821) (lf 8560145012202737745934) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 94567060045852) (lf 8559982887014198624278) (lf 319495)) (node (lf 15637815465) (lf 6443139100) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 927843784262795322) (lf 14027399367) (lf 14027399367)) (node (lf 1941709) (lf 1044959919260631078) (lf 1941709) (lf 1941709))) (node (node (lf 25840603750411) (lf 95666437783598) (lf 7010609509406131847194) (lf 25840603750411)) (node (lf 105015105872015) (lf 112158642372638) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 113257214541902) (lf 122609439662223) (lf 122609439662223)) (node (lf 13872496543863466164312) (lf 7969660049559096819724) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 47830836371475) (lf 9060614228) (lf 990910676015448096) (lf 47830836371475)) (node (lf 16577405079) (lf 963864884700430380) (lf 16577405079) (lf 16577405079)) (node (lf 135804653068439) (lf 119854821310554) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195173) (lf 6124985643284297842702) (lf 3195173) (lf 3195173))) (node (node (lf 17044242358287) (lf 7516438556) (lf 8560145037491505184828) (lf 17044242358287)) (node (lf 12819341473) (lf 1035923578652753966) (lf 12819341473) (lf 12819341473)) (node (lf 107598678076773038304280644) (lf 1022413882368851988) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277145) (lf 990874391325884436) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726492) (lf 990893083158052886) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 6711672860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 963872582892437562) (lf 13758980291) (lf 13758980291)) (node (lf 62129454063665) (lf 124809469427768) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731791) (lf 98963563118597) (lf 990910675612794906) (lf 2214731791)) (node (lf 11879702701) (lf 117655797940254) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192721) (lf 113258154295374) (lf 62128917192721) (lf 62128917192721)) (node (lf 1720444884832075838) (lf 8559982881516640485388) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 3825475609) (lf 119855693824090) (lf 7674692301558441803812) (lf 3825475609)) (node (lf 1405189058262794264) (lf 94566456524844) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 103971162662587912732344344) (lf 8456700000) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211569) (lf 6125012664882062114830) (lf 3211569) (lf 3211569))) (node (node (lf 87650737709102135901454371) (lf 95663149137948) (lf 990906279982137406) (lf 87650737709102135901454371)) (node (lf 1450145) (lf 918833285667848244) (lf 1450145) (lf 1450145)) (node (lf 62129454243941) (lf 1022425977131155478) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375461) (lf 990879888884105236) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3506545) (lf 8560117993903508357140) (lf 286739)) (node (lf 56628003266595) (lf 102260219002908) (lf 990910679236673616) (lf 56628003266595)) (node (lf 1630279) (lf 963869284357554228) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 1022413883174158368) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 119855827861534) (lf 6493974574551758274586) (lf 1812062219)) (node (lf 103915728511117) (lf 918829986595848222) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 927853681478058060) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 1022435875957178438) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 112159112331340) (lf 8560081971703559094304) (lf 1543675923)) (node (lf 31339638579221) (lf 8456699934) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134467) (lf 126451354222676) (lf 14430134467) (lf 14430134467)) (node (lf 3244303) (lf 7674638245168773726220) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707979) (lf 8926511204) (lf 8560118009296671146032) (lf 50031738707979)) (node (lf 846779546229620890) (lf 837765196658720814) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 1022424876948422668) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309885) (lf 7010555459613533536270) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1089541) (lf 3416479) (lf 8560226080294565445652) (lf 1089541)) (node (lf 7046766629) (lf 112158239719452) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1035926878395613236) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 1022431475628900388) (lf 1958059) (lf 1958059))) (node (node (lf 81000833945388945089052676) (lf 981879285692973100) (lf 990883187821690906) (lf 81000833945388945089052676)) (node (lf 34637904994319) (lf 102261024309278) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551566) (lf 112158642536524) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023543) (lf 6493893502061884063756) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 117656804573268) (lf 990896382364074016) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 918828888695078956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788998) (lf 117655261184086) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3490077) (lf 999903580276637708) (lf 3490077) (lf 3490077))) (node (node (lf 33537319477261) (lf 94560953024540) (lf 1044956071641022512) (lf 33537319477261)) (node (lf 1548461) (lf 95665968021550) (lf 1548461) (lf 1548461)) (node (lf 193520556703776) (lf 1022421578547707918) (lf 193520556703776) (lf 193520556703776)) (node (lf 3359055) (lf 7969885230639977381902) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1368199) (lf 102263507337244) (lf 7010483406417541988374) (lf 1368199)) (node (lf 3959791659) (lf 8456405020) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 927843786276061242) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 1022424879364341808) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723237347941498886) (lf 95666438012974) (lf 999902481704517658) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 113257214492702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191291231262545068174) (lf 8486466157483194499150) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1007707) (lf 5682272791614206427148) (lf 1007707) (lf 1007707))) (node (node (lf 118207768879251) (lf 8456404999) (lf 1044956070567280672) (lf 118207768879251)) (node (lf 16577454247) (lf 981879283209945132) (lf 16577454247) (lf 16577454247)) (node (lf 9076798002144061571222) (lf 119854821408858) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 5682272792713718054926) (lf 3162407) (lf 3162407))) (node (node (lf 10551816850933027127318) (lf 918828887084204060) (lf 990906279847919676) (lf 10551816850933027127318)) (node (lf 1564857) (lf 1035923579323858990) (lf 1564857) (lf 1564857)) (node (lf 57731273252903) (lf 1022425976996937748) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440987) (lf 6789095454835348815892) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646727) (lf 9060614172) (lf 7674701301061115166742) (lf 1646727)) (node (lf 26941055082509) (lf 8456503324) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 981886980865081402) (lf 14698537163) (lf 14698537163)) (node (lf 13577312605488242360368) (lf 972880880249536572) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288473613) (lf 98964972961844) (lf 1044957169676255258) (lf 3288473613)) (node (lf 11879686289) (lf 119854284357662) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461164236816) (lf 117655261069396) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3227907) (lf 6936696424625011425292) (lf 3227907) (lf 3227907))) (node (node (lf 10805780631) (lf 119855828156506) (lf 7969876235535350530084) (lf 10805780631)) (node (lf 1515689) (lf 94566053969964) (lf 1515689) (lf 1515689)) (node (lf 119311374549144) (lf 8456700004) (lf 119311374549144) (lf 119311374549144)) (node (lf 3375413) (lf 7674539167076483022862) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 95665565057052) (lf 122060556189758) (lf 11476983971)) (node (lf 13624713411) (lf 918833288083767348) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 124809469149206) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506533) (lf 6936714443421567451156) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 990895282047123476) (lf 1204357)) (node (lf 11745435815) (lf 102261292744732) (lf 1044956073788506192) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 981883682867068980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 1022425977802244128) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 8926396446) (lf 7231844337501482516506) (lf 11476770955)) (node (lf 130304812884133) (lf 95665967710238) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 112156897607756) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 1022435876628267088) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 112159112495180) (lf 7674674284960909033504) (lf 10403094675)) (node (lf 31339638464533) (lf 810742497637990444) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 8456634452) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3227925) (lf 8560081960708442816524) (lf 3227925) (lf 3227925))) (node (node (lf 119857170497674) (lf 126452763656294) (lf 999902483180912688) (lf 119857170497674)) (node (lf 33539064504349) (lf 918829987938271278) (lf 33539064504349) (lf 33539064504349)) (node (lf 990912328639266970) (lf 124809334849548) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293509) (lf 7969822180245194080270) (lf 3293509) (lf 3293509)))) (node (node (node (lf 565253) (lf 3441023) (lf 1044956069761974292) (lf 565253)) (node (lf 11342766245) (lf 113256140750876) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 7600977394952135344186) (lf 7047028807) (lf 7047028807)) (node (lf 1071986468854513834) (lf 1022413883576811558) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 112711552868493) (lf 1035922479140667399) (lf 7969786158045244817434) (lf 112711552868493)) (node (lf 91277957943850287122169870) (lf 102263037575198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 112158642569292) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523800679) (lf 5682263784414951669772) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980732527781374738436) (lf 9060483156) (lf 990899680899006496) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 927836089694666796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 117655798153302) (lf 135804653084887) (lf 135804653084887)) (node (lf 3522847) (lf 8560172032700990390284) (lf 3522847) (lf 3522847))) (node (node (lf 10478020867438799962124) (lf 112155286552604) (lf 8560136028093227171896) (lf 10478020867438799962124)) (node (lf 69823216705583) (lf 981880382990008366) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 1022435872199081998) (lf 843875) (lf 843875)) (node (lf 3342673) (lf 990906276760911886) (lf 3342673) (lf 3342673)))) (node (node (node (lf 204807) (lf 8926167068) (lf 999887088273063958) (lf 204807)) (node (lf 11745468587) (lf 117655261069340) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 102261292957754) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 124809335144496) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198697611) (lf 95666438127662) (lf 990896381961420826) (lf 113811198697611)) (node (lf 1450033) (lf 6443139102) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 981897976518230094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007229) (lf 5903651734897633214476) (lf 2007229) (lf 2007229))) (node (node (lf 1253401) (lf 1035945571099918422) (lf 7010555471708161441828) (lf 1253401)) (node (lf 1107989974287270038) (lf 981879285223211052) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777753) (lf 7517012064) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 6936651389728249266190) (lf 3309863) (lf 3309863))) (node (node (lf 53328528793629) (lf 981879282806915100) (lf 999917877149237308) (lf 53328528793629)) (node (lf 12685090977) (lf 95665968250926) (lf 12685090977) (lf 12685090977)) (node (lf 135805324288167) (lf 1044959918052671508) (lf 135805324288167) (lf 135805324288167)) (node (lf 3318163) (lf 999883789603913748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646725) (lf 8926511132) (lf 990899680227917846) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 8456536092) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 1035930175722487866) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 1044959920737026108) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 102263507550266) (lf 7674584212968361459744) (lf 5436219409)) (node (lf 3959840787) (lf 7516979230) (lf 3959840787) (lf 3959840787)) (node (lf 941365585509941392) (lf 119854284357716) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3383707) (lf 999887087601975308) (lf 3383707) (lf 3383707))) (node (node (lf 12416393365) (lf 126452897726560) (lf 999913477492047908) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 810743596881182766) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564262040) (lf 8456700016) (lf 14564262040) (lf 14564262040)) (node (lf 3227961) (lf 8559982882616152113166) (lf 3227961) (lf 3227961))) (node (node (lf 88253503491431971867082756) (lf 927840484519739420) (lf 990906280384790596) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 927840486801653812) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 1022413882771505178) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424615) (lf 8560027921910960783380) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90119) (lf 3539307) (lf 7969786154746709934100) (lf 90119)) (node (lf 6641602578041397330052) (lf 98962757812252) (lf 990906280519008326) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 98962489638964) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638249672) (lf 1022431474957811738) (lf 15638249672) (lf 15638249672))) (node (node (lf 1646745) (lf 98965106622494) (lf 999913476552523798) (lf 1646745)) (node (lf 97318390292621) (lf 8456634396) (lf 97318390292621) (lf 97318390292621)) (node (lf 12248998395249496195084) (lf 102263037919290) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 811091) (lf 1022425980218163268) (lf 811091) (lf 811091))) (node (node (lf 10805715085) (lf 102262098051079) (lf 6789194540624220913696) (lf 10805715085)) (node (lf 1532083) (lf 8053882910) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 7516979284) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 7231862344203410636812) (lf 3293449) (lf 3293449))) (node (node (lf 7969822190145161576596) (lf 126452763508836) (lf 990906278371524646) (lf 7969822190145161576596)) (node (lf 105016045559979) (lf 837765193840148526) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696388194831515674) (lf 1022405085738827788) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440955) (lf 7969714093854136991758) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3408249) (lf 999903580813508628) (lf 1204363)) (node (lf 1384489) (lf 927853678659469340) (lf 1384489) (lf 1384489)) (node (lf 127007486173379) (lf 98964100350004) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 1044959918857977888) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 783720902088310828) (lf 999887088541499418) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 98962757812254) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 963882476886474828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121131109) (lf 124809469689944) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 963883579015348302) (lf 7674692299359418548256) (lf 14161207443)) (node (lf 99517816152213) (lf 837764094328520748) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544182333624451366932) (lf 981902374564741206) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211543) (lf 7674692288364302270476) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 8456634373) (lf 990899681972748336) (lf 18143888236557)) (node (lf 12685107373) (lf 927837188803641390) (lf 12685107373) (lf 12685107373)) (node (lf 122610177982670) (lf 1022401787338113038) (lf 122610177982670) (lf 122610177982670)) (node (lf 3293511) (lf 7969849201842958352398) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 9060728837) (lf 7674539171474529533974) (lf 1105927)) (node (lf 12416524453) (lf 113258154016796) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 918836586618650682) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 1022431475763118118) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401540) (lf 94566456066055) (lf 7674674281662374150170) (lf 918828891648401540)) (node (lf 105015240155279) (lf 112156629106718) (lf 105015240155279) (lf 105015240155279)) (node (lf 113813078204559) (lf 112158642733132) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440295481) (lf 6936642381429482881036) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 98966248267908) (lf 7516880901) (lf 990906277968871456) (lf 98966248267908)) (node (lf 12819308695) (lf 94565516869676) (lf 12819308695) (lf 12819308695)) (node (lf 118211661586583) (lf 119854821277786) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326241) (lf 990910674673270796) (lf 3326241) (lf 3326241))) (node (node (lf 18144022421519) (lf 6442696732) (lf 7231979464182001549372) (lf 18144022421519)) (node (lf 1564847) (lf 95665028595758) (lf 1564847) (lf 1564847)) (node (lf 59930430971941) (lf 1022405086275698708) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490133) (lf 1044957168870948878) (lf 3490133) (lf 3490133)))) (node (node (node (lf 335897) (lf 9060483100) (lf 7010555464011580047382) (lf 335897)) (node (lf 11745452171) (lf 119854284357660) (lf 11745452171) (lf 11745452171)) (node (lf 6107521091) (lf 8043744288718243676218) (lf 6107521091) (lf 6107521091)) (node (lf 16040911055) (lf 1022431476971077688) (lf 16040911055) (lf 16040911055))) (node (node (lf 927837190347636870) (lf 98965106982964) (lf 7969930273233320935450) (lf 927837190347636870)) (node (lf 91882494582086001678942224) (lf 8456405022) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 113258154197070) (lf 62128917192781) (lf 62128917192781)) (node (lf 1720444884832141422) (lf 7969687071156861091852) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214797333) (lf 119855827910746) (lf 7674674287159932289060) (lf 2214797333)) (node (lf 66524279119897) (lf 1035922479141126188) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287332377) (lf 126452293746784) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522861) (lf 990874390923231246) (lf 3522861) (lf 3522861))) (node (node (lf 10625756950164750401552) (lf 94566053412892) (lf 999906882167013438) (lf 10625756950164750401552)) (node (lf 12416589985) (lf 837768494790950964) (lf 12416589985) (lf 12416589985)) (node (lf 9076870068535266394278) (lf 1022413882503069718) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490145) (lf 6936696429023057936404) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 7674674278363839266836) (lf 155659)) (node (lf 810742502202318980) (lf 98964502642716) (lf 122060556255302) (lf 810742502202318980)) (node (lf 109964384813188) (lf 98964502904884) (lf 109964384813188) (lf 109964384813188)) (node (lf 128108541313192) (lf 1044959918455324698) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1006739467) (lf 8926167070) (lf 1044956069896192022) (lf 1006739467)) (node (lf 103915728511141) (lf 94565516541982) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 102262635364410) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 124809469526084) (lf 2023669) (lf 2023669))) (node (node (lf 14027071633) (lf 112159246417996) (lf 7969786161343779700768) (lf 14027071633)) (node (lf 12550824083) (lf 126452293746718) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 7517012052) (lf 6107586627) (lf 6107586627)) (node (lf 3260685) (lf 999889286625263628) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 9060614244) (lf 1044957170481561638) (lf 50031738724379)) (node (lf 855787295844221098) (lf 8486340039101441851438) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733439131) (lf 1022418279878557708) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195197) (lf 7305649321597894688782) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1597587) (lf 3506553) (lf 7969930269934786052116) (lf 1597587)) (node (lf 7046766631) (lf 112156897542172) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 98964100382772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 1022420480512458788) (lf 1941675) (lf 1941675))) (node (node (lf 42333143965709) (lf 918828890909671468) (lf 990882088310046746) (lf 42333143965709)) (node (lf 1433647) (lf 918836583665713182) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 981896877409255500) (lf 1695823) (lf 1695823)) (node (lf 7852564533) (lf 127558584352872) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 113258758340686) (lf 8560136014899087638560) (lf 1220629)) (node (lf 134702591025301) (lf 837764097147093036) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 117655261151318) (lf 1761367) (lf 1761367)) (node (lf 3326231) (lf 8560136003903971360780) (lf 3326231) (lf 3326231))) (node (node (lf 33537051025421) (lf 8456699909) (lf 990906279042613296) (lf 33537051025421)) (node (lf 12685107373) (lf 95664223191086) (lf 12685107373) (lf 12685107373)) (node (lf 53332287299617) (lf 1022413881966198798) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440973) (lf 7305793436785970806798) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 98964972404764) (lf 6493974572352735019030) (lf 581639)) (node (lf 15637881001) (lf 6711574556) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 927843784531230778) (lf 14564270279) (lf 14564270279)) (node (lf 1941677) (lf 1022418282294476848) (lf 1941677) (lf 1941677))) (node (node (lf 43433863667727) (lf 95666572099630) (lf 7674692296060883664922) (lf 43433863667727)) (node (lf 131403384938639) (lf 981897974504865822) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 113257751412814) (lf 131405532684431) (lf 131405532684431)) (node (lf 13872496543863466164280) (lf 990873291277369356) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10256524826167014998022) (lf 8926462036) (lf 999917875270189088) (lf 10256524826167014998022)) (node (lf 12819259543) (lf 963864884968865836) (lf 12819259543) (lf 12819259543)) (node (lf 135804116066455) (lf 119855223963738) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227941) (lf 6936642382528994508814) (lf 3227941) (lf 3227941))) (node (node (lf 34636696870935) (lf 8053309468) (lf 7969876248729490063420) (lf 34636696870935)) (node (lf 1564861) (lf 95665028628526) (lf 1564861) (lf 1564861)) (node (lf 107598678076773038304280612) (lf 1022418280415428628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342681) (lf 999881590580625428) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1187975) (lf 7516422149) (lf 999900282412793878) (lf 1187975)) (node (lf 1417261) (lf 126450683084828) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 963872583295090746) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992464) (lf 1044959920468590648) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473615) (lf 98964972896308) (lf 999917874867535898) (lf 3288473615)) (node (lf 11879702697) (lf 117656200593438) (lf 11879702697) (lf 11879702697)) (node (lf 101553310987325458780586000) (lf 117654187327572) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884563640382) (lf 6051252709085342334988) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972959257) (lf 119854284357639) (lf 7969840206738331500580) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 1035922479812231212) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048106303450790821912) (lf 126451891093604) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244337) (lf 6493947546356924235790) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 95663954444316) (lf 999913479236878398) (lf 11208532131)) (node (lf 855787295642878112) (lf 8043699249423435006004) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 66527500755045) (lf 1022431474689376278) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 999887088138846228) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3539313) (lf 7010609506107596963860) (lf 548883)) (node (lf 10846892702916925472774) (lf 963872580610506780) (lf 999917878491414608) (lf 10846892702916925472774)) (node (lf 56630687899719) (lf 963869284760207412) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 1022418281220735008) (lf 892971) (lf 892971))) (node (node (lf 2885804043) (lf 9060483102) (lf 6789122479731647971354) (lf 2885804043)) (node (lf 130304812916909) (lf 95663149137950) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 927853681880711244) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 124809335324742) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1035940073407561804) (lf 6936804522011184791584) (lf 1812111379)) (node (lf 29140480991253) (lf 783720899605282860) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 126451891093588) (lf 14430134419) (lf 14430134419)) (node (lf 3260687) (lf 7969786150348663422988) (lf 3260687) (lf 3260687))) (node (node (lf 120409073868947) (lf 9060728932) (lf 7231970450385677025328) (lf 120409073868947)) (node (lf 855786745484361882) (lf 7600977388355065577518) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867210) (lf 1022425976460066828) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 7674638246268285353998) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106501) (lf 3359103) (lf 990910675210141716) (lf 106501)) (node (lf 3825606697) (lf 112158642372636) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 98964100481076) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 1022435873675477028) (lf 1859787) (lf 1859787))) (node (node (lf 81000834017446539126980612) (lf 94567060471852) (lf 8560036932408750424090) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 1035930175722176542) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609573945547) (lf 1035940071327170636) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523817079) (lf 7010402336126691033100) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801155093) (lf 119855693643860) (lf 999903581618815008) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 918828890037256236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 117655798054998) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3522845) (lf 7305793435686459179020) (lf 3522845) (lf 3522845))) (node (node (lf 33537050976269) (lf 95660598870044) (lf 7010609525898806263864) (lf 33537050976269)) (node (lf 12685058221) (lf 963865984212058158) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401054597152) (lf 1022424877082640398) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457359) (lf 990900779202691086) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1630343) (lf 102263641554972) (lf 7674566193072293806102) (lf 1630343)) (node (lf 3959808043) (lf 117654187327516) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 963872580610719802) (lf 15638012101) (lf 15638012101)) (node (lf 8523751535) (lf 1022425978875985968) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370723245044590043142) (lf 95665028186119) (lf 8560136011600552755226) (lf 81605370723245044590043142)) (node (lf 8781505959783715651726) (lf 113257751363614) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 963883578008715342) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1007675) (lf 5903633720499123699724) (lf 1007675) (lf 1007675))) (node (node (lf 14429659287) (lf 9060728916) (lf 1044957170078908448) (lf 14429659287)) (node (lf 16577454231) (lf 981879283478380588) (lf 16577454231) (lf 16577454231)) (node (lf 9076770979996205891734) (lf 119855224062042) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211559) (lf 5903633721598635327502) (lf 3211559) (lf 3211559))) (node (node (lf 10551816850933027127310) (lf 927836086473162780) (lf 999913479102660668) (lf 10551816850933027127310)) (node (lf 1564849) (lf 1035923579860729902) (lf 1564849) (lf 1564849)) (node (lf 108203214782563847118798918) (lf 1022431474555158548) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473755) (lf 6936669407425293664276) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1187973) (lf 8926461980) (lf 990896381692985366) (lf 1187973)) (node (lf 33538393350157) (lf 126450683117596) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 981886981401952314) (lf 13893197963) (lf 13893197963)) (node (lf 13577312604388730732592) (lf 1022435875286089788) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957261) (lf 98964099989511) (lf 6493992592248802672672) (lf 5435957261)) (node (lf 797232803100295312) (lf 119854821228574) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858317001) (lf 117655797940308) (lf 114912858317001) (lf 114912858317001)) (node (lf 3416479) (lf 7674566187574735667212) (lf 3416479) (lf 3416479))) (node (node (lf 12416393367) (lf 6711672839) (lf 990899681167441956) (lf 12416393367)) (node (lf 1515673) (lf 94566456623148) (lf 1515673) (lf 1515673)) (node (lf 14564376728) (lf 126451891175526) (lf 14564376728) (lf 14564376728)) (node (lf 3424565) (lf 7969687072256372719630) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 95665967710236) (lf 1044957172092174398) (lf 1351717)) (node (lf 13624729795) (lf 918833288486420532) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 1044959918186889238) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539301) (lf 7231862348601457147924) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 999902481301864468) (lf 1138823)) (node (lf 15503532199) (lf 1035930175722176540) (lf 1044957173300133968) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 981883683269722164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 1022431475360464928) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 9060614174) (lf 7305631313796454940698) (lf 13624254603)) (node (lf 130303739076749) (lf 837768490630152222) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1035940071327039564) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 124809335406672) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 112158642372613) (lf 7969822190140798730272) (lf 12013707411)) (node (lf 33538661720085) (lf 810742498443296812) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 8456699988) (lf 48933972369477) (lf 48933972369477)) (node (lf 3277077) (lf 6936804511016068513804) (lf 3277077) (lf 3277077))) (node (node (lf 119859250946194) (lf 126452293746693) (lf 8560136023695180660784) (lf 119859250946194)) (node (lf 33539064438813) (lf 918829989012013102) (lf 33539064438813) (lf 33539064438813)) (node (lf 999919527894007962) (lf 124809469067276) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3342661) (lf 990893082621181966) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155205) (lf 3473791) (lf 1044957169273602068) (lf 1155205)) (node (lf 11879653543) (lf 113256409186332) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 918836584202731578) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 1022418281623388198) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 94566926385196) (lf 990888685379911706) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 927853678659469342) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 1035940071998275660) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800663) (lf 5903624713299868942348) (lf 8523800663) (lf 8523800663))) (node (node (lf 810731505810817156) (lf 6711574533) (lf 7674737335355692335136) (lf 810731505810817156)) (node (lf 12819308723) (lf 963864884029325356) (lf 12819308723) (lf 12819308723)) (node (lf 122610110881943) (lf 117656200872022) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178785) (lf 7969885229540465754124) (lf 3178785) (lf 3178785))) (node (node (lf 10478020865789331144716) (lf 113254932398108) (lf 7969930289725995352120) (lf 10478020865789331144716)) (node (lf 69823216705567) (lf 981880383795314734) (lf 69823216705567) (lf 69823216705567)) (node (lf 811043) (lf 124809334865934) (lf 811043) (lf 811043)) (node (lf 3375445) (lf 990910674807488526) (lf 3375445) (lf 3375445)))) (node (node (node (lf 335879) (lf 9060384796) (lf 8560009908611962896406) (lf 335879)) (node (lf 11611234467) (lf 117655797940252) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 1035930175722389562) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1044959919931719728) (lf 7449927727) (lf 7449927727))) (node (node (lf 783705509597364358) (lf 95666572345390) (lf 999903581216161818) (lf 783705509597364358)) (node (lf 62125695688749) (lf 6711574558) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 113257751511118) (lf 1712209) (lf 1712209)) (node (lf 1941725) (lf 6493947545257412608012) (lf 1941725) (lf 1941725))) (node (node (lf 1677910037) (lf 117655261069319) (lf 7969786163542802956324) (lf 1677910037)) (node (lf 1107986675349635222) (lf 94564711661612) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332287348821) (lf 8053882976) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375405) (lf 7010438366023221690382) (lf 3375405) (lf 3375405))) (node (node (lf 53328528793625) (lf 94564442800156) (lf 8560262131081817030716) (lf 53328528793625)) (node (lf 1548473) (lf 95665968316462) (lf 1548473) (lf 1548473)) (node (lf 128108608413863) (lf 1022401787874983958) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375457) (lf 8559982885914686996500) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253521) (lf 8455946247) (lf 999906879482658838) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 126451354222620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 102262098362426) (lf 44535388921925) (lf 44535388921925)) (node (lf 958515) (lf 1022424880303865918) (lf 958515) (lf 958515))) (node (node (lf 9731956877) (lf 102263641866298) (lf 990882088712699936) (lf 9731956877)) (node (lf 1482931) (lf 8053850142) (lf 1482931) (lf 1482931)) (node (lf 941365585509941392) (lf 119854821228628) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3178761) (lf 8560009903114404757516) (lf 3178761) (lf 3178761))) (node (node (lf 14563877013) (lf 7516979205) (lf 990910676283883556) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 810743597149618222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 1022395190134030348) (lf 1794139) (lf 1794139)) (node (lf 3277113) (lf 6493974567954688507918) (lf 3277113) (lf 3277113))) (node (node (lf 88255274414891845003001860) (lf 98961684070428) (lf 8560226106682844512324) (lf 88255274414891845003001860)) (node (lf 55530505150531) (lf 927840487338524724) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454227497) (lf 1022418280818081818) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457383) (lf 7010510426915794632724) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p30821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e440088370c4e11845ff838b17ce1b4c37386ed245a0ef498852d18b761fb43d585d104f212322bbcc2f17ea303420388f523a2104c229857723a91ba636986e90d0a0df2966c67105ba0b4a926c50d0b051ed641c87b4a45b1af432e86e6a343040c07046fd8c6e1a742ce46f784ca4baa1c5c38b17021bbe13283c5075249321c5c3a90dde1bdc1c546ef8dfa1bbc60e8a0d03122aac99086630da61ce441d922d25ca1bc21c5c7ad071618fc506864d0c9e30345fa8c37164230bc20380b1091a15de2738c2687171bf43778c1d032e06642bb858d0b2a4c8461b838b11ea23e49768a0d0aee4a841c68b2123920b7c8d0814507da40940d9913487171bf431a924d07164b42943c30725a148b62bb85a5184e2ffc0ee92868ddf1bf40c486d30dde4c8433186d310761bb23e9c46b09451bf699086630da61bb441d86f70fa61bf460e8aab259a4b7a37ec8f511f248a455585a1184e30345068bf503ba4c8433186d30aee1bb441b86fd0fbe16d42d984e10abe2ffc2d28c14a45348a41ca922d061a0c3c97e53258e8a4c8e382806ca45318ec134826b24511df6411877ca6430f0455547818fba1e0296fd2df0b054c7e2ef860ca6371bf43af53178cae1b9a401c8030c4d4be6350830d061e4be42cf53158a3200ca939c265078a0e4a79ac2650c79164641c87d08aef0ea45068aab0b2230740c686d50aee30ec61b86570dda20ec377c6f70fa64b342c1459187522aac6138a0d03ba23d498a85a117ea1bbc2c88b21018a02c477e857707b23cd2377c19908f649cc98d4591a62a1b6c2d08bf5181a4c5c5558c27141a0774183826111f223d41ca838f032e163c2c883b925da18f435186530d6a30ec37788370dfa1f7c2da84e7186d4c7636986eca63709ac0cc8394a633020c04381e8a62f2aac6138a0d03ba18fc3278b21185e30dc058840709ce12343d686f70fc216d298acaab184e28340ee91530aee4c4e1ec91f4a6231afc61a8b81182a4b0e21486088fcf19843764577877215da37dc6fb0fcd15de9228b81078230ea2b9c06d25860dba2acc573010e15da2a9c5590d32154a987c47708e600ca986c6d30d7a1974374530b849a18322edc5bd0bb54c262e0866708521b042f452e188d64b82983c0b114194c162e085c504494c0e37e88010c4d4c060588f348fb31bec3ec52ff906a1f4a97ec47b25f14bee054819725f311e40195253860e494a236c47108da00ca97bc6e70a0314043e952f5805e0672979c5ed0bb14bc63fe883ca5df1a0c37352ed8b86171401952eb87864ba61838396a5cf1afc37347b190261ec2972c6bf18294b8e917880aa5c3194495052df831a283296ec65725b71b4c37452d98dfa20dc37352d7860e0ea496847fd90561ff296ac25305be0aea969c6270fae204c40152d18c6a494a967c5090a691b9e36986e6a59b142c60652cb8fa220e43d5476990261da2964c6d304ae0ef415f86f10ed2204c41f52c78236050a962c36d00da4b0e3bf870590121c12960c3f308590cf6021823d03de082a199c3330d2a0cf205fc03f052a02fa95fc71b10661d0295ec5130b314aee07981e2a573048408f86a2a56f0c041c752b58d8a056a959c2ff06b918263618608a56314e429e86a2a22b4ac4883823b22294ac611b8239224545469589151088e4512958c449088a452a89fc43b088a44fa957c5c10bc218f2956c1ef04114aae02b83f708d610aa954c05504ba097c11252a7847e08f415252a583ea09b2951c239046a441c14890f8a543098431e529f830a117494d529d8cce11ac31e529b80aa0904045413f823a04fa94cc23706d10e360cd819d071a165431e5297823a05f409f52958a92150c3515293889a12ec281529180ae1144045528f8f42030432882a4a51b0e240cd528b88b6183a3d0c03f017d1d36419874c8003004c003800100da107437f88310f414a261dd9287819e075a942c3830d16161a941c1fb07421be2940c45b011549fe40d882b0f0d49f608d81448f5f1b4c1df925b24961bc237cc4070d5a02c42dd85d10fe21be43b187af248e1894245527b80fe15d2402c7b30c4e1bec40252378a12157c29a4b0ba46e2c2a919c5132466167c23c842ca4f320e43c15277a4aa16c293ac8390fbd140637b883a89f713ec0418500a4e71a842cf5227a44e167a938c4e10b6949be13083a707251e1636987850f161bdc37d883b0fb21b9c30e8584a48f192c923526d8c9e0ed4154526b86020cea934c0ad03ee0aaa933c39107261a54932c62f0dc9498e36286a2a4c311bc2ce525f8da6198423286e70d06160292ec64d08de1b94349859ca4b71b4c1df818b073e09541c05259874207ec09c8ff4a4af06441c25255a45e1f7a929c3c3071d48de91b8d76a4a3144c2d284750b2d493e28985a508ea167a926c307071d492e41d9249906a1e12923c0b1050148f617d837ca46f35e491e8c89075248dc1dc83c117aa4916183924384ca0e3a91bcd790d6e1b4c91b52418d1e0d7291fc4e10b6148f66bc86b70da60efc91bc6eb106e1bf43ef9236a477115c30752398322095c2c1868b070948de68a8a7f246b15940ee85b2a46711d4289859ea4631b542858580a45f20e441b522d8b3a1a841ca522b816206f2914c59d244f146428d80328c13170433482230bd1181e30380890c11) (ReplayFast.packedGroup 6 0x4eae127860ea7531dcc38053a782fa050a9d2c0a101cd4e8e95c8142a7431c043b982e8a73f17bc951c64725454c869909230a73b08ec1168818a71f07740c6938ea737101c2af85090d5a14929ccc153272f1c9437a5395814246829c9c0a101c10bc617882ef01154e4617d8384a4570774915538f8b064e363e885b2a71717349c4c525270f1f1c3fa537f820a03929bec5650b614dbe08781e8a6b714ec2bd534b8a1a118c2c0533f88ca1602997c2f505e6022a990c52525ab1f0c3ea52d18d52159436652c98e021dcc17552a3880e1732947c25707094a363e58534a49b040c07240cb8196493226ac63309a9495e1f9842ea49b1bcc37a52398ac21b32918c463246148ce3699320a39b00dc99f4839877648e241ac05126f920ce185935a8fff118c3ff4831a65a4b42415c03f251d20a633192c8904708ec951482180ae48ca37cc64b0df1207e36b9256903b1b4c9bf48198b7a4dba32fc6d30cbd204e0d9934a90231b5c8e6480980964cba161c0550585201e369924c8ff3196c96a47ef81364a321c0c6d7070117362dd85cc827700e409d45d78b7a175a0ffc03b03fd07f601d81fc881700f42054409807a102205bc037016d02ce01b80b2816b00dc05a40b9806e02e20a9c04b02a505460258150829f012c0a740d18092034206ac04901a9034e02480d281af012406b4219809a086210bc04d042d080601d82008437013410d413d807204f220fc04f083d10860278420883b013c20e46eb8da61baa2ecc5bd0bb11d8641a87608e6720d439947ad906a1eb23e0c8350f811fa641a87ee8e0f20e438341ed907207b23e4c8390ff11eee41c87c88eb720243ad475190121d42387c8090e1d1dc640487708e2f202438b47a590121eea3ccc8090f49006641180188eb3208c3ac472990461ca238ec8230e391dee3cc877a8ecf1e643b3473d8f321cf239bc7990e6d1f1e3f487c68f671fa43d9473b8fd21cea39ac7e90e69200e40988028fe3204c40847dd905620a23bbc82b0eed1f0e41587c28f3f20ac3f847978f2e1e7a3e7c7970f9d1ef63cb87bc8f531e5c3d447958fba1e523b9c7dd0ee51d763ee875c8ea71f743a9479b90661e6a3c7c8330f1d1bce41886f28eab20c43aa468d90421a323a4c81f0d191c2640e868c8e0f20643464627900e189a0f6c74903d901b6384806c8e031c1c03646ff8e0201b237ac6ff00d9006637a8018a70b101c32386ad091602b415581f70ba11e363c6879910864b6a979c6550b7a4bca3f3c6d30fcd0df636b837c870b1b5c1c2437f8dae0dfa1c1c6d70705161636a85848b031b542c045838daa160a2c3c6d50b0d173e2dd85ce8ba316ec2e852838c964a0a9b5c05726d54da60289368a34301448d052b580a64ad205fc109017d4b1e02092c6a583015c96053838cc24b9a956c23d25594a5e0209296827f010409f5381849e4a2a112c055044910be02b842e8867015c219442d80ae10b2215c057085510c602b84308413010c104525d8b424972062c03f0189030601f80c087f7170c1fd4145808205120a0c0410281038e02880e281cf014407345e98b8217a293ec04124f9056e029815a81cb014407240df80a2037a070c05101c1030e01f80c2818f00fc06341438082050a0a3c041028d179e2e085e68bcb17042f242078086081a107c043041d082e021820a841b010c106440d808a1032208c0450821103e022840e88270114209536d80a24db2011c04300454c1602a9304a6ff0f0432f46f38de600629bec0df01464dee052863ca6f316340cf5377885e170c1fc86a2a6e31a8c0969370a6eb18e413582690d464dce28a851700654dc631c863701564bb29b7c65d0bb14db608284b926d14dae1fb842ca6d30294070536780a2015416a53658c9207ec13d46f180ae154a32fc65f0d7a1bc29b1c5c50c72082c1535361a27a172487f535f9e6640940d89134a6bb06940d88ee8a6b74cb40168123044a0d8a9acd03b03623d22011c0730046082a9abd0a520b607347c45355803e00840ce5353a45e1fb298dc16925891e0e98d8782a6a31de43b2c8130ec94d3e2329230a47b06ac6fc51cd84ae48f28e3d1c723991ede40987b6a38f17248e3534da6963bd40d59098a69706940d88ee2a6930c843f9c7f310261de29a3c7f110561d8a9a2c5070d4549fe93f868ca68707ec717534184523932999d33300d94cfe036933301714cf69658484a6770f1c16b533990261fca381c8230e0601b23a3c7bd03ca1e5c3a344f389e64b96972806c85870b0c112472590621c9299bc4b1266b14cc493532783ca4c9c394471b90661c6a999c70b0e014cc63a181e6a65f04540a8532d80a601541b1532b8d5e206e415881b0d194ca639f871390621c4a993c8230e854c8635e865d09ae105437892f10bad1c2e419870aa623014c02a835ea5fb043c04552eb8f7e14a2382c06d0e0a1f32972c70310461ee23a7c8230e9d265e4ca899701154b7e082808a83430614045419f8342009c0cf52d186c60d6c091817702b54a160ee85b488db0c3c186846ca4eb1e343cc87da906f16d43e8d2750fa11f2e41587ca9003044404547ff8dae063c94246ed8f321e322bbc8130ffd0e2e61d838b17ce193c5908255186e195c61785bb0c9a2fd437086df0da618fc60684070d5a15dc61384e725a2)) (q (ReplayFast.packedGroup 6 0x1b324f6c9f513ee1adc32b86e7107a1f744f685fb13e127b635b89ef2a0e27b4366439381360e4aa93c3a924a54a762e0929caa4b09841d39252aa470ec419a5521a9f2173a4f6c56513d9547e17f86c506b9547638680b2aa3703d417280b30e161db2a8cd2db0c3e0df2a8bc6cf2a2b1f744075513a8f24b6aa88d3390fad543e3d987f4862b0c54383550d8cae190c273866eaa1709541be5507aa0e27d2a84c2dd0ce1541e35489ecaa0b1b0c35154eb8cae1adc2fd94eb25b5540e15282ab05ea03029d9c83f107a4ce43ee85cf0d9e07dc9d955018d360cd2a79d4f3107d53fe180926b066a05f40a047e98fd22032a49d493107953f62fd85cf29f21b3aa7dc5fb0b9953e63f48826a8834ce4a2048178ece205aa7bc2ad0552080c1318032a9eb17b42e654f38fe219c2a78d2550dcd53be97186e6a9db05fc2ba54eba5c619baa74cb0b1ac50556016802702aa51eaa73d2b90f39539615c8216a9c703b40e181e2824b049c09286a2a9c3026407f87a10182529c06f846b0cd61e5a256c66905a51296a6d86f4894312b431684a489231284248863c8e8f03ec3a384eea9bf0c3413483948e4704ec1b487810e4104f621b83f1027a1c8c204479d82f605023a9c7530f39537607d87b909de12bca5354db8eaa085ca6cc2af01bd535e01b80f70de9535622d85048e5f06c409e44db8f521cba26ac4d509b5534e027804b21050b9e380877305cd53460888504a99f126c28254cd8216140a5a8c14f002a085a59fcb510aca158c59f4b519692157c5a847978ca2506a391c7970e45532e3928808a99310f438154c78d8619a411185e6a98b18b431d82a4a987193ca60c6b30dc952fe247849d0c790d86119803b0096058c991435986c21a6c1ac54bd82d604542998152a97704a435154b98cce1b0c2f354b7822a04f2a5ac2ff0d4501ae0f9820a80d301a4032806b03fa1d4c3908711296704ec00780b2a96301a40328011002a52c21a6c11d02810d0e1a683430d4552c6059944f027952be04d80c0a95b029c0ce54ab87e61032a54c30b0065035604780d4a94f026407f80e08dd348bc93c86e8a94b1a7c34b835ea9471b5ca5088030f1220fc37454a18d021a24a4fd2db24960df2a4ec2450415526e987945aa933091c1044017a64601b439587a902a6005c20e5497888a16bc07d84f2a92b02643d054938fba1b3aa48c6ad0d5e1a9c606548f8da252363838824a21b03bc076910ca9170254069548981f603c47bf4ff7807200f401d8ff6a90f08ac10d5485888a3a8aa41c1eb043152062e184a70896103aa3fc7530e0151f688891b1a36216bc8d7547ba6e6155292bc44b24ad51e63ee883ca8ef07ac0fe547585220822a39cddd063e38eaa38c6db28df103c251546da63a51ae92a85b48f0b1e142c69454a8d30c1c931546782fe051aa32c6950729518e1878394a8c3157c09c945f8a1214a2a2ec107018d50f633382210bd125c609d871b0e4d1e163c2897112da1b8ca1e85a8a8b7199c31e545981360672a2bc66325b53e0e0e68f82a87b0c1c36283c30db650f2a2ac3a928a70c1c1e18390a8a3157c2d954138c8e504aa27c70f0e3d122e231848aa89b04e4295544b984a35740fd8b60a8931adc3755447a88a33d42b28d3ca88b158c2af8d1aa87b4dd41c7543b84460d8aa00c12302b54d1612993fc98a331442708c448f0b4d143c2481f8fb61f643768841285d1e16a00943b287a160c2c286830d16142c312878518c20efc40f543d8fb61f642c8943d0dda21043ef942f18fe318491a8c8ea88701fc0a0543d8fb221043ed86ed285e28829a2c3a90afe16a4a1e86db060e0f0c3628391071e062431c93450b0550f62bf85a907521f6442086db287951060fb85cea87f199c36084290bc950f618383c30d8a4cb41c7924326ea268c4d488d50d6e50c2a1dcd6b1a3a35f4543850b287315949c7543788ba1842a1ac139150d50ce0fd86af0b9d50c61e086eaa85f0efc98e86eb0c3e1a141c2542d8782198c98e53df874e4f7aa15c36506b950a635c881aa84f0c2411254258776095c40f542384ba0aa2a10c25d05ad507e16e81d907dd5076091835ca837097431e541983220e0aa0bc18d282b142c2c15413880e17425fecbf309c22ff2a08c5010b09503e3b7877d06dd5036294940b8f8220ea9e9c66727a550263108580a80f026401954058cc62f529e8c3c527a114de2b08536a807111c27854018322063451053ff8bd6179a9e8c26527a14ff6067866505794fee3c8871d02754c9699281e2a7f302249fbc0850af94fd631d82a8a7e7020404281e8a7e3020c20653ef8df620ba9f6c07f0a094fae0c5837ea7d31c6c37f53e784aa4f9617d8382870309541c053e38cd618f29f0c6bf0abe1bac92a85b2a7bf09841c753dd8f861f7440d8529062a1b42972c447047613c697284f0a7b7028c07353d984c24f429ebc09d0f414f5639a81bca7a710a426953d1874a4ada9e7c3c524854f3692586eaa797158c2d953c9a45e160430e86e68f8b101c32386ad0a1214943e287bf26721eec2e68535278f17ac20a85e4a78b1f642c153c383e6081a9e0c2430c214efe3ec884124594ef6204879700d94eee41a84d6a7731b349dbc7c910494ed613282daa7670d9419a53b1880e4c829d7c0a101bd4eb635385ef0d9d) (ReplayFast.packedGroup 6 0x4fdc31c869f08161d4c19b949d05560fb470b8dc702d2553c70885c32bd6386c1378e2710461724aad8201181215642be874b026614bc0bc872502a63782a4ec5c529394fde3278691076a4b1c20587530d3e390419b86390b8a0a949fb820a8ea705fc2be440b8b86193c34883b5258e57ac72086390d3e171404180870112102c3a982a9054a03041058027222b050419b475388b2113c22e84350112021c04185c504de0fb470b8e191c36389c70f8e1d0476013c3a994752b92361c07b84832bc605046f0811d02c637e40d791cc8ea7386470b86390d3e1a4415583351c2252bca3383191bf2371c0d6955a88174b1c22c844f08ba10d404485c30c9e1a441da95eb1c8218dc31c869f0b8a11f42539115066e082c15283ed1c363874aa78e1107e2389c13788230b9208043a9840aa22b170c3278691076a4b1caf5863708b2129c227845d086a022404380831c821a7c2e2826f28ce578c19a9475222a07a470b51158d2e37b434f835d07b2386c7138e15222a387c6f0803d01fa19b4ab755eb88aa103a963c64f0d220ed437292c72bc20f5c2e192c70822170c3278691076a1b94963840f0112390434b86390d3e171424f82ab04165646ac88336abcb0cdc10555e18c72170cae282a8a58f4b1c1f683d90d3e18e41da864f054a390434895e1066e0cf4af255e9873a3182acdc5c10c0e0c6c73e8e710d96148cacd55e79cd239dc18d8dd8abcb1a7c34b835aabc3390434b869f2b23578c1ae556f82c64b22963c5c1076a181c72085c51c2e388470d8e27007a110436595910086566cab78dc7258e576c18895e105220fbcaf194a5078e0892af1c17302360502af0c5c10c0e385c70c8e271b0e05c411d86cb2ac206bc6fc811d028201c40b992ed1bc202840258da901d615caacbc5c10d96565aacad5951869577eaef8dd106323722aefc31b063a38baaeec77f06d5564670c8e170d3e1a44708833506325642aedc085040a051aaecce730b5e39daaebc49b018138a611a822f1c5151fea3f8200abab00f401d8e30aba7111c2218e88aba317046138c210bde308aae7d5cf036606a46e255cf9ba2069470055cd81e603ec6cc55cb8e061bfc38694b38e3652caae4c5c11c32389c6c38dc71c3e386c0db8483146a571e51885ef145d571624f8410ab8700e401e8dd2ab7355842ac95b7149a295c53985611d5156c671e8d910362374271ec1b32b711e5671e85c12b6a372c02687951baa37746e685d50872558433689991ac60784abd4795809a03ec01c81670f2a558422381b31ca619b4964479582ce00e407d8e9b2b6210e43ca8700ab83007c03780c0ab7f5584707432d865a5542aded585028156ce75185af1d5139063278639076a0fa415283712aa1372e7208e4d2b66372aaddc09901c556e60da8d80ab6f56b4ada85af1cee56cc7545151a2a256d422384451d510b9e33682e69c7b38f472f822b1c9938f611c822f1c7956c6ad88e7c92ef03ec6ec8ddd1b9a56dc0b789770cda1dbc4bf8702aacf113cab355b781f637746e6866d05d556d67398ea31bae56ce0d99560ab6306cc1d155af9c4a3a8675085af1d4d56b66ec85af1bad56ae0c2844f0af956a670d81a51c05569e4018789070556961598dc2ab473a7cad0c66d1cb953ae32094eaaac31704ab0559f82f6051aacec1bb0e6b1cd43c5559b8b82346c68bcd110bda345aabbc11d02895586ab095772b3317d42fd8a76ab2f30d461795958bda30daac9c0eb264504fe09f80712a9156462e48c2eab1f1c4c068558d8e7e1c940a752c78b8a0cf41058085258e5292aa8c5c52aa1562e73586cb1d495626ac48d5b0bf6358aac4c5ef0bea3572ac3d2790ee9561601380c0ab0712fc21655818b92386aabfc33d294955f60b08150aaf703e49644ded809e012c6f655798d2e1a742e085c30aae155425d842caaef170453fca7f0bde29e2abace232ae73a7c2d78ea4aae31714124820aa5ab4b54294538b8c8e101c9c5556f9c36148c710556d8986529aab5c50d0b0555a62e1840ea6c701dc040810b02224d8aab3c5c10b8614ec21742e785660b9a429c70b0165213e427885301155596249845308194c4634b869f262155260209548aac738ec6ee831d1cdd55862e0955f94f62a142f68a80aabb05f40a3555b8b82282c50485ed140d5566229810b092e1412aabc83b24920dfaaaacd9d0362376a4bdc087028d25de2e0897712f617b44c054cf8216533a9d4d3a905c9554e19e82d2aaa3091c105554f9c2e384418e8dc6aa9b3a6475385331be9552e11f8224aa93047404d92ecaa8f11942c2531f8cae1adc96d470588a24c7a2b6c7050ad95516314862f05ad4c7e121931e93271b2c2e489928a9f0fcc20745478a8e153c351554383de081aaa0c1090f4154fe18386c306b954f6105833d0492179aa9dc30d04d20e3a5cbc4e709ca2e5a855d0ab1e0606ac7fa54fb8d4e53ea8b8cf2d22e209d48ce55398aca53c635b94f10b6554de7c5905d03a644daa9ac101275d4c5631d8269262a165a2cfc6a10b3d489e31d826904d6489a96cd2d9104954ce2378596aa63091c107552f869a0cdaa96c8250da127b64f689f2aa571e84254552982ea056a3e8c7d126f95456a8a866ea5f30e541e783968b3f167c23d92f8aa0f10a43608550a6631c0c99849f18bf6))) (q (q (ReplayFast.packedGroup 6 0x22aafdc7810e5957e6092815aabef0d3c1ab86a2abeb1d040f355f3813203fc060433f86920cfc35148a3914a228c04555f1823a54baa64c04f299157be00d801f0115579e95c8140a9671c2ca5955e580fe020c2be55e18cce179aaefc09d013e18f2aeac45902f214fc2ba5543847a550aa61c4b101a51e8e07f87a08f3700fc083808a897312e4262863c881310dc1f8841d08121e6c3d144c7876e530a164c4c7099e18f2160c2c1059218f2247c10b091e027c06155d3822e0c7409d55d184ea02daae1c031084e0892adcc4510bbe4daaadbc4570c2156d60bc853f02b5566e380958d8f020da2abdc75d043155be0418081081e00c410541278a8a049c0ad536989924da2aa7c23306d154be0bf8140a4f7020c93d4799899a4e4a002c7992646001420e54e381460b04071528182224a02a65c2c5044a00a4071547f807a11049914ebd812a0342197c32f2ab9204e4098ebd03523b1a4dbc9d113760ef44db53fb8d66082a3cac795036a06a46c253f78a6637da953d2a705860d729a0d30b03525762997c0a125d94c2e70485af1c0d454673e81a91c1d372e31c8dca9c8316bc7344e29abbe38b4730831f1b9d38060768dba9b970aaca4e82a8998319b470f48238bea34323dcc31b02d204ea3c9c15f022a053a3c8c5ed19811e3e2e08c2b185e17d4616470faba63a4421f8ea28ae738a49a08e3a87470c7ca3b420182de059c6ec4133876a09bc720813308161e442b9870f0f720804411816d2bca558472f8e0f046e03e46e58df71c020e8c3c9878f0ee21d0417294e3055e370c73bc0ff0132037a700c311063637a693e8ddc9b9705b408c81c112ef56340f142018c9e0ed42e186910dca103c13795cf2a9e578c10081a9299e25da100ce0f1c06377c6fe84430096080433694cf1c0d25de73e8e531bd239ccae9866d009608023dcc70f0d3e0ed42b985c30c9e1a443728791081e102c0998e4105220cd43dc95cf2a9e55bca33927d1cfa38047178e711bd239dc2e481c111d71b2c58347b99c8215cc205882305e64c2a387c573081604cc720864f0d220ed4372863905521c3cab787959c02069c6c8470f8c9e0ed431c82ab055209142b9840b1c824fda2b9c3b50c72193c2b9870f05560914154470f8c9e18e41da8573254e089c042808100e6170c34886e50f22103c205813303b2390471e86970d3a1704137809b295e5524976847d0936570c091857d0e1e0914ada8dcb22a256dc07d804d12ee059c38187b909de12bc21685570f2a56e4af381b32b363982387c08500e618e471e932f054915ce3278691076a1b94720857300de1c3ca5785a126a91c3e03880210c9e1a441da86390d3e17141559115041515ce3278691076a390431c869f0b8a55ec2b9807f021254ba2b9c64f076a3904abd85c30d221b943c8840f081604cc0ec86391c7a09bc045815d0ae60a4404d94af2a924bb424d81130246061c2ac852f0e1e5784a3f95d31cde4fec6ee470fa95e126c14895d50d3e1a4419a954911d63984aef870e91d752bc24d9549036623ac6ee84471bad1c3e73e8dd11ce237a4739823b0886574402580fb0dea0774a65457382ba193c1da8e410b861a443c8840f081604cc31c8e3d0d3e171413782ab04160c4419b811d02fe4bb404680a10e1e57b4ade8e7d1ce2364473b8db3089208ec01e80f30ae556f60da8da11b2a366c6bf8449047656f2af6ce61036a363a387c70f2bcb558473e4e3d808600fc1554791881604cc720864f0d220ed437286390d3e171403a807d0106021c04484350f2255ec71e95e12a5f0aaca97820a8e1f0e8c3c9870f2ac2368407980b2abc31a7c348826f0522026caa4833525da044ca3f88eb27f639bc716831f2ab54fee0b395df27f60e8aa3fc69f0d220cd473e8e612bbe556a71ed57b04de38f473e8e61047605b4af08291013652bcaa48e2f25da127c24d95c32bbe048c7388e731bd2172407d804b28fd57861a695b08ae71b2c02485729c7b55ec0d988eb069a38f2adec03d0d960124076857291d71a7c348826f052252bcaa483351b92127c24d95c31bba373c6eb8dd304660c642e4816d01f623aca3f557b8c721a7c2e2869105520a94aa495e48f2310d40438083081604cc720864f0d220ed4372863904de1e44ae7954f02da55ec15495e12bda06a47078dfd1c0608ec07c803d2b7a126caf18e072bde377aaf6c16d086a020c03e80751cfa394c738823b01f200f4af680c125da126c08d8e731bd257be336804b259157b604395dd804e0502ae4d3230d965772abdc3b502661e44ae780870816390432786910dca1a7cab78e01034e36441488335028d55beaa795cf0d3e170c34881b50352361470782912b8a0cd46fd8e0328ce0c642e48e090d9630baaa7ce61035237fa3c8c089081639043c893f790464c2e1da840b0266390413795610d3e18e41ca85c51cfa383c985820b1c760c644fc83d706f63a12985ce7d0d3e17143488311066a0e8ca3a87931b421c3c963c0f31813024405947918c720ed4044840b0266390432785c504de0a941058311104605b4ab08e7d1cbe0e8c3c8877d2531208eab08e6e881717043034201840208dc72981a91bf908060b6840b0352394c1008e70881705b46fe8e03040300f4abd41338b82102c9fb930b1c82193c34883b5258e) (ReplayFast.packedGroup 6 0x5be632a85f50d721762b7bd32903c925c64b8814e971f17d435c86ce970b2e145c4943f171d561603f9584adeb4ae40a256f389c659429c3d3870ba15936b26880aade304bc29456efa55a0ccab5ec5912d7948e6354923899cf196467356a78d525a9ab76c66b08ea18f2b75c40729f55ba6111835aad23531cb488608adcf1cdc0dd56e5a42a120c7a352398d7648e2b71c8170ce55b8607d8150adbf021cb6ec0850c211a1632281fb0bf653f42e7868526915b6e32085fb0cdd5b669c3852aadaf138c33756d58cb217ec320840709c65b4ea7d87e98fd219bab3dd67b2d795b460d290c8ad9f063c57c53ff8ed21fc415d867104224ffab66c5610a515b2e22a840ca5a7118c96956c9808600fc1514481890219ca834c02b005e066a29bc6bb0a6d3e667cc81c720d15b1e058864b04fd4b4e96996bcad8b407479581b122555b0e0db912aad8305f41a65227835a425a1d5c26106020eac1ca459fa44e167c1ca56bf8fe219cab5ec50b2d715aee8649121034e3c8a9c2d3390f624e12a7ec64129f95ae62318586ad6f577c06056b58e2659c2b59d50301360aaab58c109018d0fd61fa8410a4cb49941ca56af8cb619c27d0cfa12256071c83856ad87924912b54d6a922114bd601592f4ad5742540d78ef0ad533c4c0d390b8ad4f1aec2b086d0ad4b444480481a5217d5a8e9698586ad43042c90b569f8fd250ca9ddc6350c7218ec9dd569d844612b2a1dc6c328755a6e2fa8d70ad330aa4af982d0ad2f0aa4af99420a86b50d461c569585a6468416d56938c8a09fa1cbd2270b3e0e5a3ffc6b70d7e33da313c4630c4e200c37687d70ffd510604d80c4a4d717ec353864129e64c7c16e883f28820a9288ac301222a04749359499066d445618094ff041202141239114ad23093c2288610aa031a3ca80568fa6721fc42e782730ce15a3608d815aad17294c65180b116915a26237859a85c7146423c859685c353cc98f82e105c620fcb448769009a012415f5689a63e20fc99c94fb107a1f74a7985fb0d6e5a1c366817128fe1dfc94c566784c20a92a6fd66729bd5a1e2fd9685a9264c7aad3c6d72b4d53ce32b8641263e17eca7952cd8cd2531c11185eb259910ae228842aaccf00a4016819cac6b191c3208ca0aa2f545c33856298052097ca814393818a02741c953eb85f60e749f5550b85f60e6ca8548238bf6208aa4dc5c12935000e0258002a46716f491940058876001298ac26b26291c8e0b48722a8e31934a38549782de525a9bbc05726ed20e636b8838802f05c400b561b8892599a0a8c11902a10ae611782b8aa0b4c14a8242ad82320ab2ae9c1612c35055603c8154a9431864a5054818c9a5202990c50b26414ec635693b0aba30594b1452fd80a64bf2a91c3712a4556de0b495d2893b126c24e54c381e2530aa65c0f52ba14eb623c9634874708a41d1537f8206532a397c1670e5d16fe35c93ac83db16fc0f652b789864dfa905c3ad256d11c6238920aab1f0924adb5477845251da9b1c62b26c553ee32094fa9b9718ac6e552c7834e4b1aa1ec6c32879035607580d4a8eb0914a3a510d81e24432a44c0fd29114e7635e939c90331af440c480982be2022161c23f05851dae07782e92b1e1daa3d1c0990f455a0e0bd834c8a9f112c2a755bb81fe56eab40c4552ad14b0622592c0a55b010c9565655860a5952b3fc18f0b0959f668186411a0d59ee93a8382acf3549462d41a184960682b3bc245040d59d622d9673849a1842197c17d065d59c622280fd0de959be08580c68863113425d8430865f0cbcaf356298a6604640a940178d960db2002c04f0a66000e00b8005000658a2a71c04b02ca1c0a9bdc10301c6538c9bd566d84ce0b3c9bd566b820a130c9c956698cd6135ab33c23b2ccb05c438156638212485ab30c103275d597e31a863b09b952c6a588068acbb042c24d94aeacb7070c75e56598c5218d41525281849a4a02054c0a9014e18f2b2bc10f0a095956181803289fb130c08284fca5fb05d497e5653820620d2b28c4610909548e17f952285b3113421642d185b218d4168564f8cb60af2b26c5bd0caa4c0a95bd2b70d664992b25c843263959261e3835cac8f166c2ce85130b59127624e809b0dfa577a250c4a1094559161ec835cac87146c2cb56418d8a155aa7ac64129e958fe2e1963d810e103ab1dc101272558e634c835cac6f0dc49595635805600bc28c819b0b3958ce34a835cac63041c90bc09b0f41482e05d826301553f067e092170962482a250c6510f421282a5bc15f296d1f362a5815a8ae34c8c3e68570ac5f1b2c18e8c14ac5b0c2c09654bb825652eab0ec08f2c590ae615c961cac5b03ac05a562b851618f2b14c72b02a5589e0f58216ac4b52fc0605623807a10fc99154c3812a530a156c03701f605840e0804b055958860bd81e8ac3f013c99855d78216575ab0ec5d50435586e0d281c103c95866227818326b5585e08381e8aa9f0c74aa742ada6461cac0a742a3854618bc15656158a5e054ab09c1532c23136c210560f895e0382b06c6b3066d5416016822506165412b05c0270f41582622e857cac0f06ac993445788ae103ab02c451085d580e24f80c08af3061422e8578ac03041c06052bf82764afc0f155ff87e6112c2065327812202d20a8c16103824c9c0a855fd849e)) (q (ReplayFast.packedGroup 6 0x1aec6b0877b184204e41ce82fb2942406ca4f83b92aba567cbad8bc48ef734ac35d85610a12549463d83b50d520bfc3598371066e04bc29487bf0f8e48bc417931f0ef61b341dc83bd0d865a44b9a4bbb92f6549463d8a6d026618041b3974318420e745dd4d498d865c5a6a2d7491899350604d960095f7163480f497b92f629b45af8c7b0786515418383a9279e30646b09577178a308457d813907420f0480b4d218ab230a46418b651a6604e41d0945507521584abb901a98330f0cb77497b86ce25ec5368b5f18420e7c5ddc2fb1ac21adc32b955715f52d8632b8b558d6e1b9a4bdc2ff0d660dc41d98337066a578c5368b5f255a0d7c35a8afb279a35823fdc5290f821fea300ca631a821804638952707865154a9296ef075209a4abb8b551832083492c460186ce35042fd8a6312f6193c1da8601183204e41ce82fb1a921adc189949f263e2eec1dc8981ad3a0bb412e8607054a408419e955d24fa0d62300c97b076a0d9c6a085fb0c821aa417f86b306e2548c19b81f72bc6173c3008d490fda2eec91783bd263d25ee1b38d410bf6190453186a916aa0e7c4bd8c1902720bec3f9c1fb28661fcc192497b9a8217ec32082ff0d660dc41d98337066a578c0fb92ad0b9e0d643f683b9245e5cca300c37105fe0d9c30083c7287658dc1ac86c504223484ba793b724710d9e6ae8d6b1a8a0d9c4bd952518fd25fe5949283188525ee1b38c7f14e22d84a9383c32dde0ea41328269184a512c57e8bc7041a0e841e0916a8df3153c25143678d6e1b4c35483670c9e0ed453886f9184a04e41ce82fb130232c42038e750d8a144c4bd8c2505f629c41ce83b502661adc36d949f0d462f1c18583c72d3a05144bf497ba3a240744bd84129303309417d8a71073a1adc2d0925d0dca55dc3478695293e2f1c1e3969112ff358c30385ef20411be61da813305fe1acc1b884c72a465d0c19b85a103ee34bc0978cb12826142420396d886cf1aa44c0897f14e22d841cf86f9184a04e41b392832b0e141c658818908de16842ce46f985fe1acc1b883b3066a07dc37c8cb12e6f1934b9b558785f609540fd83832b0e0c92bb8c3bf2a155dbe36296f4aedb083439ac1fb07423fd20dfc735037d5dae17d86b7293f0ef43318257293d4f361df93cd24b551a62899468ae0b02a40cd555783160efcaab92da9ceb34bc2ac85611cea1aa428485610e0e4baa28fc5fb0c82195c41f83130fe22c6c5be82df0ce10c4e2fd86410d6e1aa441f883d0a3e4ce43ee85cf06261b3a6adc5010b05350e331973c8f4b17ec35b86a9263e5a1ca7994eb107e20f441d851f046e03f499c87dd25fe0beca7d96eb0d9a11040b88369269e1dfc3d284ee86cf0e6c1b3477b9a565c146ad47098a161aa42b0940d25cd1a3640d87d50b01147e2fd85bb0d6e1b4c354883f107a4ce43ee851f1035180e31d82d68c0317ac2fa94c71a850d9e17d82550d6e1b4c2dd864903f61c2434693390eca1dec376943326ca0a04190837d0c06180407a8367077a4e82b4fc2df0cb617ecb4f8670aed34ab41ac576787065d9693c87ecae170bfc1b8835a9acf084411196f91acd4c0e41d92492a1519963328461260549fe232970a8c43142c09c86a905f6063c1ce83230b0e1894310927f07054a36946883caec717bc91c57618c6a0aa2b77d3d9060e5bbc1d2868f2a7644541c857578cc21b9ab53c5ef103114de28487cb0fba14dcbab96a6aebf17bca194a6f947a50fc53745db8cba176abaed57720395d6e17683eea8af0ef4a2b5759ad5a54ec11256efaa4a0c1c1d283712c6e0d6caf196eeae2302141ba9710aeaf0524a1555ab8aaa56ac2ad474985f6095c1c146c98bf6356a191c2fb0d521f543ed87d90f861ddc376852906460e0c36486230e9114d635d85610a121f2c3ee8535278e48e2b4ec25d05da5a72baac64110054dfe11f937eaea708fc17b57518d224ab419a574f9a8a5be46a1574d8046540a5fdcbfb17e15d2e5528139138d5d265c5825d2dd952a618494a897f730942718bfa813f0314a20809f0b395d1e0d2901aae8b578c2ab57438a261b14b4657418086010419d573f8cc21184a51568d8d6652d20b9c1732d19419e2d184c69f2b442c83381c71f295cf697b9230ae77064440f8582ae731f6491857378b421b92a04c81b25fe5022a50c6d329415cd65e385fb1789546611e8224a9435284346881b0dda20f4a8c54a18c465282b99d31f1a915cc622a857cae5f49d4a0a572d83125052b95cfa920ee071c89a572988d6129ab93c453082525c608a815f12e15c960db8edca71b4e34a0a57238aee5be2b74cb690bde2dba3e8c4e50fa24d3ab48d6912dd15b76b04845d2db9523635d948d24715c8697f9414a837193c099941a900b2014b28571f8fe21f929c4c5650d525bac2fd938926721a0c41686cca7131aa420393892dd55c760808834a763142c9d856cd8a125b32b8dc46f095150a60ac8517025916f62de9428a6eb1b149ba5719831e161ab8bc6670bc95956b2a86a2ae2b11d42cd57138322062c53551f78cda47dab88c15b06b95c3e0d58efaae1b04e447d570b8cca200a28fc6cd0a3e53eab84c1a50a515c1e02a80570bd11d6e10b875b0e555c162fa9238ae070224112570188c61222b7fc1c30b02189415e56fd83de0d7ab7dc1ef0449) (ReplayFast.packedGroup 6 0x62c57a4c7b83ba139c2da49f18d4e27c25f5c4e717d529be3538a6e98d30e7c5034c258cc254e2611c25d2d2d308635386470b9d2c7e6108b1f073a2792610c39b073e282a608c25d05492fc6335942097c7158c2d84bcb8aba541a5e2c4e729d52ede0c796b896fb10a42ad4b4d89ca16c258dd3d50f152c5e13382d696030b7c9a24afd8742094c16f96c68f07095c1cf80b105be0df43c1969295e319aca0d4ae9831e2bc2552c39f2d8d25fe50d897f18f5295e0108a56951717ecb694a6f8bf65a3a536c6a92d99295e0388142890301fc17b427d8c860b7c240827c93df10941fd49df861e065c1c84807830207a23fdc57d0aad1e96981931e8f1b11bc2d097370ef71a4c2cb46658bde19243f94561805a066a1c2c78d070914dea53966b0951147e12b86648a2f55dc0a2830f07210c8e354939e85c30b8428583230ef6145c1dc83c707862ad45c587fb1905145e170877b0a3e145c3d294551832062429b86c30ac2304461193bf100d14de3bd85370ac304e43d294550312145c28f82e10a161aa42c187d50fb21f0c420852916c2158469745378f4a515418381891832145c28f82e11822201c29b87d48a2f0b842bf87a52a4e51541d483070d8a52b40ac851706ba0d8c1ba83772b565d642d5943f085258242ab49818bea175a3d2c77b0646147c17087a50fb221045b08c7e8f4b142c2c1818d1569147e19187a50a3e2c6a3d2c77b0d8a2604614813913be549418383a916ca1e946b049df8646320a4c0c2ff0d660dc41d995908ff7198c0c686b71ab64b6a3e4c8070a024b9a3d2c3912a7655dcbb6477b86460b842858a1b28aa0c1c1d493cf14ea06244f786b70cc61dec52b92f7100d1dee60c8a05060e0ea49e789ef2a4a277ca2a81892a4e0944536877b0fae160a3bdc6490b761b5499c927f28665d7c2f58a6e86cf195c973432385c21b543bd836706461adc310818f0a16356c98b8c248647063c2858c29073a160c0c7850b0daa04e4191477b86ce1aa4170850b140a0bec53a86b714e2195c384c6d50dce20f4a04883a86cf0de4170857f0ef615643e483b9033e16a41b38709031e26043d287fb1a5d1c261b387c907720b8453887a514e90d9e170857f06f2067c1d982ff0d660dc419b812f0ef6142c536818f13020d9c32b973b0e122ba24c0c57f0b52156469987fb8ac243ba3e4c3b305fe1acc1b883372bc60cd4170857f2c6e0d64361823d03de089495684c704ba0bb42d1926d07de02f4b10451f87660bfc3598371066e578c097833505c2142c3548d331ad6147c2b087fa8ef71acc17f82e10afe1b141b883b3066e0cd4ba095910ef60f1c1af8055047a4ab40f793050c9e131cb4692b90b460f5c28a9373017653da3bdc2ff2bc60d1c19b4601831e160a1b3d73b15f90b861b3877b05c22a2c3e486011302195c35b85fb25b248e24c0ca5718d23044a9394552a4a0ea409c82692aee5db45a646018f920d9c54586570da60b843bd8601154a30444c0831307724c7a552c5fb0c8216ec91c8aa5105a0bec99c87f12dd653ec3378bf107fa137c326846f184126063bd85bb06ce17ec1708a8b0f922c0435b86410d52304417d8139073a527c3f98bb7169a193c1da89808f930d9c54586b705c21dec2fd86410d520bfc359837107660cdc19a93b32bc607dc98f85cf07721fb499c959106b21f2441686c3042248e49798d2c95170b845458b17163729d464195251a412c5e60c8c8295172a2c36b82e106ce1dec2fd85bb18520bec6998aa58d522a92580c6d70d52281452b82fb154b1424a464a8b85c20d9c3bd85fb0c821aa417f86b306e20ecc19a81f70b9e4ce441692391a65147e1b8963706b21b0c0f7823d1ace0892170c3670ef6180458086b705c22eec5e2851f02720c4c98f83b9154a2ad4a2a9525075254ecabb976d15152a961dc975707822a9432781332a4a3512552c139154a5154abb83a92d5a54ecbb68b16954b25fc6268a998b42494228fc3670c021dec1708bbb16022f8ca93952504ca2df428f8aa507824c7a170cb010c022eec54c8bcb02725d2c1b3877b0d520efc69582e116352f2e300877b17760d9c5808a0506264c7c1df89c6953318043bd8bbb16020d9c3548bc515320ee41e3931f0626147c170c64f076a0b8254ccbbb0cae1adc2fd8bcb0c9e0ed46ae839d05f6527caab8981153135765dd8bcb076a193c17083bf15490b8632b926b04a209741708b7c9797195c35b85fb0c822f2c58d8aa51a570efc92d924b263d2f2e1ce82fb0fe6555c5454bc58c021dec5dd83671602195c35b8a0506261b9a580c77b0c022c045dd8c8314ea30a4a9394552a4a0ea409c82692aee5db45b24b0186ce1dec2fd86410b7618043548a75177630a409c839d05f61fcc5b2864f178a0ee41e38b011796062c9f582570cb61e24ad393390fe2117cb7594fb0cde32d41fe84df184316842514bc58c021aa43bd83670c8217ec5dd8c2914ea04e41ce82fb0fe62d941da81330d8a2c045e296f52042405c30383bb2d3a2f2a5e2c6db0c021aa43bd83670c8217ec5dd8c2914ea04e41ce82fb0fe62d941da925119c25b5465a975d24b92eee36282ff0d660dc41d99743066e0cd409995e3255a0d7a4bdc64105be50cc9a393648ef70d9c354897b2a4a0ed45368c7b1776156469585090ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x323c1358cc3019e2f6c542c2650dd30ea4b9b8695071d033e58889a30c02323c3c286e9055e2a1467593a5019d2a1658889a30c02323c3c28aff1aaa169469e842b0ab251148f849a38c020f0c64746e993462bfc6aa89a50c02323c1d4922884d7180464783c304d62c443008c8f1afa0e5e1e086ef17b509ae5428601191e1ba423e83972882031413592e8872f1ba45ba80b10c02323c1cb8f330f0a2c421cbc6e916ea11f43008c8f15fe35544d289a3072e51049808a84984f193c3724bcba3923ccc0db90248dd318043744b1b873e02c458d83808c0335f45e58d7d0c0220ec9248b11150a309c6be8aff1aaa496c9f58b75186e04ccba14c279a3634f42158a85184e210437d871d1621309e6be860117970efc58840cf819e3ea25b1d445259d2bfe57f8d7d0fb22f2c42083b90c012bfe5428b63191e063c57f4bcb950a2d8c647818f1afa1f6c3ec86ed108248b43008d77077a1b0c5ed8223277e5c2c5ba8c37163e4f9a1c0c39f07012d8e5b18d7d0c0220ec97f8aff17930ea40c4945296c735f43778bdb07822c4257fd4151a3529ce0bb94008fcf474480e852323b5107e20f806c8ebf193c1d7826128ca1b92374d525191d18560e18faa8c034c74375930d0fce198c35f8d7719d62f6c9618d3c8bcf190c32d82df2dc65b1a0dfc2fb027206fc1c1442b9ada0e961d28c810bce18046a3842b0b425cd46b68a73074a320457f93eb2496409a284d2f1103110ae6b48cb30c8635b432b8a73074a32043af8b6302661424215839d184e185441f93391abd18566b686011a8e4b7435f97431a6114263008d47076a193c6848133074a3204128825717920bb4b7682a919be138c30a442b94e618046a38d091ada10ac3e383a519021ba4b9f94a30fda337c22f8af11792357c61382fb0d6204e4a4f85090d061af469885291aca144c2d28bca9abf3424359952303ee4edc6af475f9ada195c53983a5190209541cf86e90ebe491c0fb9749184e17a635983b305fe17a2ba4c1fb1abd5956226842ea9431acc31b847b2ca9142628486bf294118065398d090a160e94640842b0fb21802b9acfcd184d4f961ce818f27c95bbe2dd97548c2b10ac3d980ad090e101c6af448d82165352243c48d0c2a121a95ac5c10c19409e1d28c81077e5d222f4c371066910ae6b683a5190210ac2f3c3bf15fd10ae6b688412e910fde2f485e707ee10aa1d2c3a528a909261248208874b0f0cb778d4714e64ad41d28c272e6a3424abb8139204a163481343a5860e1acc1b883a506694ad660c9525256a0dd4ba752b5aa4a550c18396ef1a8e065c1ad8359256a0214ba7c20703e2549aba5c20906695bbe6b697352e9220ec97f81892ddd5d263f3931d0dd648b466f86630d7e35945e492c31a615cd66b686ef17920f0457f57338d6204e41925463828a55dca315717813600cab77d4151a1134feb5c8d6d0abe34fab6ac6b30086010419c432f8d660cd4197833aa39f1b8c8e754519f0e074c82c471d83ba514202ec71d0032017409d48058b762012567cacf03ba28ea944d4c7152d147e2dd851f10165b5239cc19108ca4a2439c92ff2492161c345928eadab1964b6a56eb88a210b29f7c54f2cd1147e36b851ea473077491c93ef28a15b6e04080dea7174a8c99c882d0aca4b44341938aadb3062c1c156d78b2248c29e5c1dd2795076ea638a1e837b076c05781bcadab17ecb6b56d3877a53cab66c28101ea09eaac6d58d0e595b0e2fd8c7ca79316449e44501a69e1404bab56b98aca0b82b4ec11d03355a5e32b866317615a4e35b8b6128f227c2b48c6bf14bd517e2af945ead1f067ca578261055150f62148b7d27a650f40ac930e9e7702c479d4805880e191c40256518a125942295c50b080e14aa8e3d1c722d559462af8524900b138440256018bda2c3299ec641080e118c91884e7267957f61de931caba7195c98e4d618bda358295fc11702ce4afaadec59124f220e2a49c4510492184268bc039007a14b2646c3a50721322e29f855883bf077cacd4c898efe0da263ec6b729262d8262fcd0f1a3617bc68a4ab79046345a189c31316c1287e63e8c8d18be2adc6458c890cae287ca9c55ab96c2569e2739276aa2b48c4a8893b6aa0f113c2174a1f83ba287aa7cc0a10335530698c9656a91b116cafe4b518a1614a2394c7290eb22d42a40c08f01a10a5614a9662a8970a3caa1445588aa0114028810303413af60e380ed2ba64ca475e543b818a51041358394a867009c03f8142a7c709949f1533f8a1a4cfaa09c4630b0950260c79546a6674ccc96353dd8d3e5d429eac1b12d85005e11d801682ab01c40aa53cd8c6e52029dfc3c72d394ede35694128bb71af42ed52a38d5a4a8a9d9c6492865129602684a4a73f05b4ade53598d4e4eca9a4c6ab27b930461768c10a68f020430853458c9250cc0fd93489ac7191c6b15303873a0e7c59152f7a6b2454a40dc02d04d9188e3ea87db10361bb43118382a5e717d42f78c2ca4d716847e6c64d1acd358e2038d62864717bc19194f925a139d620983fa9acf0ecca60480588c220126b1c4e12ca1357632a85f51ab9358632a866e9abb5454968437d84ae0df26adc65909ca5b6a5bec6c116f9351627286729a67139c32186729a5f195c3374d2da87e2baa20fc7a9083d34ae0d98fcc9a43) (ReplayFast.packedGroup 6 0x17149bb9487049e3a44aa5975b042e07ac71880432aa2091c104832927b239c410c8db701de03acba8421980a617042e190271c060dec50f85d51d0e13342a58432842f539410c82171b6e175415780e5099a3a1a127d377068e39fc0bb8053009a1d5c1278d5f1c6207aca7282171b6e0abc15880df1caa006c04c95ef1b2a10d494086fe9abf093c2e280430116357c21a8e890dfe03dc07e97519b2a51d472a5487845e102c74853778b82020ca43822f26ed521e0748083009a170437f954b26ef4eac74843d39c8601343ab872700721a5c34f85c10d2237ac1b1815f022a1e4c0a9852f07a239541158e8f07a6020c074975526ee1bfc6db8e870566105ca4343d3aea20f4c6db81c71c355d5634b869f0b821a4404180e9020a4ddcbaa86feaea30f4c70d80f903821bfc701966b1d121e64ba8575d84960d14982834b058a39fc6f58db703a61e4abadc04d045e1bfababc04d0096390c1a58deaa50303dc0758e891b6e0144940530d84221a7c34b836526195d56744975188723a1aba7c5ef1d21552e21a954b087a15062a08e86a93b1a7c348828f066e5272ba4c435049a1c3ab9fc0992a8152961b282110292529205fc099017d5cd614793b91ce209bc0da80b2ae2739bc71d83191cf95c3607680f91b5d5bae32b865d16dd5b8e2f785ed019d5a6eb4d81c103863692b67c1a526495b1eb6a88faad3737840e68da8abdb01042e285c30142047401955a5ae265b3c4e855a383623622730ce611c2e06ccaf695491b9d5686aa4806f242d5606ac08e92aac7558c70e5485a90a11242238e9ca90b521475455658b865592ac0cea30baa391aab1ce130baa389aaa5c44308923a2aa99c5c10b8610bc2d2842caa5b36546cd85231b01548e195955c9af735ec7135263a4c6396aa51c5c1270151969d997652a1550d6af787a0a7cf1174126538b8d5a4e2a91ed23d0362069c6e2424d849a4ad29dcc5c523a14d1670a82731c314d0e6c88e71090639ca999cd871c2a09d4708532f84120ca41544ddf9bbe369c0e38df8a47b48f46e352f188ba4ad224bc497081915062e085c30a8210ba726cb790bde2dca68ccd190bde347a6f4c6970d3e17042e2835d058652926bdd5811c213226aec8e1885d70bac6bd932f0d2e1a7c2e28c890622102c099820d2ac649f41ae94a5078e4c1404281469913102c99793110d2e1a7c64483b3141e39341f083cb1c4e0d749788de89c9b17140998c890766083471d8b2305d618c431c8e5f05be09d45c18da1078e1e8c16b4c899cfa18e4929932f1cde1a5c34f85c50b861a440999333066e0cd49ee820906b639340448227048a0f64026840f0ea6397c7138e911d5203e40b6947f19114cce0998be92606283a997c2eb0b820dc4aa886071af638ec997813316460f7c73e827307d2397a997c3df0b82181c1758d7b06e2554471d863924a639f4a39813307aa0fa494b8e851cbe383c139837b165d4c361eb835aa6030c7471b52f18b8a170c0d281b11c1e368404d8123007e00ca974c4ed25894b7e1e7835ca59f3a4c74384831b2d498e6e685231ca9496ead08eac8c17020c040860aa4b3139c5b252478b82170cb754d7b8b82491c2fd85ed1af5491e2e0969b1ae9483e34b869f058e0b141ad428f8b8a0a3c8e8c245041135f6ad18eac9983389c6608e149af312a42084d779c36365470180f302ce4cca175cd730b8235e431c862b0b8a35f48e892531922102c92c82eb06ea0dc4923820b1aed0bae6b989a7135617046bc82eb1cc238647298e7d047605b407c85ef0be24b12175c2eb18720e6c90742eb9ae617046bc82eb0bde033a175c3111c4e39bc72f816d046e03e494c877f0ee20bac1cf8a86a4b3496c1eb9258a4b718e48e89253192235cc2e08d790d3e171434882ef05da08245bb9247066a30e41cd9342a4b318e48e89253192235cc2e08d790d2e1a7c2e2813316ee491caa5835aa48f0d941b880cf18721a9c2f7839b05f64d128e8c5c10c0e35cc2e08d7923a20dc40679551187217bc71d81fb241f04cc5bb51d1879e2c4c6be8d73135a26a42e08d790d2e1a7c1ae80cf0bde389c74281cb038a370c707902782464cba2ecc6b90d4e17bc9dc85d89afb0f946be4f3b82020b5a6bec1d91afa033c31c9253192235cc2e08d790d2e1a7c2f786071cfa04cc5bb83d907360d6c9ee8c389afb35cc2e08d790c7218ac1b88607019e554461c85ef1c76389c0fd83dd07ce35de1528b769adb56947264d69abca11642814d3d9a7a10aa43ed70d10f93596a1a8d1c92f7094c4bd4997932e23126afc45b256935565448c3b0272347a6a3cd1d1a3e17ec6894d3d85c2342a698c45925bd176e91692f10bb5346e87f911104ea3bea1d2c2e10749342601882210859265e03c80770082010c03e887d11f6265c92c895299d71adc35496b9279254b266fd6b90da1330ea5492629967486c7e184b1241d323e28995328aeb01d40388574991b19845aa4c81838e4504258914697b712c47b343238d720c8a5bac05300ae156a588c4071e752a1636283090d45268e16088348c030efca18924b251d0e5e235849707e6135a135c3011919033e58880cf134635f41358cc315fe35541cb8bdb078216848fa439795fe35543008c8f04d62a1466140cf8c02323c5888d7d072e268c57f8d550c02)) (q (ReplayFast.packedGroup 6 0x8fc127c2c52609092e33680ce82a700e40348e89042e034c731816926460134721800901a6398c0a9833d1c620c744284217886a111421c85411d15054e188872280d301a4701811701a6398c10b831102a61c8a10bc0691c06045c0698e6302d2085c09d87210f02054c1b44229812203d4059421780d2380c0698e6302a605a409780390d2e1a7434f85c10b8a170c348831d063638c47388043293a082cab88023041a0cf414d8e5501123a441378e431b2a03d40268c090e1a1c0ca64954b1d0e560c9b8406981a6398c0348e1b042e0c6c1f28e70842f034c097869f0d2208a46ca82171c620ce41258e711b9609e44e9424b81a604bc34f8691042e0ce411480691c360f847188d950c7218ac72a82a704ea274a10bc0691c3608a46ca824b01a6398c0a98169007217042e282172ae2083419e8e9104de390ca59804d0dfe28242f88a06842f085c6db80d30d3e04bc348833700d2386c1e68deb049e25c21e6c10f068f05d40f4424f83a60f3473f424b81ea0fb472a406980d203b41a34217acd63a3a034c0d31cc6054c2e2806906220c7418d8e311ce2010c011820d067a0a6c1378e431b2a085c059808d25da048ca528dea842f1c343888773049d054e2e0822704764a2c748406981a6398c0b4815303c60f4473f85c10b8a085c386876f049601a4161930d1c8501a6069812f0d3e1a4419c8e311cc605a472a83d300d25a846ca4069807209d405994b31156004403486fe87a718e43158229054d092e069812f0b8a527472a824b041a0cf413793631c860b9415782b3275e36da125c0d3025e398c0b480390d3e1714348833706d21c8c3bf81130012003c08a93230fde37acaa58d951d2202cc1378248842f034c10b8e6282a7034c73187430e8a1dc40a98e31049e0c44125424f81a6398c097949d1caa08dc0b480390b8217142e19571041a0cf41058e9104de390c04494c905ca3a1c159842d097e36da125c0d31cc604bc0a98e31293a395411b8743042f1df40b4836882a71d0c3be81692a9d034e2e080d3042e054c72a83eb1c36059c12583d30e86093c9c08e9087a703e40f183d51cfe0f460e583479d1e59ac6db42b9895e1072127c1531caa08e41f58e1b01f2059cbab8039068e1c0a0a9c1530af2092e10b80d303623654114d65d1d19054e10b81530e3617141148d95007e026ca3a82951c6239c418f83e71c36059c09d8113022a4bb40298dea8453054c385824f045236dc04780b304de4ee415c8e308453093c1148153049638c41f38e1b02ce52cc15cc27907a5093e079857884530c44aa88e31063e0f4a10cc2c7275d085e10c8e1b02a61c2c70182171b2a06ac11483e71ca908a607a82291811086670182171b2a054c3858167258e0f4411482191ce1085e70181172eae034c0a9871b049e386cad4816702760c44aa88e31068e085c11a94a31d21093e1f38e55049e0ae41e8c11702a61c6c0d6813b06220c7caa88e30849f0604069810b007e054c3a6816b02be3a2c6f5845925364bf472182471c620f7473882730745085e701811702a61c6c70d95a902ce04ec18895511c620c7c738821704330f6c72a42179c36059c701803901f21c0c38a82171b6e596c15982b51c860d1473f421781a655b474740d382a61d3401c82171c86013412080d31caa08ac1f58e1b02ce0f4415782b31b6e39dc12783eb042e390c0698e550456013410c80391b2a08a46bb424f81a6395410b8e43007201340a9874d048208ac1f58e1b02ce3a241e882b31b6e0abc12793af274a020c03f84af292e15f474543d19d12093c10c93a085730f7473842298b8a09bc13a94991c61034e2bc82b91b6e1d5c6ca808f02a61d3410b8e430482013410c8e890e1600e40b39735036238c4b0e82290e061d0c38a80d303960f4473f40d381a613840f2475787b61714a3a8e31042e390c0a9874d0e3639c418f83a304de550404d8e03022e06b409d81670af30f9c70d42b982a61d3410b8e4304821c6c028824b1c620f9c70d8167057200fc04c92ed022602fc738831f036604ea15cc2171c86054c3a68241049638c46ca82b907a70f6c738424b80a2092c0a9870b0b8a010caa8820928ea0ca4188826f1b2a39c40db94b31812057c70190271bd50ae613c83a284833a242e280fd01e203dc72a8db71b2a02fca3a973f1ce238c413783a2842f08647448241260a085c07e80f11caa0b146db4219886a0ae210bc217069637ac0af83451cfe5d5c01c93230e561e4c0e483eb1c35085e1209305055e0d1473f834b1bd6171410b872b0e2e086472a82c51b6e074ca4080d71b2a12bc25894751d0e38c492382351d2108662e082390431085e1a28e7f069637ac12093050c6218e4bae87931caa0b5c0e481cf046208e47478e1b1c0638c474881010f32010c743929f297a3a2a0a9c0390c6218e4393821704820d2c1a2975d2eae4c146f583471cfe39543c982d702be04540e481cf02a63a3c70d8e030a5e0404b3587991d123a1c07e94bd0dfe3a2c11c85791d210d1e2e085c3086a0ae4a518e91087a3a1c21684bb1d1d0ae62e093ab0e1d093e2e0866d0433181c74842179c860f4c74783471cfe1d5c2e0821700ce059c0b58e1b1d165864ada8e87004e0864748845d2755086615c85d51b6e086c08094d8842f0d1c73f87570072) (ReplayFast.packedGroup 6 0x17142e1845501ee361c04c803302360fa46f44455848e0da41538e13009a389c70f84471c2208d401d84550e021d747098e27046a153cab1948288ab5a0471081652bc63782153ce271c3e111c6e3876f1b0e03dc15384a502d205ac70b84551c4112961238e1106d2384c0f5804d1c4e08d401d85c30dfe1c2c2528df912e2581a252c3691c26040c05084a4854f387c3b78d8701ee371c7138447048e384411a803b00a2011431c862b1c2a330499982a7118222ac8138de102be4b224b8c47d082122ae6c3923d13c91fbe1b486970d3e0d8a3b7d5f3093e388a127ce171c4e1b2c12742479c4e091c70b823b0e32387c22385c50b865a0471081710d96093ca4e9475051e4ee41248d871c3209bc208854f1bf203dc23e8e1d035e013c8e6424f9982033a123ce270e32387c2e282472aa20cb410483110652371cb408e2102d6388c127849f2be5093e01c8e1904de111c31c862b1b0e0aa407b81b729665d6c1278e128af31704aca878e85cf0b9c2154003800615e4034956908a6170425792c10b86115cab0876e8f3b1904545476f9d4612c474d4579800615e4034871900d2170c22b80c90c6218dc2a784d71d3617043b745798006032403486310c6e170420a85790e3e1c6426b8ea30edf29043b78a3e8efb170c2088e9f08fa127cb0e8d988ee310ecb324579882a000c06486310c6e137c26b857900d2170c22b85c1148228fc713876f8bde2912388cea50a6637ca001c069000615e43888e230ed7170cae247119bf2012406486310c6e170c6c38037247a03ac0d796811c46386471095650a9e548c89f8e1f09ae387420884571c2e12c423e8e2702e21b2c388475787ca1d5c0d681ab1b211d5e6c081af1ba115e62bc80688ea3170c20844978b86114c24b474d82ea5002390c5c30136127c9f8960285ab014c09182d4800701a4001871988a655a22f8c18303d1000e03480030af34c64ab4400380d25a0406480690c6218dc001854f09ad000e70f8e21088a17c46e3816b0af203c403486970d3a17049608e1d09621c6416a81230aae37842998cd319aa1c7c71385f300051c7e2e184568e3317c46e38d87036e38643718e228e2317046748ce50bda17cc27845f18a8201a22bcce1f1c420324318863700a6015c1f08de109ae4cdc70e4541823a55a40438140883b170c208806887c31a5c34e805300ae155a125c051280d07fe15a876a821f11642bd40d388b21d4a034c0691c3617043038e9103fe5582034c0d31d1e01a46e986310c6e17040bd824b03d24c649f9810d021e0404a99860d1caa3a246db84d71d0e3a4433684b105ce2c2cb718ce2849701a46e9817b0b8207a498c93f3021a043c3068e551d12092c74841ff83fe3a32173c5c12b11034e06985c10c0e3a44ab08e8d05ce07fc7458e1b0d960fac73143dd82364bb21edc5c12b8d0f4eaee87a081a7034c2e08aff0c0e3a44ab08e8d03fe386c1e983ed021e39543368e8885cf01a46e995f10dc6380c73882e70352386a14dc31124f9034e74680691ba618e434f85c50d2204cc1ed8a6313ba0a6c1ee8e1b0dc639c40698d952b42380c1ca8a1906f60f8473f808107aa5d2a1f0c0691ba6031c3d0849b004e3a24a9785af1d150f7609983db13ba01a46e9817b079a36540f485c5010204341048e5504ea38c21edce8d03fe0b9c70d43d380d258846e942e780d2374c09983cd1b2a5a0cacf8e03076606bc73841ff826601a46e981ff1b2a56841738e0287a3126cb3741ff836a07fa1e6c1070f420dae013879c85cf06a40ff429b93ba29942e28a03041a07ec718424980a257b2120c5c10b86595210bc49b0b45054e08081e881a709e413b8e3127723952034c15300d2034c70d8e8d036607fe3718e7081a707fc06986970d3e0f649f9835b0c6218e49828217078e3cea10bc6970d3e07a40ba964883ff054c03481ff1b2a06c40db8e1b07c239c20ffc3ed02a601a470d95a903660a54738415381a6398c097823704663954a4e8e3080d301a474480d31cc605a40a98deb022a085c6ca8241027607fc07e8de91ca909060698e630b8a0c4418e831b1c6239c414d820c842f054c6f5811500d23a240698e6302d203dc0ff813b06220c74abf8e3083ff04540258e8901a6398c0b480390b82170c38c871f0e4a4c8c21a84391d0e5854217415380d23a240698e6302d204bc01c869f0b821a4410b81530efe1c7c12083cd1b6e012437f874d049238c419c831d027600540ff8a0906d6102cba742d58b8a170c01f9716849301a474482410072085c0698e6302d20f346db80490dfe1c2c0a9871f00a604bc31886390b8a170c021949d1caa0b9c188813b0226003c08b80331c06026c6ca80b304de09249568e911c860b5433682b313e50b9e069812f293a39540248e6302d200e42e2833d2ae208347218e9104de0b9a1e6c0691d1209040a9871f042e014c0698e6302d200e42e283cd1caa0f447188043204e380c08b813b06220c6c19e9571041a39c47218e9104de0a6cbad8d950e1608a21e8c1530e3e0f3472a80691d12090410b805301a6398c0b48039063a56dc09d8e030012005481386ff007e1d346ca827503f90f360698e63025e527471895b71c06483cb30424181fa03ec72a83ed1c35054e0348e890ea2054c07e80f1048239546db8e4306d3))) (q (q (ReplayFast.packedGroup 6 0xab438c8df10e1a1c0caf18200802701a40f29565290a000419b8d9b02760d941278579083a11f40018e9d01f617140438089069a0804ad686ff03621c2c05c826f041238dc13c83df2bb1000603481e52aca000c2a08003000204ec03481e52aca52143888579011a05bc2e184ef00721bfc036870b0e361ea4208806903ca559438880030b5e3a4c750816f008a1a5c34e847d093e36640d885f3016a58742c6800f002636ec3978051204e157c2ab82b90b4d13be00180010b5e04ec03481e52aca5214388857902de0d942e195ad2b8a05f4208856f049e366423e86ff0e161c62000c0690b8625c403481e52aca000c2a081e500d25594a42813b011a1c440008579000605bc1b287450e8e093c27786ff00da1c2c3de871909ea3754b608e0489eb55943b5817d0ade0d3427a866d07d237f23b5c4af1bae371427a84b10cda368c9ca8dcc89df15e4001816f06ca093c03687bd09dd1d1e3b580688e8b07940349565290a04ec04687110af2000c0b785c3007201b438187bd0e86079cae284ef80d255946cc84f50cda0fa46c641e7800606c40f340018af2000c0b7836500d2559402285c32ad2104403a8087093e573412786ff00da1c2c3de84ef1d26366438c856f1c0e06c405a961d000236ec29990271bdd1c660d39326849f00e401d8037049e36022bcc78f069637b22a0c0e90e3e573404c9602811b01a42a7800300d20794ab28ea301f656cc0b794850b863a6c02783371b4200dc24b86ff00da1c2c3de95690822020c23e80b52c3a13bc046960f1b850cde034876b03c904ee03481e50b860cdc09d85412b8a36822a0c06903ca0cdc09d80032aca170c208849f1b3636646c786cb0b5e10aa19bc6970c721a7c31585c10b8a089c19b8239047608d41178e4f1c5a38fc104828f293a578c95343379cde08dc1198e5f1c765274af18de882770cdc001874500d20794ab294850276125c00180f3006e01a42a7961f1d35125e00180690362069c6ee85411c1d04ee00180690276125c0d881a71b9e15046ff449780d20794ab2813b066e000c07980370e8a52142a7961f1cc904ee19b800301e600dc3a280690b8604ec2bc8dd92ad210442a7808708fa3a541a694c91c121c340d384968af31b2c215456f9bae0d34703413b866e000c07980370e8a01a40f29565290a06c42a7813b0d9621e4998413b82763a5219bc0030e8a01a40f29565290a56cc2bc95ad066e39a409d854f1d2904ee11d8003036203cc01b8069009e532438680370dfe1c6c2e285c32ad21044044847d016a4734007826f027608249804337800601a40f295652b6615e4ad681b11d4203cc01b86970e8a5214022869d0b8216bc73386cb047617cc2c687111d26013ca6486ff00da1c3438d87cf0ade157c3be95691b7601d40449027066e155cac08d3a8adf18c431b94b70ade37bc2978053204e135c2d347118a9e01a22f9c003036201a40f2956501e64c2c2f9854f1d2517ce04880370b8653243868971016915e600180f3006e1d1403481e52aca170cab484110a9e021c23e834d261602440d380b50e1a15e4a648e950b5e3a4a2bcc247047639020f2c0690e3207922b8c239046208dc71d832d1cdd125e05a961d012236f41248e08852b0cb42b98e330a660d2c6f1424f9b120cb46c741e580d2170c31581e50c6e35e2123c23b046a399c1968e3483cb000c034849703ca03ec74f41e5849e3ab412380690d3a07942a780030402125c12794852ae61a5c7528ddb1d2e00e402785711c160b542ab8711052915c603481e50a9e3a5c0278ddb00723a9424b8e9f048e1d4423e80030402093ca4295730ae215e46df94dd2992586c1178e6b069639222bcc1c30af10a562e08a5b052a29622b8cdf30e220542123c06903ca093c24b80031d5a091c195ce0b034a376a14ac5f30bde15c2123ce9f1bb606cc73c829507be091a0f2ca8b069a2a2c0a3874700060cac0f28aff9c1606a473c41e5849e56fc3a3832d00d2125c12780032ae655840f243dd80a60f720f2c069092e521400180450b8a170c7548aff02de014c08d81e5006602646e1474780d2125c1279485000655cc02285c10b8a170c3a28cd518665584029811b1c1e00cc04c8dc30e8e079415794751cbe54646b64cd5800601a424b824f1c1606a474f8ead1cf20f8c1234c33ab7e558457fc00300d217046fb845502a214bc92b4a8bac7e01a2455c0f901e636323c7c04f009a39123b7c7111d2d1d160b7873f82da39a20f2c049000601a42e081c30e8e0794157873f0e8a1c4ca4584af25821d74991803b1c6a530c719475d844e4c142b9474783865bdcb2d471f81f638022bcc4b10e8d12961708c0688ab383c7518df7054e5b8219bc6970d3e17042e28225059a0d72153cea927ee3a6a123d58b24b6033a001c069048e000cb1f8152853717043c785792dc617ec6194003849e091c001806905365a046de8da31b861a7c34883e507d636cc19b8db10636565a14dcdbf1b86170cae296831afe369cab081af07ca36ca127c71f00d1091e00180690b8636a422b87191c4e091c7088235007601440228e1f088e0a9cb408e2108aa385412780fd094a1d3ca718de102364bb404c93330696384c14d9476894b09246fc870d1c46170cae284111b0e11f404894ca88ab0a9c70f8051008a) (ReplayFast.packedGroup 6 0x6041f4906e83cb11340d0c4bf09fd060614c8edb052e41cc0248f6904de001c02d805f03021d3c38680b3036a0fb482e4181809a4194a69800b1bea09bc0d0817d050a0a0c0c041a184de0a5c1498181a0e6418418c81fc82fb0b14164937f0bc24dea0a8c0370092564a09ec66d088e4e8209dc0f12c4504b6a3386b32bcd02e60e0816112ed02be1d28a4c80c7288450d8a2514461adc32b8063143e17d405c4063815e285c0318a13287e17ac51286571436288c35b80b98dce20f43ee92d1142902be50d80af0abe2852057ca251442288cb498a1c80c7018c5114065850e4f5a031c0631436289464688410df62d34510406394465ae450a4061863a408200ac061002a1a5c34f964480c30fac00ac01301d2018400a8e1f01e203f46d48e1504321fba00ac01500c2004cb2e8e2280c30054009862b0d22018c03280611b5203bc70a81332cde126c1f186e480d312ec05c406580c6004c00a80272bae388a031c013002a1a7434f85c51c3e03c407e8da91c2a026403087a328ea04b41378065002638441b48e1303d6018c0748311034251da032d55d1bd1018601f85c50b86092a00ac06901ea04ec09e80bf0482005472b8de701ea396c29980131c2a03a4b1080f501d636bc074800107fa37349318a49035602bc6fe8409095e4e4a00acde900d203ac009801506d20f9c6d440159bd204f4036813b017e0904009806100ca018c000815107ce388470995631c3a0fc429984212c261e9c00a957a82a337a400983e71bc102fe34b869d017e155a09ec06901ea03dc0098e1f011a396209dc069027603dc0098e1f01ea0fb472c413b81d217c422c806901d6004c0748da90276130c281413b8026389205fc44d2af101a60348d970b82170c6cf813b048202fc219413b80d2365c6cf95670026361c2e085c3263210b4abc80bf899a36640788d7e80d3004c6c380691b3203f46c6813b030237a2034cd9f0026361c05f8d7f00d20184074966b1b0a054423e85f11b06360408a800107fa54b43ab813c82a34c6427e40bf80d2360c0098d8701e203bc6cc8d8d017e04ec0368da11b021a7c34880870302060cabc949d1b1e0ce46cd962f1b1104ee0098d8701d207a205fc0f11b32004c6c3852f0a66366c0c1810e811b0f9c6f440698026361c07496208027019400080f301da004c03495cd1afe01b41b48da11b1604ec6cb83f10baa02346c181e51b0a04640e080bf02a2108426d957c82a304ec6cb852f0a66366c22c94ec817f01a4079808d1b060194ae680ed1afe004c1b48d8b00da368409d8d970baa07946c281c1017e00041f8805101d236040be85331b3611640a841e5acd6367a0bed611101102360798069002657340368da101da35fc1b48d8b0276365c2ea80bf00a2409c04640bf80021704021817d130d023603480f3002603b46bf83691b1657340368da10276365c2ea86390d3e17046c280bf1b220e5450f837b011905f62e48d88817f01a4079801301da35fc1b48d8b2b9a01b46d0813b1b2e1754000828f1b1217241e58d850b82364c0e28b02811b364c16392b71b3d01a600980fb01d218e434f85c50d2200fca3a80690e3e02fc71a805101320da47398e4702fa079c703839503ca0f74046833b1bae3a0418f837b038a2a7a0f3c5c528ea38d4aa48dd7074609bcb3141e580d2004c38f836901d21a5c34f8363013202320bec0fb00d2171400994751c6a1c7c1b48e4703d602640be41a1a9b61d2a0bec74b00c603a4a6d40698b8a004ca3a80ed0002170403680691b8636ac2e4817d034236f40f282c31b6a079c16a834b1b4e36c40e288ea83cf36d46de8db90d2e1a746d285570a66072457541e581da01a40d0817d1b720004009806d1b861714a3a8dab0b9236b42ea83e91b7a370c2e08db10d9635ba0d0c0ed00d205f46dc8001002601b46e185c528ea36ac2e4803f01d2170422c81e5034236b42ea898902a1079607680692baa37020d0c05502a105f60768069017212ec6e04151834237a209dc4bf017101a6034965d2cd63aaa034c099002601a48d040b98b82170c16c40698132004c03685c528ea130c25f8068811b0b1c06f406980260da407480010b82392c71c8e0d1d323abc03485c90baa2c0a036c45b049901a60e280df058e3a0a033c75b029d004e07c80fb2e1a22ac72c80992bae3972001c43d26450006034968100d2170c22b806903ca170cae280030026000403382350276089c11c806d2ac256c414795a31b9101b631c862b0b8a38ac997955080cf004c000806700c6089c09d806903ca559400185c52b663774036955104120c44194826f1cfa06cc19b8da1296657d2036c063000601a42b9875d1c760d14157823106963a1472f8df703920da43c98dc30e563af438b8e0f29021c846d04013800204ec03481e52aca000c2e195c5065a05f42a78573069a0d2c009806d2b66368424b845480db0cb42b9834b00c608d41238d89052a378c6fd85af034e0542009cea9046a38da000c13b00d20794ab294850006170c0008e9d002657140be8d9b069a382415695e31be1004e00087111d2a004c001806903ca559474e80fb1d52170c1008dd9007253243a18411093e079c6cd401380d2153c09d8365066e093c0008d9b000601a40f295651d3a03eca428579083a11f4ab480131c12)) (q (ReplayFast.packedGroup 6 0xed415182dd11b6184402d86b70bf6545c030c31900c101e600688d103f6016e00688d10c821abc2dd86d30082010c022807b00fa236c30886b70bf653f42e78ffd22f21fb42908314806b098471e401d907e1fc4697401b8cae19c2006c01b001a016c461400d8036003402d88af003a017c454401d80b622c407386b70da61bbc00e88b5115a1884425401d8c9a00fc02280348037003407386d3007e011400d89411322245435b864d00be23a400e83a910d224043108969006b11bc2d084aa803b003400d805f11d25ab4480839b1322250403c807b00fa15f4b5c86111316477c2fa80a48037039c01a801b003a068c07396b92d26016447741a38d4e010402188e5066625241b296c2803b006c03c8077008200fc02181fb003a1cd41d08f03036207a487d401d90ba00d40d180e6803700d4073807900ee01ec03e83b3003a006c42e884f03470c4c438401d876600d40fd88e501ce5ae4b4988ee80370ea41d98035003a238c326801b0082010c03d807d0c220a147fe401d875200d403d807d003a23f409c86110082010c7fe85fb120900761cc86a70c920bec00e890d02721fcc33285eb298e245a00ec3a907321a9c32682950526006e371803f003a006c021804509563c3423781ab034642ba149c041008606841498936852b0bec35380e70d6e19243698041008604e431087f30bf63fec2d0896c806b0104021894f123a1ab402f88f503f600d41d48877121204e40d08973052716847fd403580be23d401a8099874221da01ac94f0082010c1498ff4801b00344a789410dde23f432386a701ce1adc42282af006a0a5441f883d267215dc3f887dd01320a5c4a1865d0bde4e74b5386cd1842589c4a481710eaa19c4b38866e852f0f1ca6382230d864efc2f5970b11624ecc472429581ce1adc37583bf111d026635380e70d6e1b3c2df85eb01310a4e09c8876801b0a4c03c807d0afa017c14a899110ee23d494188c30dc6003214ac041007e0114b5c8295052e40a476686e3080e02c400688b8852f00fc022813911d2101c8e781b71e710a5603c80770082010c022807b00fa21a44278407239e40a418f91748527017c02d807900ee00fc022807b00fa0a4c45488e91622213a149c04100860114149840722ee40ac0fd813910950a4e020803f117221a405881391d9d0a3e20381fb22ed0a1647485fb11dd0a0e0259398849f48fc125d2551919091e37b83072586088c361883084831a0c98b423f8b764caa10cc27722c508060e6905c83fb43e418f911683d7426c7c1905483cf43f48a585c9227507967f6970f214906861d0818f2b0d06069b0915482fb3b1c7f381a71fad039e071805900f600344cb40e387be039c18880e281ff05b480840e39362254c03c807d0dc615f4b5c887d01c5039e47d82ff2d8d038e020903681b709e445440c38d7217d496840a58bd617eca6389868133531c4a1405f85fe0dc4b6a405b876a003202cc6b305fe5d02006c25d0c9e38f2005c05500a218ec31982da800f013402494d320ca3da40058007001a3b6c02c805b255a1c14830909100be41ac13a88c1117605f42e49087092a41fa02fc1032ea5016e0248f6929a6016c843805d820a079202dc059001a3b6c026906529a64ab43829061212205f44c6891b0b92036c0714059801a3b6c005804d20ca534c32887052122016422680db210e05f448d4059801619440248f6929a652ac83f818129a60134832800b0e0a4244328800d1db605f4241891a801b001c00580491ed2013483294d32b7612fc84380590ca20a7c8308705212205f4006898c80b301243d18f68800f01247b480071db603fc02d4007800e09bc0248f69009a4194162906b04ea016202dc00704de0124a4a8f68800f017400580491ed2001c76d80ff01320a8405280c2800f01247b4804d20ca0b1483582af000e016c02f82e50eda1c2c05b94d301b611f40248f6901ce060684381050341039e06d847d0906038ea55907e81b711342259087090641fa02ec04d20ca087411180491ed20b34162906b055e001c02f90732eb2017406d8edb2a3606dc0d78fcf20960474a7c40db809a41940248f69058a41ac02e95f3014b013483282230016013c32888c70bb622f202ec04d20ca09bc1398059a55a4182006c5c92bfe41fa005c0491ed2013483294d31bea002c041800d05960b3c06d81810c7900360248f6900160204041804d20ca534c6fa805900923da4005804d20ca003408290870102534c0fa82250bbe42440be88d707864f6c48389ab085220a435f895e801b002c040804d20ca534c02e81f5001a178c112405d80923da400580810106013483294d31bea01661648d09044a4abc05280e6801b01247b4800b020641ac83c8105210e03fc76d8081009a4194a698df50c6a18ec0fa82250bbe42440be88d713560ef4b1b890725422304aa1827520c1002e0248f69009a4194a698df503ce038c267883480130164006800b0012001c02d831f036e0174a8e417d82fa19b483540e381c600ac01480a3014a4abcb81842c83cf01247b4804d20ca534c6fa82cb2cda0b240704181ab72531c9b5417d80923da4026906529a637d4081823f058a0bdc0c0817d2552013483280491ed2040c1628df529a606042f088348303013483280491ed20b1411f810305ee) (q (ReplayFast.packedGroup 6 0xd9c41f87f10196222c254814d0d4a19fcb9b8399293e22241d787a0829b015c028847509ae227c333889b06ce20fc32987f10196222c19b84a307fa20f43e196511121032e27386430cde17d4450400b83e24944065800b11422254445807100ea22442be96b90d525704b729320801700940658075081a002c0f89251042a01c4037805100a607a49aa95c110b2112c9ab814d21d2120c774421580e201bc028805303ba07a49aa9356829b014402981c10297070c7b3400b819607c4023891300a2015c0a5866b2cd2002c31d83d726cd052e928896700aa233c0a5930912f9052e35e8d43127903365b0935329f5032e0f8805700a211ac19b84a3004a01d4207404783e2011c928841c808f10b4319805100ae07c419b80471246128c3338965134226b44c1807100e601d44d9923b0af617d42b19222808f07c42168667134226b433588df108e22944c184e7056e49444b2805700aa011c0288053210a461c9038fbd0296053410a8213082e106406680ca856f07c421689ad0c86260c2738667134219ac46f865300a2015c02a89750daa118c8c392071f7a175415b964d0cdd10b6028805703e2135c23a841d914a260c038806f00a2014c0f49355110207749ab43dd80e2015c02980750d1e1a4c3fd43378c5218b426b41f1866e24c4452807100a201d44d989570afa5ae420e84bf03e23efa19bc3dd004a01d42198337113210b4445840d09c22244210c40723f90cde19b8421086612c424a84bf80ae01440298bdb2101125624a83dd086601c4037805103d221640ee81f11f1112c620e8432892f072c0e99056892b0f7421984e1083911b634786930aad10760288053083910ce1ee802500ea10b4206843288ab014402990851f7a071c2da444b80a2014c89e8fb1038e41f2219c90b111a01c403781e910b657040ee8efb228e120c89e442d866e1086012807508de1934a37441da10a3ef40f8c0571902015c0288053083a12c40f89080883b015c0288053210a07c60e983d903e10fc60b7816d0da10f9e037801f0f410f761d2893c879714cc7e043378b560cda1d1d0830962421a19bc33700a2014c4468fc3211a071c0e98369a626454a1a5c05500a2014c1e3835907d20b4219cc05700a245247c584b122850cde02b805119650ca6918951125450c5e26884c90c790c560d687b885b300e407c81c52d9d0b3616696b90856157c57642cd95ba2b642b18ae482ef05dc0938342859349342689652845309dc0d78228858f0034a4642c3806e03ac37a42b9acde030414c95de8543026c2c6819c852f1b142d58550852b0d64a13835c84f71adc35e8d5083e347a47d484b123d9068e22c94d0825b05fc09640e38d76158c4f840dd89ce4d2c2c887df17c5036e322825305be09ea06bcd1303f61abc32482fb04aa0e6c6a393b30fe61fb43fb92790ece0e0c14081ab14a902ae006846d1e6902961dd83bd161d026613380dd015501f627384e3189901ee296867d0a4d01e632782a3055207c4105407787aa4f7a030c0f10962035a02fcf8d0566441202dc63b094d01660e581d3209d010e320851e808317ec4bd40358272159481b400d806a038c01a899513621a9c4d485fb0c82003446e865b00f601f4308804100b223ec02188c500f20b741f48671101e1e7c2e78061237a0c7c80a4043801a01dc021807b04de0b7c0fd82f722c901166b192cb269d00fe36a8626806b00fc01a805f11ea0ed43278e3d04c22424022839d10ed011602d803f006a0ed43278e3d04c224241de8991019e190431a82512d920b7402f88f50cc6039c40886b50d7a1e249ff899c807f00d4461805b007e00d416f80ce807f017c01a88f5006a230c01a899100ee003403d82f7008607ec01f809922b500fe021803f1e0201047f9839907520f940d181b121ed00d614a83a9008a193c01a4045852e0a541d4807b00fa184435b805f00b6198c006807700860bdc15080db117223a4022915b074221a2022c29500b6198c02f86b700f601f430883a9052e01dc00682f70542036c47486ab1172010402282b92006394405291968573010401f8279063e3b0a06dc03f00861a9c32085fb22ca545c78e919f0632036a150c077001a01ec17b805f00b6010c4c588ef117e0f0c0fd915d0782227214bc295075201ec03e861100be016c01f8043008a0b7403c8297131623bc45f83c303f622741e091c704ee3c1214bc2dd00f20a541d4807b00fa184402f805b05be22e445483c3052e0f0444142978bf61a9c35b8043008a5a1c8e3831922e50a5603d807d0c221adc02f805b0082010c14b829505ba0b7c03c88b9115a22a435385fb077a039cb42831906363ff214bc6b700b6241447780e7073a21c214ac6b700be016c14a83b5052e240447480e7073a21a214bc07b00fa184435b805b0cc6010435386410bf653cc3389517077a203c470879f00c2173a14ac05b001a01dc03d82f7052a22e4b6988ac852b01ec03e861100b60a5448088e9077a1e9214ac0430bf653cc8b283bd03f62382149c6ed1086574a142c31f063a3c7a0d1c05b10aa5dac43b40e785f6527a052c6d311d226444a0831d062e1adc2918521291d016e02d83b300b2016e00688d5001a016c4664079876a5b2202dc00d1196003446886410cae1abc020803f008601ec03e8079114e) (ReplayFast.packedGroup 6 0x8340c4827d0d62145c02396b90b061f5c3ea93390f864ecc29485fb1ac909f63588d752d7229f409c85290f7e1644a0b8b0883e32de45b686af00822d74a2a818903e22d2c4f496b90b0604e496a41f18a162d2a0c1c6d52d450106a9283a903e2010452a8d131a3a2d2c6a383a112f65ab45da40419a7a0ea413e81f103065ab402041839a7a0c444f48b7716da2de446481390bf6169cabb8a93006a40f40ee960903063fb2020c31100824974abb830d02720e8480e430d94fa2a1c54489ed0c925a7a020c041065e0c3453e432f82720e84058901d0e363caa020ca37197a33146638ba30742010213ec27d0b4207c41d486df2a4a342c6528d1d09ce29541758b4b01620e841978349176a0f14b76839309f63c9a1a4c2530bcd0cbe12882650bce2ed213ec5a103e20c441d4832f027209f4a9283c328aa2ce42c683a10a2e407a13ec1f1065e09f41d480cf1a7a139ca9395252d5a09445bc86f717bd09f6197827d07520b840f88d732a4e5494b5684e704a20d245e986f78742179a1e4c1dd16250cbe53e827d8b4209f451b8a75061b2a1c9c48a8884fb16840f8831105d60ea409c827d196a549459c832f0d2a1a6c18696f52ed90cbe59c83a103f60c4456681dd065e09a410687352b3e43ea197d46315f60e5213ed52503e24a0c1e441f184fa07c460c8c0e84fb306461c41f183e2306461d41f183e2306450741f1aa4a0cbc69e938918620cbc69e938909ce5ae417593d103e207dc1e480b104fa1f942dc81dd161109f632187b10eca1fc4244861d04fa2f4a1e4cd3d06932d2c5b68b7727122de2197c32f18322fda197c5a124d630e45078c29181e30c461d8641155a17ecb5c92390d1a305c9288c0083e30ea4180832f066a07c41a489de85b75afc41f42478cd209941e482230dee091cb4a80a105b51d9e04393ec847f0bec11f475da92230bc3588d108eb7197432b94048eaf1b1436192568517042c1458755abbe58923a7c03701ea4c8a21dc04b2ba210ec9cb474b82021e623a3c5b5034e5c02390c5130b4a00321f8c0fb0da21b341f892e48d1b196427287208c33187430c868c8e534f143a24715ae721d1209ec6b70d7a2c32033c2ff0669004611c813c801f08ac394871501a2003c00880668e8b2104a2495d3019d1ce64f38a0d2a16288a397ca1f2d5a2f5a323c6b32d1a15e631586e4847b08f4b7d44778d86199cb839309287e0884121800d0b7e11dc9e9845b0c210036a1f93090486088421486c30cce5c1c323855116fa05640bc8579001a1372390c5b12e3e19ba38fc2df2d5d1c6e06280c7004e510a38cc037007a3cf479086cb1e711c5e04d819a89ff114c27f4711861e15e2375c03b007a1abc2e846b9807a267c4cd899916c220fc99c94fb13091a1634583828cff0c949a882808cf3073c0b1814f2bf64a6205cc0f9017100360068d308ccb0034a50465f801a330a323c00d2879167e006859e8c4f0034a544621801a4dd22f9c00d25f9178600693148bbf0034a7b45db801a526a2e1c00d28f516fe006937285e3003417845a7801a48a22bcc00d261d15ce00692fa8adf00349484033801a00ca045c00d011515061e1819a8a5b09dc964452b84ee09cc78445278552098c130819a8a4307748a9451f801a1164400414f82c6053a27ec64914dd115635984548173046405c41a18d5e068227ac04f0ee113be1dd87388277012409d43f78c660fda26dc5c51509105e356852a862b0e6c20b42158d4e085208bc1170629026623b8098848f0f24123400984f20022267c51513dd0c2e1859428866b1acc19a433b8d660cea003c04b000d08761e382ef043a0b4225fc1c52dfd09f6312827c89631acc9ac449584ba5a6222ac2ff2b21112e3599114871b02a41c644338d723572216c62f2775107636a92d288331aac34244178d5e561a1f3c6d50c410ade36a927e842b1adcb43400582ca00120f8c6b329fd053632196f281970cc4a254047987635545bc8a890e6a35d2012c6b128c1002e028805703e21354023800b0b5211d426b96690cce032c01288d912c253a41e0865f107a1f744a689a52ec6263a012c1f1008e002c02b805109aa16a4065847509ae199cb348337029a0094467897d103a20fc99c89790bda53d41fe84a312264a8c49e402583e2002c02b805109aa16a423a8337004a01d4a37805100ae07c402384d5001616a40658215245a210437d83e71222216438e890e842b011c0f8805700a2135400585a908ea135c333895d06ce210437d80cb066e009403a83e728de24620a6c1f1008e002c02b805109aa16a4065847509ae199c3528679042a25f498b88410df605341f38918842b07c4023800b00ae014426a85a9019611d4b348337042a233c40e883f0eca19fc33c86a500de007c3728399293e0adc47f8913075e54aa15bc67f0cf21a943728399293e23fc1d683af10ce239c57e88b6842b19e40f880470016015c02884d50b52032c98b88410df6085415b83e71221085633c805700a207c426a8047262e210437d800b0b52032c038806f056e07a402b805307ce085442c43e789ce115215bc6a5029908560ee914120b614cc2d9414d83e2015c02884d5001616a423a833709525cdc1da83e68197015c028847509ae199c3299669066e01bc00f88971126221444f889b0d7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1247c84341807200f401b8ec885af0d04351863905ad233602788cc82bf057c7e481631fc9244e46f8ac692232fec2728bea918b23147e2490f9f7a072c8f7490d8bf62dc2485d119222e448c87c87b91de523a63a088e8921317043038cc0920b00e401d80371d812406336914891ff43d40e0909091fb35ec999853091f700041518d8d1ca6397c3dc8e2a91eb44e433691308bfb3e342fe905e8ceb23d458385f516051816227935a8bfb074c89c42d785ae4c122fbc5fd0c0a17dc6b741eb8cea07aa47ac5fb2c012386827866d20bd2276888866d22a91c4e02588e081f700f407d87128d9303e436441eb83d622747b581d320810b0e1618fe890a7214c36448ef8382072486f416182ce058246ac231046e43e2429c0fd11a91d0611c8231046e23948b4408f811e071c95d80d10e820b7c42948eb91d646a421b91aa91d7110c21e91a491d3239447148e783e608342e286a291cb0cf411548e3846608ec8b24713887e4cc2161cfe30cda3fc206ac2c30e260352470c04d00923d6246ec04b11b907f60fe831b063a43ea46ec0491ead236e11d88c281ff222c07f46778cee10aa452cee51e62074475c415f82d2059c0af90508ceb227445281cb03923d52075c6751efe03ac77848d991b2237446d48df89ce139455f48dd81ee03c475848db9dee03ac7c248d981e603ec0768eb882c305b40b08fca8d934434a448f968cef17d4364467581e603b475a46138cee184c33a48d7a81e0b923facb970fea2e7246ac0ef1f0910e621c920c91a348742d79222919f17ec2f68b70919b01247b047a984ea1ea2465c0ef01ea3ac2464c1c71f9d231e0e38eda918b071c0e5907a8007013c00148c388925722460c2b1056a3d3233cc1190cf122fe1ef92de917b00f49de48bb8c5618dc25343279df206bc851422f8d660c9c351422b917608bc11c822b230908be45d9181045e465245dc22d047608dc8c140d183c64ca4068479382be56343c94621aa4e0c1c31048b98a1633aa45bc3a51a0d22d62858728902705f40da88129163033c27384e5192922be3608556915b50445aa4711878a4f3c9f1953b0e2122ae2fd946491533e0484c81cd20a5229e0d681af1d7d05f69a6817c914b411484d81c71ee5227644e81d1038a073c7ab489d83d6070c0e08f5e801f0acc0074201913608040e08f689137429c1008f8a9133186438448978d625132447c6b30b821b0ca5a40ab8d3e02aa446c11d28b1222e0b5816f02e23f92441c6370c62135a43ec0a1014e0b5a43cc0392b9521de09295288497092c5a6420183860802240c085090121c67b79095038e410a434c3672816517a42ec55f24ee0d9a42dc55f2b4e0d9a3d7c6bf0f5d215689a9025034a43723c1c78318b5213e0a493570382071c7bc484b831e2ae2423d5a5157921161df8aa8908745f418e91c2906f432c7ee831d216120c641889c715d22ad2418c831143606346384831831606445314783949a2d0c6038d07175a0bec3c148298316077458d482788d6199c26b481f80a601541ac44ef83ba13ba40ec7df0b6520460c8972f2831090e02a8243011520260ee9417031a5b9c3ed480183ba062cace96d88ff71a1441d922c8b0b1ec497f86fb0b0907ce0f9820c8f3314ac3cc47f7836e06d47f74219a2e2086413982791e35086610c8f0e8feb2f1c2718ba48fe7139c2708a428fdf29c451684e314791f3e4bf8c5a8f833cb480f81b122591ef6298839b18d11ee613c87a98b9214c23d3c08301120bda03ec07d18a231fa03ec07d1886139461e4799a2da09d4793478f84ea3ca201fc39f007d035e6078b4b01ae31923c4c03d007600dc783477d831e1f223b8c18f0e511db682581c71ef500fe12a864b007d01ee20387f50f8e01ea3b5c58108c6160c508818d155d1d1e5c383c115611bde1de83bf152d068609c81a08d0b492497f818f2cfe160c3128684875b1acc18083ad24c91996273946a8baf0e7407345bda2d646dc18e90168a632dac3328b2b13c22db429885d716ad14c65af86f716da16f458e86b31ace0ecc3159743169e158c29845bd96da1adc3328b2b13c20e740738b1916be1bdc5a2813916d216f49688827104a1f049178a6d191a2d3c9288b3a8def2db45b48b5f0dee2d5c2d08b45166a1cd6b5c95aa8def2db43328b2b13c2175e2eb8a8c8ccb2dac5b689e116be549c1328b190cc62d1454685e783ba54e22c2c4630c86139c3a3858486070c0c10445d7831a207ca0a8b4488f311e433245bd8bd617d4a638b668a635cdc59a8b692b562d7a023c6bb0ffa1f742de85d70a621b32020cc19008e303c61880472a4a2c8c32483a92d5a2e0ca2a81890082307c61c8c3b0bf61c7cb90880c86931aa466f427d88c6139c13e432f8d4e1e7c3ee85cf0d9e07dc1b28334856f5ae49c6427d831a077441b858484d329d454384e7146d07c65bb92591671056632184e70ced011ea92804103e2011c6a78a6b1a0204e418883a92a4e0f0c13485172ed9011e0f880410752011c33e86870d1614342858d1303f633e4a9383c328aa0c1cb5686c504a22ed413e877914aa52b41d0815928560c8213ec64926720adc9d98cd10bd650fc68c4047808e344c023827c861b543c244427d83e20ea4b568bb514aa0e8468e8d4712f5011e0f883a907865154a9382690622) (ReplayFast.packedGroup 6 0x57946b4946703c60b649c992172e365b746b48a9f0fde451c4878c8b01c10b66af285992c8e322c9b481ea83c7519c9288d692bca157442a81e3242e5c6c4898a8d0979078ea3392511ad257949d685130b324984b238c8b0a7a14ecb658913018e4da40f18607109e1e92133c62706b903862fe849681730b641f280b907660ea41e7819f01c20586a33816103ca582458e817903d503861d483cf0dc20b641f280b901c103964bd835881c3067c07096dd287e239c64588e1129223d2070d5e50b56239c22e9609010a05e430781eb01c20394133966d0959215621582e115b90b66b6e82d88f4b273c4e889b5137226ec3d28609136d12f64e789d1049626fa16cc0b907ca0ecc1d49467033e05844e789c5137227044e889bb0d520bec28586570d6e1c2205cd6dd01720f9422c857d1ad205fc0bc943f079e0ed41d4819f03d6130c3d188cb03ca252205cc3e508b215f4af28d6902ba05fc3b3818502f250fc23583cf0c9a3f341d4819f01720794b5288552ab22c741468741097a19d490888cd22aa40f48799205086e0b6205cc19f12ce45548da908f017243ca2fec5fd0cda016207fc16701fd08060c482008e3f191438f415382ea054a4bdc0a315f91d0e4bd874291c708dc4714b3582f6585a267c699025911ce23984ce81fb196c9ff401181fa004250dcce109c632d2462ce831c1a071471240a5814a287a02ccf9500b23d6c0e48f7e85270efc14945fd918a17f21bfc53f0986286a146d5df05190a4e149837e94eb013c0248fb69343013c4d048e7a43646cc336922491cb02bc53a47438c6e18c426c474191ca08d20f1c341119a057c3648a9f113a1fbc0f188e70e8608d43a08702811f41b47cf808f1e452cce1598f1096573ecc21e8fae851b0a343d046038cd6180cb3447e98fd2173a46ac8d521ee08cc8834afd85964a924bbc977205925368608afd21d51e464a68790963b529c73b95f30f462c6e2358af096334b74971801a962347bc8fb91a2958f2b1c8744b0f9e8a19b47a542d38c5218bc1694b0d96660b7c5cd4901a2ae24048894b03a12a42a433690a095fb19b487a4afba3c243c40d4915293132bec4c48fed03523f6a4c4cafb0366262257dd01d225606948694aeba01640fc336903295d346748f2866d23ad2b66878903b034a454a4c8cf4921e2069c8a94969932a2644336896895a309cc13b8eee958f42fc33690f2957f1c5c4a74245848a29ba55ad663129d2a365469146953f267447f866d113a2a3681881b11e8905860b0884e951700e498d4a85a9de19ca538c6410c8a14c2537c303041d298e7be82b3216d1e463c88cba928346d44a08f189353026c0cf9643033523fe4d49154919f233c29848cb91fe455a2bdc4590af503ae46580ea947b070c7e34941a33645843dc91a69247248c4a04497a3da125c7de441f89ca13ac20f4a2d836640c2146c651051a18f2491c92320020c647f94a1bad36377a465c0f9119527be0d581ad1e55214e7ef81b71dd91b26364885293c30c743c949a3a35e268c0778fbc935703bc4d549ad935a411c7ba81d321b126b64d689e11ec526b60e881cd20e926167c690a9039a417a4c1c985130644aa4d1c9ad235d23a60d481a52041229e0d38f44899313244d1457b8ece15ea438c871114e070c0e08f5a914f3dfc0e6904e83cb229c0f2484fa1d240c40d29146829723a4427814b26ad27860e78fa4938f0ad406a49b3858a0d62455c9bb139e26d44dc88ab139125f682d81d31f1123d64be90e1038241ea470c8e12262415c0e790a091c323844d9866d11ea073c85449b3a216073c84a4991a336264488849b188d6193425449ada10a47048c38fbd1357058c007405b8c5e016a180c301287526164c28f2b034e434a4c2c1a9130926a681e81b11e9526764ce9110934b531c4a449a1809642024cfd0d7204206ac797499d9e3206c4804499b856a3e224ccc62b0c6e128a4cbc62b0c6e12aa181c3032c19257e4af912e82c35a94336816086070c0c1994995a28e47540da8f44932306d478c498f8cf2466a4c6c2ff2c19262eaa193c306b526260d690a49247250418f831b22b1244e46f891309c62b42466c04b119923a642790488e83248c90e423591d21d048ac82352329227644e9146914f4d747ed81a71d9d204e7f481b71ded05f6409817d114e5c947e84987836606d476546778cee19d24c2c1b51dd1260e77d81af214925fe82d9135039e42924bec1c5039241324bdd567110525e680281ad217525de0d88f4092eb3bdc0d790a092e720cc38b4971850e0a6431e496d8c5618e41544969a2aa3d2c0da91e292cf272c2fa89ce894312840604965a03206948674961a2aa478c0d9903c92bf4424336912692af18b49fa49538c525d824a7c953129e3fb24a9d6c5036a06cc767494fa7aa3bea4a6c5fb0bea32da0b0d15521e6069481e415f82c2057a3f7c7ef0fe613945134949ab32557a33bc1dd0ced250e32086a72a4227c24a0d15b23220c74801493d8cda478a14fc29f2c5524de97985fb185522c6458842a9247110c21e91f8923b5c7c33941fd83fa3f847f283191fcd245e48e891720320c748b6491992323fa248ec91706360c647fc491b92360b7c29885fb1641246e5bf85fb1701246688e831d21f9245e8b3900f063e46e248ac04f009a)) (q (ReplayFast.packedGroup 6 0xccc5168abf02460d7c19e965909ae153c251889d0c7e2c4c50d81dd229918fe0679449107a1f0c31f80352bd118fe6058bf3185a4e6c60943338d1e018c2ec8333150d176635c866d0bb11806303871908ae199c9d784a309ae52bca4982a28bb31ae44a495e1067a245c50685fb140d0cce06789cd13e618045054005800a0fbc088897b0bb20ccc0cc81972a7600cc28c82e3169e16b4a6897370c9a1a3c34a87112e220bda199d6a12cea0b744bd84df20d206041228ab506660e3431f89a50c27184c407880b0f3e48bc32d8a7d13d24ecc507465b96c20d9c52f463f802e1e9c29645d9800a25ec613864f0d1e1a4c34a859727be239c46d4005878600120c0c34d2aee3f343b3400587ae0ee44bd80050f1a165c4d48767069a1a4c350851b02b6253c613960d03360e340508497115500161e383b912f6137cb3588e70b5a12ec0c096a1103618fc326876728020d344a78005071a176400e8a7d144a27a4a328a0e8bb317ac6a48948871b23844e641818b5a12ec47383c70772137c613864f098e1a3c34a838d2aee048c0c3835f04220cf4151955902161d6c27b87cb0486087c2ec89610cb619dc0fe893703022cac69b465b819e53a4b7192f3006a343a2ecca3d1292206453e89f71512286c541865b0bb12066ae9801d107e19042bb881914ed28f606789f314f22944a748a870cc615942ec48d191a21ae2516d4e101425a744a7497b88de11d427d481b871a02a440d48eb80c626dc1dd83bf13ed239e26085ac91b741a405497050246099a468d47d113b22743368a2c8f9716b426084f709f20e340458123030d007600e95d28eb7042ca57471981064d1a1bfc37f0ed9182e1118358895b17f425645b7a8fa0afc13b897b1df50afe7a38277057d13360e384cd2362346a266c52b0b5e2b4215fd1b1221d0af631f860712ce25fc06794e90b6e5124305875b107e20f43b48719019213343e58253057a0afc13b88db11a23bfa46dc0cf0bde175469a94451e7d1f2e29896e9065d1c660679449107a1f2c3148337246610542f78d3516c6343a35cc8d122a9182e5cf8bb106462f3a2dbd4e9019e33146b983231a3914b63268437881e12aa0efca3d2265071e0e38f1704f2457a0e3c27704e63c2a02cc2cd0ff2239c02c408f85be2ed202fc17111b5003e34c835e800b005c07582ff0d660c441dc818909f6164c25d888f0d460d54305822b000a286c0079727011e017c38c89ae811f2f7c5da8ba317b20c8c5e9405f919a2df4159959b02da058c82c400f9f26462c8319101038e2dc2002c0170c1613ec25784df011e210437d800f08a60012007c08f10821bec00b860b09f612bc26f8413000b001416685b0800b14b4002803d006e1ae479b85d51e79001604788410df600143fc85b0800b023c420873b0df608ac46680eb0566077c007911103aa001402f400f82de003a0efc5b703be2df2159c8eb056610da5becf9d0566464a296c08f10821bec41f85770ed214b42db8f93038e418a296c52d0ff31fe42b2855f17711fe65d98563175114b659f87f929d2033ca2285652d4e33c2047c75b2639005e3d394d0801f08ac075875b263a51b442086fb0b62003c22480171f424c92007d1b5231a3f1484781c7001d005e2249323264a1dfc7cc8017011e14b47914b718cea2c4a002c44902ca0014991911b0efe005a5b6d6e329d1243e48781b522992daeb5689ec96d3262438d898296cf0dc422a4b5f86e20fba5abc9b7078227b2300c6b705f618025a7c453089a0fea40dc81b0c7911e619a95010d4211e42ce4b4586ee0dd40454b3ba3e247b42d791348d9f1adc96c86ce8517165c4b3863305165312599d5772882253a595d05b228214cc8a6423f8dae08fa57ec55f27612a7e32b87c8849f1594127460b8c16535251ec1c9098647b250dcd3f19f2158c2af8d1e93370dfc6b5497fa3b644ac2d791d492cf259c8a9497b8b5e3d124b3d21b0b5e4882145c28b12ad243e7a3944121d923d64e489cf0bde272a473c1c9133644d2470c0cf1416279454388c514411fce3f98a329197232c7f78efd0356429a3b6ccc509c233b22fec76d077e17f2460c8c111c20ac415a8eb291c32ccc75b48c1918206ac47082b1056a3db2470cf73056642ca460c8c11ffe0acc7a848cb91963f740d38ed0919706c40d28eea918b0efca85924b289122662858898886f2cac22184371f7503e607c897e839323140e481c71f51231683b81cb1ecd03e607c81c90382437207cd049038a41da079c0f3222203d477d40f381f203cc78c489b8dda592a402c05100ae1352110c22100651e960cd81ea8edb2ae41de8a9a8e1f48bc92f4627a7921f7a2b0c0290ac117f61e08b908b332b242708ad4897b198440244ad99222c4c1dd8bdc855b00041fe870f1c4e3a8c6d08e0f055a37da212c42500650dfe1bf8a1b09ca325a24bd153211a071c7e140b987c602e222eca3d1c1d0dfe2738a1a85b310a4413420188560b8464d41e384021db444d40b98dc602e20b0c5e5129103862899260817302e4315869107ca058409983b307520f7c1e780e082c30f3c1f280b907660ea40cf81e305b223142e0860719160dfc48481612ac223d216cc5c10c0e19d475641e38b82181c6b48d7c817302e41f283df079e1b7437083b507660ea4070d2510a26) (ReplayFast.packedGroup 6 0x45a23cc00107fa22ea22bd1211fda0c7487f422f92da08bc15144218d3e4ee419d43f783fa16bc48b42bf857e0fda20cc08700fe140a142cec7050a3c0a1fdcc630ac6315a1fbcc990aca32aa1fac3f50aca157c60a43f59806158c606439791be16621c6c00107fa265a19bc95712a604cca0d883486670974aa942b9a35a474c7a190e7205e0ccc8df41ff857244cc15c90a303a23e1a04ac09503a207fa199c117289e08a2189c04b00923d92171c1cb03a242920a5c1c102950b1e7d590df039a41e20e7d1f32116073c87741c5858e071430a42c7a1be072c7bd41c1838223bc82542bf8ac6157c65141c1838a070483c42bd838607047ae42b98572436c0e18fa6857307140e58f76815f23247a94005800a1a442bc40479dfa231c75d4005800a011c020842b05c222dcb3e8d0307860162023c005008d016635385fb0cae2d8463e883f06ca1fc4a8483ee808f011c21582e118b634f445b8cef1686215402c80ae808f10ac1708c27098e1a9462d8d3d116e33bcb3e8d030ffe301c36b865716c217ec17d883f107a011c36793391a0a173c9df8319293e2eb2145c37105fe578cb0641c9839225f4b95420386e2080c033426986e25da4033419989020fba02cc6570f5d001602c800515f648840c0c1990aca157c52f400580b200141458f490572259c8f0920322a648840da818104d10ae64b3845325ea103a145c05912ce47840029559111a0914901922104d340ec291819984d2294a088c111033109a62b18a4882c3042c0b0966e83bf131c03c41c7838e45bc3c79198803b00747df4199857225c40b0d3d7297d052e85381cf20b9016600285a8803b3ef42d78f88801f0ef49474005800a016492e8b69000a497402c85a7003a25fc00783e928fa0dc4a9887cb0b6e196c0a5883d09ce1f740ef827322f5003e4bf925d0b4e05846b3898d08f218b4af182ff255a003c2ce41618f9616dc32d8657107e20f441d87f10fba49240ef814b1a660b741f783b90e7213f43de8a1c829728d451489fb062628ba00ed25d09be25ec27d87670b3a166c25d84c10986049c34986a10d32579c0a583d52c6e00720a5d60d071a058430982dd07de0ee40a588aa832f13e427b8b4480ef12743d04059800a4974613864f098e1a3c349859d0c7618cc23d847507ea25eca81833d07ee181c35c80591312260c0a3807f2d6d016602c894914a229e42108a3280b31fbc3f94005800a016403b826912ce0f542ca828b0332065c905953b0b5a4a5c0198333129d0a2e13483e912ce165483482be84d35a84b60894e80ef01640028c270c9e1a4c34a96c107d20f541458077129e1654134897f1676026c83485ad15e212b4468871908ae1282134c5952d82253c0859293184e1a5403b83d507d21a3c2638abf0b5a2bc4134405980b2065c0cc8041057a00141f483d5241654eca98857300660b8c2d682c712fe0ccc1a684cd0c02279c59f95ab13a90ccea7094410c9a1ba42518635072d0b1e0cb819907aa54ec01982e30b5a14642b98b4f09760fecb9384f91689016615e800500b20fa41b8947d12ce16544bf95310f9616dc32d8a71107e20f499c87dd03be133413994412e6e193425186a500c60ff42e887bc83bf276c4f380e30a61016615e800512f6077c2cb83e907aa1a4c372862923ea25ec2cb851b14e6066c050887d00b20b1a0efc3712cd629cc00ec36507d20f5426f85ad11ce0e3425d8a7103be5514372868f0d4a018c0b0801d066627a454487cb141e106453e4333877e31f44e741618bd605820efc5ad00b20b1c0ef88aa858f26dc0e49450803b472400e87ca857b0014613864f0d261a541f483d5051601dc2ca82bd167616b457888ea857b00141f4864f184e1a4c145869500ee16541ea868f098e16b44738af109765c14134c37706ea01e4419810b058e3522122d153036640ea002c00506660af41f79663069a0914020920b16665ab459d87a7090227b4b3994012a7e0f0447a86b8848b001419982bd07de091419b8268869b1934b8d433792fe598c4ca8ab5023a259c2ca81890b5a41a45168173033618fc1a695772cd223640149737010e0c442a791d1121e59cc3c485af066e1ae2134c00506660af41f7824505ba2cec4b385ad20d219ac3238a710db25cdc37284110c5e1e7c53e8a5504d2108451b47cb944a27a41cd8a0e8f3f195c32d883f0fe24b344a4801a8db31a3c36c88da8c8f273451083bf150d09163d384812ce609122dbcb1f14410d063479632848b1ae4a009663167641a4b30840f069a23641228ab5068226dc0e4945103fa0cde46e805f12150af61e382bc857f0afc31f9736857b0f0c15e42bf92fe0624a2085b7167e243a15ec9670b5a0f5c2c9859520d20afc51682bd0c7e5cdc372944116660cdc4b4888f2c0918fe35995771666253ca388083242d0af64b385ad077225fc2ec8fcd1ace191c17f888f28821ad415e45d9963e2cb41d08be4857f51f41dc89670b2a25fc2ec97372882180431f82df0ff20afa31fc9d50a6227a45e289e68c0316dc4f245d992ce1a3c35986d9071a55dc40d85d90cce181a199c00512ce165461384c70d2a0ccc1f793df05da2cecabb86950d1e23aca0e8abe8667131c613864f12ce0f5c2d68af10786259c2d6947d077255dc34a868f12fe062483486010d72))) (q (q (ReplayFast.packedGroup 6 0x16bc59d82e31f1100e6b52885500722cea00ec19f0f3e5a9411b81eb003a02fc2608160803b01acaa1801c80d7115c427406592ea2c742d584af033e262446f85a30db6085c24f88ef08fa11ac032806b0a7214f429d853f27f257943a19669104e23340af86a305ee181c0f986c90c2a238c1618ff7280501ae235847d131223bc24f86df11be2c7407f806b07de0424aa093d70052007c94e96771fee181c30a843f0476070405e854b2cd223844a181ff0d964ba406740bd830e07ac4a182f1084659a2035c98911de1b6c36f8b1d07ae01ac2a2854b110657da035c473163a0c2c03584d700ae150c21484db0c0e0b0c01980cf0ada176464495de80d71b1436480ff11be12bc265866710622334350835f2a863fdc30382c30c2a238ca0140658b56067c4ba89890b4611ac36d8217163a04cc05d80bd15e2019429d853f27f24ac4216882700d6266c1eb882a80cb16ac0cf89751312168c2358af1017604cc24f84730db6085c58e849107de019417986671336014c2a2865e8923127c23983d7061612444be85452bed124605d846b0922135c12f8057006525f636288312cb21a8419e835e92eb16ac93e8a730f2605140a39467076a00bc013808700fe03042358975184e25dc55f947092eb1e4c09989a4928719d406786c716262a6c55485d7157120c6265964088af03e422b89750b5e215233bc14514ae00bc01382668587185433b82c2803b067c00e883112f91b4635b95130da1237e4a188de8aab49f4abb9467028e021c2aa42678d8a099a55ac26127ad08b61168ab4957f4a4c2ab4ab582c60a0a53acb5b05be2f02539c6930d321a74b7a4a3dae62129a516ca2d035e06dc7ea4a2d9d8a06b4770485390a606b40d78ed29347268c0da81a91da9268e76b81af20811e4e0a3814500fe582a00ec9a3003a1e4a4f9d03b036e3d224d5c3df07d6253a00ed47d003a16bc8449189135647123aac10b0ea925f64be90c893c346ec86481af1e4526de1ec8821879e260a2aac5130aa6155436088209287250c0d9922693531a842ab49a58db65dba4cdc6c5052905a60b881692035235646a8ef521f609d49644995a8ce16da212c805084a13522e1c55300ae170a46dc4fb11b6193423686e491af3cac46b90d293274854818852323f9261e81e92230a4648124bed0491ef242fc4d590b492ef1a3c613493ba26a069c79949399e8e069c8a6456d85c2341a030c42b05c224e449d856c8073213c53a801d056a00e42d79037034a43b201cd1411fda453403080392d6925d681b91c522fe278484449199a5641c23c9cf892206416c89089ab2221115e82d845722421e4c7f64911813657943d0443f887e25d490c844323f5079e0f3911c91c3013c02488e11f6a3e3c7d789931f75222e488909483cf079c48c888b185d10fe222843e91174514365914a81ff03fc4458976919323248944965a2522594868491d923a23624afd023035a436a161cb03058606b44af4977a23e05a40b68fea887f10fc223920092eb110422491fe92e3449486681a5202d25b68688f290356406a464d74721a1204e4648987102525a63ca8e1892cb069c79449439faa06a47f2491d873a0e8448e4937a13216bc868491d965217642728b249217153c2ab48eba19e40640d58f26850b0a1413a90aa9193406447588c891df23bc4854911835a3f8a487c90f12ea06a40da8ee4921f3c9c86781a711910c761fb831c9217259446448f584be16fa1bfc37f133523be47781a903663f62477d0a1035a3fa2475c1b11e4d18563148614848b09148f048e98bea17ec5e644a5894a10aa473c1332d6d238602780491f3515b6222856c91bf431480681a5222d23767a781a51ee105560a3814528ce055246cc8d917f5236e2268502863b406c18e916e91b324445fe40658212019424848d783564072468d0031e2606ac85c48c9a28e1b8c89346b98d724d3a15fc2bf01622cfa463c64309ce22ea387c4e50b6a1f843ef92ff0e1d22ee48e85b4903b4f2440e46658cca0d9a45bd6a125ed217627286bf262e217441d8cff25fe4cfa455c6e323ad229e2728be2911b40dc8a681b11e8d146eabb81450a3649820f0c1e12b3521f623288ac86fb0ef444d837c906b1b8c8784833aa1a206e405922f16c120663ee83f0811f34740478b4a8fff4f2497547f7a69220f23f9c1b323b91fa62b2850b282a5c24a9c47cb876a1e323e0cb610b0b20fc41d858510811ef632087e88f5f0314a1980c68f4f444485f81a71e311e7e89096d120251e3e809912103623c8a39cd6ab035206d476f46d9aaee253a110c6c31a9257842138220815719a405546238a2e13f201fc463007e0e7c31146b98fb2210464646a58c8a0b7c129827e8cf717ec4a143e78d6e0f9a311c67b0c45196e35b85d68c471a1c34086890c45191e21582e11759188e31185868c7f3d243718f2c8c6b17ec9d946238dae188a319c65d0ef918b64bb91408c5318a40d481ad1fe118a67ef81b32151185686b88e9225d184e8a388a721d10cae1958e228c03573c70c45b783ca1b8c0be45a7846e235a2ccc3af184d15e6a2b800fa496003a2b9c5a12d11146697b86e309fb1f043fb8efd03663b42266d0cd202e06ac792449d9e3e40340d590c483835624215414b8296070489b447b903e099a08bc03927d2) (ReplayFast.packedGroup 6 0x16940ae843f120a25045e589a1013e028458780f5057e071c9d440a18bb2511c8ed409f9a7a215425283bf0f9d023e2c68611069a41a42068561040e25045e580772a8a0d04372407f923a06dc8184077895a023c4c9866d130d01962c693f307ca077a027c01d0b1a16548348003263214b4b2b4035ac8216b2015cb3f07ea0e84142892280230f94001c039003a027c2d284750056163403b899d129e0ed40018a8d069a1b8436e83cf26be00443358667095a19b430388fe80230044050819b005a013c050819b0246039431e4011951a41a426b80110b8a1704aaa87512c0a00d2008c99d20d25c14054863d005a048ca5d826d02be0abc16880650e0a178c48288ff2a0e19b400881c1288e0c4a001c01d0056163401c8077129e0ed404f85a52cd6130425d862d079e000c2e2838d009f55543a8840b006b083447e4003929e41a44ce86dd0dc203ac23a9705015218f4a5d802d024609b41688065000613dc21b4003920a0abc0af878f009e08dc2bd807f11fe10f400193a10efe182c1b6959b038200d455b407f8bba181a03bc01d00561634834809f00ee485cb5094410106193420787d280ef007404f802b0e2e00842c685a5076a01862ac8004805700e42db801d013e00e401584c10216018403b966e80c30ed44c486df0b42239a015c01d013e169401c8061005611d4371859d0d421a6407f80c700fe049c45f40ff88ea1b8c2ce86fd275a1b7437085a509461a6435088bf2c7a57e2015c7a308ea237c4c486df0b42570406280c7005600a4013809d010601fc2ed860702b610bc30a82c32cd2250c0e085d906650186137801d013e11d42d28039076a2c74099864f15e20fbc46f925d1312021c47785590d9208dcae085890db603fcafb962d00c2135c14f95df2d6e57fc7fb96290066020438c95c3084e10fc38982c3259101862ac80ff010e237c13784cb0cce2334303823700c2185433680cf2592047c36389a71206175c476411383fa237c18e83f703520c64856409f803a00e404f90690b2a1634089894f079e1b849af812109f612ac229840e811f023c37b8746824312a4546837f00fa0efc0904113803a027c2c685950b5a00e438b8123022635a408596a1076a236a089c09b20d2044c1da86e1242e03142518083081d044e38b81230252044c04d90690a26079c90b80c505c7020ca38973683cf529c364852f0c9e25dc0d284a30942579438c843f02be0d7c19e8ff7046a0a0c48c81e703fa23620d2d5eb1215027e00e85ad007216dc04f925d09f6069204fc5130dc60ed4070809e834b0fbc92e88ef07720dfc46c807d1162512441d924927d604861cb8854810f021c44581a903663f4a043d1092006069485c4061888e111421c4039aaee567c93e801d00720f3c37193ad028a295c013812105c500e61f3832724fa00741f78983028a051ca338a570b121b6c017802d010e021403f815d0ece10344878423040e1e24b6f80390e820f1c0168207042e1114013802f0772037ca82865f0e2616b416684af10e2018433689850b5e10ac17087831935108e0a3808500f10b8e171859c87cf00741a8c5a10a350cce0ee88a8864f007415e82f0862f170423a945a85e31e4c1da925d028a56140a342e388ea099c2d642bd823a1c5a0c3c187157508ae0869620842f259419381b503523b9a0fac22503e71b141af41aba00e42f40d58f16830f063c57b40d5820e201a00ec01d0b5102f649e91d480931b2c067401d803a0124051d5e50be101961999542809300741f583d907da4c649f983e5033e16ac25780bd00ca0d1c2a2854d0a9617cc07481010c0603540c380490c2250fa024c19f24fa028c0b0860f131608d40f9885311a213348ef8f2f23b23e8c0b484450092271a0f9c1c10cea1e4446784e7016222920c3c95312ae135a06ad27d02c2220c30184af08d6209c4d884d70c1e1b6c4a986a301460d449e189150456241406a81c10bee2adc46781c70ace5ae49624161945a127206ac22b10a6127446891df1e5e47647d181691182111406a40a3895a061a032c01d26320fb41ec83eb0146595c05e85ab27e6067c2d1800b08261844239943f0d8a019414a40a3817a16ac05184bb0d8a26a41ae40a38c9a0f940b086c12612199cb8382d900d64a740fa80a30b7d058623c864d27e605840808317066e03920c3c5d909990586b94846b0d8a4fbc14a411f91a64e8205ec5ab27e62c74083834703d201c405e945d0182193c5f88029004e02742ed899a817b041c1a385ab07ca193423580bd0dca1a3c349855709761be205ec5ab020e0d1c58e8217093e0b6405e86a12c7102f62d58473020e07a4038834727e659042a484cb052a2c5c133406b885222ba00ec19f003a16dcaae806a8133139c204406b833e00742db927d00d60f3c33b406b833e00742db8a7324fa16ac4c186db132a05142d1811f2c8212ec9e6929480cb0264133406190e203ac2ec88d509e60af449b40398f2a23f200ec5ab033e2c7400e83e907be0f54aae89890b461b6c10b82d9007207ac303861505862db458240398a96220c0bb401d963a067c4ba8065079e0f8c1da86e3003a14fc05c81eb019e2b8c5548b1315720f9c57a401d833e1e7cb528237163a16ac29780ff003a152c2d5803909820cac0b04039909e1b2401c81ff00c2)) (q (ReplayFast.packedGroup 6 0x1240bd936f02be04cc20586e300920f342e283eb08f2020c00e820d027e5584b89408382661b8c02483d907d61a5c34f93dd06b501260af840b009204cc1e8811300d2034c3718001007a0bac041808901aa558472f8e7d1d5239bc6d08e9b1c1e15c427a870d0451022631c925326f1020e00085c106ca0cb409088fb023e04a429896eb02ee38ec6d085cb036a1b3c4f3404982be102c37181330b8a01243a9817f2be2578c041808907a6082447d80d50ae2056a024c00107fa17040b4804901f605b400e8e612a920924188939f08f24d0c73e8c890f2232c2024ce271c2e3884484804882d30cb4090816901f70004ab08e5f1d463aa4ad9857102de219407d41778b8214c4b71890d16dd048631c862b054a00041fe812082db45449a082e682d30dc400e4161898616b20afc6e302661704303815f02171a7c2e2810b0419057e31c869f0c560cec152801d2ac2397c73e8e3b28e609cc4e941538b822adc0a9410b821658320add561055903fe34b86310d3a18e434f862b0d225544152882b0f46020407f83d506c5054e2e08c5e828f39ec0a2c0011d5e367c3dc8e38827f27ec5058a052ab6139c751412984e609dc6c4412782ce05b46e74123866a49f46f441219c2235ec9a28530823f00046c88e2f0f5239f2089c0131c2a03d46c3410b8b8a526207fc34505ad03a6074873f1c4103aeaf9874281d305c40b78e16809b01340258de481cb1804ae78df9035a371a06ac79512d2361c0d78df8817b01d403785048153048c38b40a7804201c40a040a1ad722e1a04fd2b300ce0d643619518813b17544ae4095ad720fea047c37100cd021e03a8073256901fe1d9801c80fb4ab41ad404f8d8a5a342a292b280735d0c2d1402b8c0e1c64308856f08b6209a00ec0030056013c2e285c10d3e18e400e8395071e04fc03f820d2c62485cb508083010218341ea89111c52129414d8c890072389a027c003009e0074a29404f800600ac02795252c61013e015809b00fe485c037807d0b1a0a8436d92f5009e16a203ec003075200ac03f94412aee485c38c864d12225a84b3186e512c21a3c03e854f25ae17940e0897f28fa227406794e92dd20e84979407d8fa601f4251407faa4a000a03ec5950b5500e60d990350b5e40e2015c0390d3e00ac001863925f100e6015800328a60f940158003007249bc00e927302fa0e4434a869b061e4e8c9d3819880ef1ce4b544065ab62361c70c81b71b8d013e095865e80875554711402b800600ac2c693550db618842d440398786000a015c01d0056000c1ec924527e6000c1f583d9263254ec929881f006a18bc31d80a70be605d43a681230a8a12a43e68e75006500d61ac953f044900ae36c801d8752000a008c18f1575000e00e8003005649f4008822b07ae0fa401a946700721e4c10b925d028e12043b3890f008626cc0f54043859a013c42a4039806a00ac00e82f100060bd4176802b002208ac01a946707d20f5c93e8217028a295c017802701be07ac13382cc806b55dc015c00307da00740018011006a010c4c4802b0b425ac2015c01d0006004401a804313120bb4148828705320f5c1f4925d026600e4477806500fa23641bf802b073a17f42de406591be00d473b85a5062e156430386150382250c08983f503fd010e001801d002200d42c687172cc604a409183e907ae4904613403582fa16344a7401187c6000e001806501aa5574008402b80fa2364015839d12e10046021800306ee0dd401a8065003a00443d1807707be021c477925d018e579438c8615047219b406785d90ada25c403f8095126d01de085966f00ee13dca1a407f91ba3e0203bc3d1091e591a008c04300060ddc01a8065003a0f7c4c4808724ba2c7436f86db0266162c0bb81eb10aa01dc30a803911de0e5c33685a515e212b4008855912be25c201cc10b00721304b5b407790aa26242c5925d2c12123447783970b4a2bc416688c912be12b42738acd155e0ef454a404387aa000a01ac00307aa0f7c0328717024600842b0801d0b261654834837506ee00d41058043242e0b8ca2040438b1a2c7438b8123025200842c9859520d2309c32796590d1e50841b1897300ee00142ab85a5034a1c14251896100fe010ca3e8b3b113a12b2021c42b05c2326c3238cc918b6341c0218d0280ff1f9c4bf8d0b1a0610acb3e80591a0d01dea1b86050bc900d608592930eb62d1422c84f700690196001955d07be0fac4d5937902f9013e2d283968073126c27d402b92260eec3fa4011819e511c2b64003803a000c9f9804f00224974015810728ba03043278029013a082c152402b8006007401c804f00224c6492e965701464fcc0b0806500ee29bc01582b9122e23ac4bc852b10a61b2c590402b82c201fc047809f10a6247436585a5005610aa04fc8d10cda267a047c96d035619b4429407f819e17644b686cb133d01de9f9807880cb000c98c93f30c21013e00e804f000658c40088107068e026c2c69069184e1a3c1ec847a809f158400e858d20d2000c98c93f30072013c032820700220d34206861101460f64047874d068e054c2a585a501d2238421f8235120a25045e58077055e027c587807f0179027e2ec93a102d246ea047c58d069a4c64834840d01464fcc3088561040e08d404781012a6a58ec3a581e9055e) (q (ReplayFast.packedGroup 6 0x43540d981b51fba3bacaf18b1d03c50a6622294d6852311140b887008487116c121428d87463da207ec25305be03f2143c18f0ee21d14341868b0fb259fc312861d07090a160c7956a8397569463c403d83960ad401e4283a67a2c1a136c26d085509e62fa85ed190909b6170823084cf11642be424d80a61bc2118cd0b04622b72124c44b075908d600e878c8463341c11a8bad078208c42158b4305be53cc6814231846259e211ac23118b60ea411896ad18b508c668382311a0617ec2154231885608c460383b31a16341c56e83bf263e20f435b82ff2cfa0cbc681423195ba342c2158d07077e4c7c41d924927d62932115cc270a6108a63568cba8443352402b8220840f2b0c6538a2b03ba32b46548657195654e464c42038a1620720ffd22d29d107f612a82fb073620420f3c6b72892077ea3c92d083a3158cad5409f809201f4af18371013d071e03381ef013d071635f92e70a1a4a32044c08914c21aec54441c183825b8c5ea85fb17ad07065e888e9179d046ead28a25015e31e2019c0330b86046c18541ad8bd62b4c69686748357095c9f241a5a14e43540da81b31dd63f74af995e303c506660c6884a80230634008404f831a063c55840018002013a01cc00100710616000875482f70004b8e4111800204420bbc001051905be00095f882db0004264416980021c420afc00110ed057600082c882b700041a141538002133a096c00102590536000865e828f0004970414580025bd209fc0012d1904ce00096528253000425c412780020b02092c0012bcd048e000833e824300042a3411f8002049208bc00129cd0456000879682270004a5f410d80024ae2085c0010c7903fe0c6954681f706342c140edabc607d2075c3c72e1503a641283f081cb11840a684e30f561ed425a40d58dce48b435f8a5a81a70d945c7403f831e00fa068c3bf07822e4a05fc1c3096902be0c68846814b02bc7f7409d8caa260204dc0a517b102365ef83bb1925022e51183bd13e9022635b9690810f1adc35f8aec8107020c0e290a703a23e2a041c1c5226d01f61b8898c80db0eac1804069800257da032c00128d1017e331837c80930ec4101404389da107a00ac0150e1100f607680d0802b186c30c401382ca10ea004c2d30929000600080a3002500060048ea50026000401e840b1d5a0124acf95e3062200546f9804b00be0fac7354013802601c403a857d00d9004e0048e230026019400083fd0ab257949fc852f00fa020c04584591332170400493f925e23ab40e08eab1d3e0004034804307b6101c2708483147e03ac6ce4083800200249788ead088600f40ae817f030a05e46ed8e6b1be6045411d828280d3002403480431d5501a600080831469010eaf280091c46010caf8806880fb002403293f925e2054c756406580020ff40048065132e170403e81c12aea388c7528eab02a6157c29196b91bb6552403495e3017e297a034c00900fe2bfa032c07d00d20192041c40714f501a600485c100fa0704aba8ea51d5601a400086970d3a020c2af85232d72101c6ed97451a6d020e0a9807d88160024756406d87c2021c02b805500a600242e08ead1c923a5c3b7809c80cb17043c88cb92dc632fa021c009065652bc02140498b82181c00480011d4a3ab46ed852302a50026024800907d64c42024c00900e201d42be8133001201b4037801f0f420194024406d810e015c02986970d3a17045ba85752a9a258c4ad895d0bde3aba032c00900fe0354026c58d26a901261f0808700ae014c2e0886110f621ac43685ef054d0026024813327720134004869f02460fa4024404d87c60126099804d0d2e1a7c1f583d900fa1b8c02680490266002420583cd028d0136371813301120f44089806d0816002402485c501060cb4104820d255a03a411383112bc60134032408980da102c00480492b5e0b9c71386e31cfa03ec0b681b52a923682036c00900921a5c34e85590ea6113caf1855a80cb000401e8eaf1cda230c753400980120fb4004804900ca04cc036840b0216020e47d8145023d01b6099869f0b8a58c41f5960d041a38a4205829b1cbe39f471d8ddd1c1e09cc0d6808c80cb0f94004c0490012020c036808900ca04cc9dc8421027d01b600083fd0d2e18c431b869d0b824f9c036824d2b5e11e4228842b05c23414100855109a64b3c677841b1991020e00485c528ea0224205869f067600041fe85c10266598c1e880e52e920fa47148a071412283442885ef010502261f180098c7218ac20586e301120aa403281130216048447d811f025214c40bb8129000238ec6ee8da128e608c4004816710f21014a58408d8a6217044e989e713c617bca3940898dc6023420580890d3e1b8cb068e2900920a6c75740898dc60224046c13302150226371840b009218e434f862b054a048419d87a30026022407295611cfa3774707845d28e64afa044c2d5013603fa041ce7d1c4e39bc71d8ddd1c1e004c0938233022d01260248083021a0d1c04640838112020c024869f02664ee409183e900910226041840b009202240698133277210841e8813f87d238a4ab089d31cfa38ec13c8da081a70124041840b026610849dc808900020ff42e088e507d238a46f48a0d140e28246458d7b0bde56ca044c69f0b8a007403294750675020e1f1804982be) (ReplayFast.packedGroup 6 0x274404c89ed0cc6273c35b86e7107e4ce403989c9137254944da8635139902664e889cf0d6e01cc4dc8099136a273498b883f267218d44e4409985da026412e926d163a4cea04cc2ed13a209b44e6866913961af4329866b137e1b9c42086fb09ca16d40ec86530cd2272c4e689d10d7a1b9c41e87dd00e626e41da83c7139e0fbc35580d280eb1b1422a407393a2273432b89cf076609b403e812f00e627145aa883d0f86270435496b916a101ce4e789cd13a249ac5dd89bd03a2270a005c00b015500ce005803280e3002c0cb406180160182002c00b000901be005816880af002c28f405580160532029c00b0b3d0146005879a809b002c2f040478016177a011c00b0b7d00868f985af23dd007e32280fc8017008400f805100ae011c00584d5124e0a6c136401f80a2015c023800b09aa007c49880470016026200fc02300e201bc0398075113e228c9c1884104da1bec00f855d1699007e005804700ae014402984e5056a0a32005c071038a01bc0f48021008e007c00585a90dc616342d080a7018205f2010c04d004601c4037807300ea2284451802111120f0c15f40218d6e008c0e2807100420d2c44285d7110e050403e404d838a01c403a807f0afa0932023c07100de07a405e864d009a01bc03a850308d60714010801f022213042d2819d014e011c02a817703c9044605e864d009a0f740118021003e093444f80b90f1a0444372404d80e201bc010801f017a07a402685a10223067402a404d804601bc03a81111126227c0388073114607141368367107a1f0c026920b110e009444841118046224c44f807100e601bc03a88a3038a0d9c41d92ff017a1934281846b03d2008400f819b1112015414288952e2a497493084c102ee0b8a026c021009a007c2a0404d854e013202ac1c5003e575c170404d814e0f3c023c1c502fa262424d95c0804701c403781e900a2014c0118047001601341eb81ea808f008c15c804700de0154028807300ea140c26084b7017a04440a381c9276a0bda011c2b9008e01c4037807300ea06c4ae09435156a194401181850a05008e03a807100de01cc0d8943505720e9cae086512cce011c010800b05420eac01141b1857201c403781e900a2014c0d8800b009a0f0c0f5404d809a011a0d8c07100de07a4023802100a2014c05e81c903d64d542c681b124d6050a0e4c0bd00de01d42818047096e130415c8071038a07a401081c905821264085838703990b060e489b703890726037804700e207a401093550b1a072215cc071038a01bc0f4805100a6008400f819b03d60f3c15c80c103990ae6010801f033601c403781e900a2014c0f583cf008e07140388075003a0f5493585a9014e15f415c960c839b05040be4185898206120e4c14103630714010801f03ca066c0e2805100a607944a783890391011e0d8880500e201bc028805303d2078c05382eb2cba011a0d8c06f00ea140c03881c503d2015c02982e70aa606c40ee895912520b9c02b8021003e01440298fc1051a14cc7dc81cd03a643942a082c085d7014c028849685cf01c403a857c857f1b1415f4231825a58320d8c05700a6450c82e914f06724cd2052c3a50461011e0e28021003e066c0288053008e029427e81b1071254da171c1c50b12029c0f242e1814e16da16dca6321850b5e32b8a8483ff0d9c0ff42d58c823582169c6270b610b2616d931e858749dc37342c180ae014c8f590790a6647ca15fc30726590ae602b80530d3626a20efcb610d6e077a15ac3cb24110266028805709aa24bc496892900a601cc03a892b0c2217ec8489693019a487c90996b90a66026214dc05700a601c403a857d0aa601447e0829b12a2158c49a429bad72157c4b141c580e201bc0f4888110ce212443d81c50042007c0288053056a078c0cd935507121e3414d8874856b07141e1886710f607141dc8881289220ec924884900aa008400f805310ae066c1e389ed079e0f5443a82b510c616a4a1282f903e50ad643d888124ba0a6e42f873510b107160e2829b0042007c02880530f4a212214dc29b1091016632080588553198443e429b80a2014c15381eb053621d2153c07100de07a214dc07100de07a49aa829b109a1914020887b07520164435429b8752007c13093d90c9e1ba4ba641c587d6207a0b3c6591a8902ae328810b04c623d2021c04316420ad41534043986e0ad45f38c3b008620fc14d4043853e3074154842b18760ad45f38c2f05722fd4606850b0eba16ec32b864504de1b5447988f7071623e43f880ab09ca2ffc0b48b8104a61c7c40185eb0bda17fc2338c35287e30541fa83670d7e071440e883d0086059c3e1945e815730bc32b82b517ce0e2c47c86731a5e246c2f680ab18690ae6322846309ce09043d893072e010aa65068aab0dc60aa2055c3c50156490a120c7d7107e09042c042b5955630ec156c29f183a06441df88b518190a7e5068aab181a10ac0ee829f0fbe1c742da8c15019e13942738bff15322fd214fca0d053e30ea154c42b003a0f9429042a7aa4a2f9a14fcaab245e49e414d8be7031650ba14dcaab285a48b45c08247186909e60ee818b073a429c1f290d483831134a6641b5846e08ec338405f873627444dd805f13d9056e08096208137070433a83c1077609e404d41238246056c0a541b3a14e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f942c887df0e7a142c0ee83bb271e50940eb85b5056e075450d82f90192137c61d814905b205e4024837103e900ae69e89f7144a2a244e88a552d721aa4535802b0a1656f43e187dd0fbe1494061937d07fa2a0c26f972904021f4a017c5a100624944076402b8faa1e1c4e8883914d5002e00580e280430604136400b876a549458d800b01b200bc3628b67004200745ab83b52a4a16940cf86c516ce007458d803300a250fc98496df043e00aa028c607129243847d681c322720fac02840339636193c0ae803280430ed458d800b01b200bc362847716ce0554a92878d033e181c010807107d60fa45888ae916ae026c3144021aa4a0ed43c6819f08ee1b145b3826d08d62c6c32780510106052c1f78021163a055c1798057147901461da931927e60fb40288294805f0ed42ac826d01b2002ca928b1b01da067c2d4802f0d1e1a6435a86c3262e210437d81130042076498c93f307da16cc2da860f0ff2137c1e08b1080430ed4327802082270fac091402f876a03b42d49525033e1564136802f00e20ddc1f58967030a052a017c3b501da16a4a92819f0ab209b458d864f005e0086041814b07de2c74af18133119613145ab8021226d00be2ac826d08d62c6c327931927e6044c2f9815f2a5200bca384113852a073c33387f902f60f0416340ed8b425cdc92e80610d1e1a541f5874d06b9036600583b504da549402f80790ab2021c16680d90b5249ac00e40d980be1e340cf91f321de47741bd81a91566080c558407980be0ed43628b67003a54941da878d033e11dc362805f1636055430386750c2a0fac98c93f307da266c028c07902ea0142005c3b50062002c042c05f2a4a0ed4018819f07b201a42d48559059a43bc8ee81a9229d01a61ea83b500622c6c02a801d05fe05e403e8049039a03b202ac6c5076a5494018819f00aa1b6c1eb83d907aa2c6c327847700d2578c0a2817d05fe05e40fa40698d8a1b6c32785b7061602ec58e849b00d205f42124055876a131c613801d07b21a3c0308155131100c62d0925107b20182005c3b9076a09b4a92864f033e0f541eb81cd0c0e00c42d486c5006611c4005808501b2309c24f847300aa008c2a2817c81b31acc36d801d038a2b1a042d5d310764924aeb84c10226131c128801d00c625240e29391055a079c4ff400b876a54942358b1b12a60a8c005823d027e00744f68949038a0b6a019c46b1636193c58e84d1256e0854151800b094e04fcab74031839a0ed41eb9525033e11ac3278031163a0854936895309f20364af2825f094e134c1f992570eae00ca018c3b507b20f5c0e686072a4a067c13681e32bc600c403486db15b225240e290f480d30d3c2358c2700d2048400584d512a613dca674031876a578c03e835707ae0f6432780610db601a408f816f0a3a021401883f90416597c15242158c9e2c7419b41cd8c9e4a7412f82630cce1b0c1eb83d9076a07346138201054654f403e810d024a5b7c11042018cce11ac58e849b09b20b642d441cd8db60184a1f930908520d4cb6f960908d9071603189490322034c0ef8a68815f02bc0e540e38c9e0ed4102952501c60dc41b28111040208540e281cd1745071632b81c4842b28dc4fd8a1113d628d432b86b1077a5ae436840e381c6193c1da9525040a08544f58a11146a0ef435b931f107a1f7408896b913e228ba10ac3b52a4a038c1008657038a131c4c68039025e081c1b3883d0f8604444348a6d0451081633583c705da308a0e2c111038a11d4578820503ba54e40218c47174204e40e4420595422b2c557865b152907a63bd8c26838b044400e83b50b46067c0e28bef188209e456241c5803a2bec87881d92a720042071ccb5038a32bc23a8af11746038c0e6ca37159a2fdc08881390392010462441c984ae0e7417d880081c70edc5dd898d022232b40978cbd0d5a517c3e3882f01c6331a0e2c57f0082419c624857f146e2fdc00e8acd033e09e20d8c6ad270e14920cecc3127122fda0cdc7f10f62190c2448673015a0b74a114197877e574a0c2c6db02dd05f612f83092dfa0a920bcc373040a019a09fc6c5027d05dea9c883d10320b0a0b9c6d3097905a620393390f624edc9348486828f08545274111994a2b040a38b99194604449e88c3f078e32841df931f107e15dc1d9807d029a084411196f9193d05361b8970b06b21b140b9411199461adc0a38b991942195c51481110dde30fa0a3c1471942328c2fd8c9c828f051c1d9814705fe053461f83bd1942328c35b931f107a3274b1a832e829b30640a3cca3194205340b48c3f0cae1adc0a3416999425494598864505be2c6435b8ca2829b0f045604147945204465f682fb073a555c56040bf8cae119438784e5017e551a069ccff018334040888b4101a603041d98c0482230ed4069ccfd1a02034c6028adb015631641df95d3107649249f58a4a81a7340467f8cfb017b190405e40c1815631644628ada817b17ec35b82ff09622d82055cc191a021bbc5d5866315b60f0467f86b725b620fc99c8c0519f633f431a95251681029e53c8a0b13ca29441478a3280af05e402b40738cc657f202fc09913da09b403989b913a21b4c05389bb05f6017c4da83b5139e1aac35b85790312270444c89c524ba26f439a89cc80bf01cc4dc80a713760bec04c805e814f) (ReplayFast.packedGroup 6 0x3432b801f0dce20fc3f887690091007e020800d07521ad40348af704f61bbc0239525250e2f0441f8b5b0782007a034c3a92d5a010435f86810d06195c1d4952528aa494c538818904a222d40c1841d08ca01a4039808500f2021c1e08bb8810b1af41bc813d07821cba03cd309287e10a49e0871909ee10b2039cad707822e9a034c04115962e841e08bc91169003602083a900d21934052800d1f9a1b9434a93cf00e629445d8801d15c607741e0836880e70ea4034864d0082029400686e50d2a4f3c067807308fa01e42578084801b01cc034864d08fa0ea402080cf00f212bc037800d010b159435486b7010a25bc4b58bbf0cc605dc37340858aca1aa435b86d30a16226445c820305a64f2417c83650f7e209468b852907e204bc09c960d11e10036067807929be02ac006818d15c5003606786b72d2e1b9c41d92ff1762252c4a384af08fa1f242c18cf50a0e19f4006943f1a2a2b8c35b86e710821cec37d81dd0f0a0f040ea94f10b6a075c0b2856901e213c411385f9042608948c7400d819e1adcb4b86e710821cec37d883d0fba20fc2bb8bb11296251c25785eb0d9e1b340b8856915c607743c283c10b6a075c00680f109e24e7468a407980f22b8c57a86b915a901e60ee8079015633340c682a880f31adc2b28c250406336a039c06908fa010401888e480e35cb4a2a4031819e2944533887310de1adc2b285010d52142c018820280d30ea4a6f805b0b46092402080690752168c02d94df0492083493383930a2e4bd420880a7003a27cc8f040698b460ee41ec8069003a2becabb824480d3294453387151465016e1d494df0c9e09842d185990ebe1a54b5993df27f60f5c040968e80b31adc1d49525250e306402c8a7100d217ec00d880f0fba016a02cd52507524a1c60c80690d6e0164416805b93e25ae40554059aa4a0ea49438c1900d217ec3538a7124a60944a2a83c30cae1b4c99c87f12dde1734697847f07fa137c586805b2c620162034ca710d6e2ef45798531078250c416f883f16324ce42fa80690d8603f2034cb59183618d46a540498cae2f04a9383c104a2098453a8b5b27fa0aec38f8d4d19ba08442f585ed29723542023cb61285a1bbc5e04033aee20efc44d402180422e245c98b8b0ac62e445ca9693171900965ca8b8b00422e245bd89ed17220d9c41e87c3004a2e1a010c021172900c69e480e905a5008e35487e8804300845c88b9317160284125402197262e445c580230bea0082011cb8b17262e442978b850bd600860ef8b86801f11f4015800b0cae193c1da9525001e01f493595e30046008401895d30dce0ee435a8b66806309b432b883b10824bfc37d803100663374629877d19ad00ce42e8c6d2812349a018c657017a00c412588a72d7233c2018cc4f19a61df466c40218cae23940448021262e0b0c41e84e50fba29144f88a3e80470dc4024807d0d661b1409f951f021a145401183d70176011a007c3b52a4a193c01888e50066168423787cb24ba018c29b818900d20bec00789ed078e0bb4608821d05a207bc105400f801e01ca034c29f13fe281c2fd81de80672394019804313fe27f43e88a0280672394019806914d228ecb5c824a80d3014451187d114250146285973b00bd00ce472865714a6034c50a8a390d6e1aac5b082fb09ca119441f87b70966105412580150aba0084283829680630ed4a928055003a09b40cf803300a24efc01880d300d22ac454b83bd050d01a60ee818d0e1e43541ce8c4a8063067c136801d027200c402b8bc115ee072463b40518066067c136801d076a0144018805715ee09e463b40578272142c008872921aa3f741dc839d2bc6567c0a58aba80a300cc136819f003a034c02881dd0e1e09e4625405195622b841ce87fa806709b40218b6110764bfc01880d317f203fc551403196c220ec97f883d0f86195cb5c86a92a72092c3f48ace8057002c015803300a234f402b805500620e746008c3b181e1f4460f405780560ed4a92864f00fa49ac303819f015e16ac87a867503660fb41ec8b352846027a019c00b0066014202ac01d0f95014601583b52a4a320c6498c5518ca1f4402a8c7880671b0c005802b00660ed49df805100ab49ac11a4051876a34f41bc802b00a21acc03e809f024a0f5c20c96df033e56942d5894c80a330045568c1f09de2e0a019c00b00560c441ce803186f200743e5819f2b4a0ed486a402b876a2a2452386590c9e2954a9288e509ca1f4453585a108de5cdc0f4925d0b5a29f43ce83fd094612ac0e08d69015211b2005c0e300160ed40178d3d2a4a2c6c327802b006600c43f180511ab248d457c40518c9e2c6ca9283b5005e00ac01980310faa02bcab5941715de021403c4033876a34f40179525015e067c58d8c6501a62ed457381dd077656f43ef85b3143600cc3ed85830a0e04fc00e805521bd00ce36283b5005e034c69e8ae72a4a319458d8bb50776077412b80af0e7a1bb40ea93e50292303c03496368063193c58d9525076a00bc0158d3d0066142c0288031192650e455e40518a162a74a1c8bde80671f741da802f1a7a2c6c3278d590186354c361929d0cce14d4694943f261210a438c96df048610b2018c257076a34f4017864f1636549401580af282a1f6c37693e500622ab4042809e8063095ca0a87db0dda)) (q (ReplayFast.packedGroup 6 0x9c15782cf05960ba4172826f2a861b84039810b04da0d8413a936d09d63d12013c0272db65412009c06907c601bc03483e500d601c402596bb02c6046407c814f0e561c9c38580790122069c39282990c26021403980370f4e03cca65801308fa01748a04085820a0cc4065954301e609bc144829d28fe02dc094913d08fa13fa03cc233046e01cc06587a680d301ac4c195e32b3e0c4403c806f00d20b140e3407987d6260a037c06b029a01e2034c9e100de01a40d7898f239101e60358079130649f41ef835880f3567c0354073a1fe069c78640719db2069c82d406f9db206bc838406b83ca01ac1f288d713de06bc767406b9fb63ba40db88d707ca0792034ced91e323ba479986791e45016e083834680930c1419a404781b6205c38f403d808e19643218049151223945298a7b1ac605cc20387ab0f621ecc072922f0fca205404b931d169a49c40b385670079012647280470092293c1278a7c80934e240248d5a80b3231402f4049901648bc6468a54808f29140238a4700d2284c02489ed077a53ac51f404980b2275c52380470c8611f40248d2f101e202c3fe922f263e0ee41da82ed277e016c004405980d2284c5238059008e190c03589ed0092206c697406b877a0b7c1644069948e1adc02386432a4a275c1d48b6b05be0b5a02dc2112df2290202cc657148d01262f585f5298e2902023c47d0fdd0116326846b0c8a0e6437189b1015a09fc352825113da19ac085403b8076298432b80d5107a1f7452d8a5f0186292201dca610cd200ec41f87f100be195c12394c70c121b0c1118a170bd61144a868207255604544ed803301d6280201dcb6114bd006655681fb1525000e001857f003200345124019800600ec0208abd1926142ca1c8c82800700ec00c8003008a2ab458981a1001e2a4a022c9d1000700ec0018045141e07f44f44045800600ec9818045027206844048b64808b00ec0c88c2903ba0adc02140038032000c0078a8680070de42bf819f03220de401d83b51a7a000c0ee90d5073a0adc61d403b803201bc06b800f1a39006602d806b080e142c01d80490afe0064512889702365af43df401980d6118c00c8261008e01143eb4047a46201aa022c3af0c9e4e1201dc069009201142e480470f7e00ec6528a370a16225a01dc0470f7e1eac03480450b9201240fc85c7007607dc17d801904de1abc23180710a16122c44b841700b2149424280f7063e112443f86ff0e16302405980932cf501c652a818f091602b4038864f27ca09441da82aa808f012400c804724f201cc0d58a54808f0124b6b92790b22329451b93e50c4a0212022c0450c4a011c2c88079194a28dc042c50b2e3101e6023804504ae0064a8a80738b222ed452a818f0c9e551c1da820519a1011e022825904b6185c02482fb00d21abc3f687310eea011c2e886eb276e100c1ff8a5512aa063c1ce8ae7064a0c8409a813104761bcc0de86f4808b0124022850b022229540c793e500e31e2c3ec9412808b011402487ed008e4edc52a8bb724ea4f92023c77505f6329451b839d2e650116024927927ca28dc024927927ca545452a401980d2012435785bb0daa01bc06b850b008a248448f8b39189219240fd82fb073609540d0807100f24d94b668281047201cc02380b5026e1c3419283150eb21de43ba8193267249e438385d12a16100400c81ed0562021203cc39b05f607ec28586af0ec61ddc11f83210d8e331a039c1a104aa0e6c17d81fb0c92142c35787030e1a01cc03c82810ec61ddc11f83210d8e2a2a042c5d3043501e60d08047016901ce12a839b05f607ec32486af062a19fc0ca80b480e3142c22484430361011e1cd809108d2011a022c06f009201a406b85eb00e22d940228b3d00e650fc726407395fa2d4a038c1fb2a2901be2bf800c80d301a4035c0490afe003451b8acd194a04e4624839d101232d2034c32900b701242bf8a5515ce063400680d718ca067c1ce83b50b46434a02cc50b080e105c0b585248093303c02496b9008501269d88bf6808f142c12a82fb07061e2c3ec8586803f26443d78ad880371f5c41f92ef0b050036a928041003e02ac052800d008e190432b83a90092193402c8a5316922b940ee818d0e1e1f246678cf700de2ecca16825305be0f0441f88bb0ed21fc426f964f0036032416c8ab680b311f432085bb0cae1b4c35b8b550d4e17ecb4980cd107e20ec63e85630ad615a41fe93390aee1fc497f81b50b9e19bc6ad801b09be13b4204809d00b2117c23384a7117a1e8c492893305b2251202cc8030b0209c428788b31179012605286410222139c23182410f621fc4244950d0bf65a2a023c01f01560034024805b008e0442024c3a9001a007c02080ab014a193432b8d11149e2d5441f883b10821edc2bb92ff0df61cec56f81dd031a02fc07d93cb29e216d466585070cfa14442ae856909da012403781d507822eba024ccf1127e052403588231a1a31f411696f8808f010405286570752118c12087f11a2214c469988ad05be06249398bae803f01041d2800d00820ea460c801f008e5ab400680590081011eb5c86a90d6e195c369850b16aa2264169820303be5a4c41f883d10761a2417c866d0ed24bfc9a493cf282a2dfc25f8aa6803f01040068657003e1b9c41d92ff00e20ea4b568af70082) (ReplayFast.packedGroup 6 0x33c0198a35007a11d457889ed0076202c917942d00bd00ee0008007019e00cc51a803d0e422a0421584e705aa29ea019c001005e279c00780ce805f000402f80cf000200cc4f682df0c8a195c003842b078250b441f87650ed21fc45808d330ce6291451a84df008a00ba019c0430dde033c32b8007000210ac51a803300f22eec024803a80871bbc0678657000e000493580430067288c019805e8093216c52940078092001c00680011446022c1df809880930004544400780022a240068001000e29a2008c00f1469001e00388b50002288c0c8805e800f294c000c0cf0856001c024804b0002004457b8acb0b0a574a025c011000e00040298043019e10ac5658ae510b62eec57640498022001c000805300860ecc067842b00920ee456584e70c860dc45dd808715da1994a0f82d680930044067800108562bdc572828315950046003800100a6010c1d980cf24d600340088af7153e012457683b906e201d2024c287116a318a003cb150003014c02183b3085600049358007031201241dc83d700ae012c6498cc710522de4327807b00f9015e0298c190085012600380530086000493583b3183241a40c480cf0856012c6498cc709ce4a143f287e10e66015c5bc864f098e4de468f8d750822101c0b491e704ba012202bc39f2455012e0678657085607740258c47077e065ca36883b116249241c0800b166d012e32b84e70cca51b41df8056800f014c021800124d610ac0ee80cf000e062c02583d904d6324c623866500af2eec636404b800e062c215800100a6010c93581dd0766033c0258b5f0772015c02093d100da0eac32b95d328da01dc41f84e70cda1fc459b871f1741015e6498c470cae01aa025c2dd07ae09ac6498c470cae231a003c42b0002014c021926b03ba0ecc02b81a500b61b7c2c5800707ae09ac84d804905da049cb5881eb2bc616da003c05300860dc402b805300860ecc1f783b90856077484a9097046e000493581a500b6162484c80cf011a01f409795e32082012c0b1836f0efe1e0404e8edd054608bc003874f2bb60d5421a84eb1776223c84984130c22243c0b084310565027611b81dd015a2c740dc8f6b0e621cdc077922f0fd6574c2d985b5135e0a42046c3b9212e426402180cf085601f4af1871b20823b740b18277000e2cdc5bc866300d7139ca36405b898e2da202bc42b0002014c021926b03ba0ecc1f683d907d609ac02b93192cae028c067842b00b6139c4588111198e311c2d283bf27c2081a02dd0cf2176431c86c90e702e2012415780071dca2c7402d89ac800f03d413b85a68003014c02183b3001a00440cf808d1f9a000486a81b307da0f6498c93f301460fac86090df21de432c024823702e20abc1b7877f00d643ac249849b0be6438c775800708821d3a035c42b033e004406784e509da19b42d390f5073e09dc3078c5304023baa000c053008602347e6864d001a067c008842b03ba0ecc06785ab0b5214bc0009099013a4284275809f163a01acb948b032b1e023a04fc19f0856077400890a100860a2c7b5904103d60f541eb9097212a058c11b836f0efe054409d8edd093e427204ec4af08fa077426f8493093612ec26185b5213a16dc84f8f6b0fc21f7caf1840925fe48bc4d1941503a6574c6ac40018b52014c02183d907d60002046c42b001a067c00881dd019e168c85283ed26324fccb2b8611158d015e067842b03660f6498c965721be43ac2738cc7077e311a029c311003a014c0068011033e43c437190d5073a015c64940538622007404683a900a61e34abb809d160e2b2c57292832a4a2a4204ec311003a033c21581dd013e0fb49f98d41013a54941078218813f13f4a57875b02121c64480409d86220074067842b07da4c649f983eb2cae5494308820f166e2bac2738842811b0c4400e80cf0856023404e81dd0142027c1cc878d188e55dc63184e7027240cca608fee813f0c4400e957718c604e404f40a18856023404e81dd03120c4400e80cf073a0bec14995771aaa027e7f783e5203d027655d839d06220074abb8ae50272407c371903a811b0c4400e80cf085615cc0468abb15ca2b2c58a839d09ce216c576924f257a13ec455408d86220074067842b04f2318c6238c930272139c42d8c6d0aaa493c0464057833e004402190d5073a318c02b8c768137051c52840978d6e142cb5c81390ffd024e0c681b28123142c9e488250f7e1aa4b5c88b925a201bc294823b05f60bf4391408d89f640ca042c94914fe033a03dc11d057a149a028c07b13f2283c03c8a0300a227fa03dc00d00f32394021807913fe16844fd8a0f0e6a282a03cca0b141e239403c92511402010c2b19693140d01e6472804313fa283c646883f0fe2282c6ad8a0680e701ec9db406b89a201aa038c6e9001901be36a889880d7040c0b64035aa765ab401a4025877e0f040124069833a30e202ecb7303e210cc5bb404981a20232008c1870022062c63b402d8606050401691d10091004e58e806b02b6004c03f8982802743c40098821002601ac08083c706d6037a013c1991a4231d2009c06b2bc601a41f2802712720f7c009803780fe3d22013c06f00d20f9403583df2d7601e4037806907ca01ac038893b07c603cc3d3812d0d1e054c0bf811901f25aec0a786790e5a1cac18887730286))) (q (q (ReplayFast.packedGroup 6 0x286450a96b90021004e004800713da004c031401581721562009c0030cc6000435b83bd04ae039c96d83991076497492481892721004635586b70da6142c5aa80130fed00260028a33001200042fd8a2e801323940008003000a28cc0ef8110800f0014001800100220f1c00389d5076a193c9df82ed040a00245188a27042228cc2fa85091919001e001800500221bbc5088001000e01640284011802209941e28070802300540088a50802b00540088001000e014400180591441005600880010006239435b801725a220949178c8d13ca2c6c521401180220054000800311ca1adc41e87dd25a2005e2f594c701090046007801113b10056001865716aa0002008c0010006001c02880591429001e0018005000e49ac47283b3006201f41e3800f2bc609a2003c3b30002000c0028a33017a28ba002c003000200144728007002100160008003007a001447240138d0e1a2400a40119486093c52840078d6e29e4528832327165ae4a7485eb0cce50fc52e86c30f8900160028a4f0bf620ca002c4e70cae190c35b885b2e7a4e242198a5914ca1c8453b4003800a2a1c00288e50006000453e938914a90016136800300820044058800519220e7c00986e3002e00640018011000a004c37180170082324412a839f0162000468e96b9000e3ca45dd8558802f01046488255073e000c058826f08fa347438d807d000d004e0088041000a32441cf826f000611f400995f328ba031ca20966f002e434c8ea897f031e1db493d92511aad005e1e7807f01062c4a009c01100820014648839f000602c479583e507923bea002c003002202c4137847d0002139c00280390026005c3b3966f0052043c7a385631a7100a6008826f000611f405884e7000a004c00b966f09f60104928819f24a2010408d8ee8802f3d148bd80c7018a020401482088027000400184e7002202c4002803904de11f402086e3002613ec3b383d10b46099c00b8a1b1e520e7c643401789ce192c2d28721002e31942198a1e802f02c41cf863e80271b8c00184e7002202c4137847d008200040158f27073e00ca002c00309ce0044058826f08fa01040008013006e0014371802b002e3c9c78a839f07da3194409890f2d7257c47a140178dc61b7c00180b104de11f4020800109f625ec3b38267002e3c5c78996b9073e319200bc76707d2005ca6881270cd60bbc226802d003a1372002c03b1e8a3c6427d81a307c60fb49288004807759bcb5891ae806f07dc00184e7002202c4137847d04e617a401d803728ba5104b378793109d00de01b8f2a8077007413786e30c7e00aea2e94412cde1c6c47740198236067c77486e31dc5004e02080030022000401d804309ce02c4137847d007e0ecc37183e5079e01fc0cf802b0026020c00c403f84e609bc01f80c72cde1c648ec404389ce02c43258159101a1eb43b09701091231e43128aa4807f07dc13987991e5e1c64a6a403b8bd617ec2fa8d711a9e321c01d943f19ce00fa01dcd4f01ba34e201cc6430d4e17ec3de8c210c3a0c32015cd4f04fa2c22008c00308fa004401c84c70b462eec0018011076600ac0008a1b00fa0dc4033812f03ee00ec9c4867b0d7633e201dcd131a721aa4a2f87c30fc61c74584403980220ecc35980030056190c23e800116964e24b5c805d0456168c03e8039111e1b0c38d8559022e163c10b4011800600ac273804100020044001800100762b9c9c48b08807700040208003006611f401d8069181d00ee00181dd0c9e0ed42739285073a0bec0c587e50fc2492439987492db206ec30f86250272066c5da403398ca4e24643402b800601040008b77076a193c648847d1a3a5ae4015807d06e2019c6b9812f03ee01ca015cd6518722c4c0e4839d03ba062c5ee81bb040a1cdc1bf87eb0b7100465978b4b16462a4c98196b9027207740c581bb0b721ccc3f0400798722c4c0c581be8007000c65e8003000e09b400880011a2629f428596b9271e2c22008ca7d1a2609b400096b9008200bc6ab800f16ba09541cf8011076609b40e58af9033e077486880a32131004660f82fb0272200457c400780823124512800718f200bc632400780820042001c04100063124020800718f20046512800119063194b5c850b271e2af2003c04124d61684648800718de323c00e8a24800f000435d804124d62fa464185630cf607ec59780551449000e0008003146e33142fd864100222fdc566818b000e2ce400080e3192e044465a96b90d1900460018cc500020ecc0088caf02220dc40338bbb2d7207dc10386bb0cf500460018a37000232d4088850b2d724e3c566400380020044543800324d6355c68e826d0a165ae49c78b128007000c6ab8a87008200bc68e4011808200cc0088003076609b4015807d06e20bfc03395e3255a07cc2d48559143656940cf90ee806700cc015926b008227a401780d6806711bc2d0926b0dae000435385bb008209bc06b802f00a20bec31a80070fda06242ce80e10a0e0224383402fa4d60d4423785a100025ae400e878d0ae6323c2cb83e50ab204ac38b888c802300042fd8a6b001e2d741cf8011076601f41b880672bc607dc0238269078e2f0a008cc1f2b4a001e17d863504aa0e6cbb3400180022a240178001019e10ac4f38a53000e297c42d8010800f00bc00089e7000e) (ReplayFast.packedGroup 5 0x67c00e876b155e14340c695470126002461e83eb07b24fcc36281550016262c41b40118022001c000800304da1adc002801d00361e3408880190042302c57185d7073a0efc5d883c72395008627386b7262e20fc42087f10df6543494285eb0bea2a8c57085d725110066558801918c1006e00880d28033195c373925518f5005e57188c5168d00460038001000609b4008800500275ae435b81dd0bce16cc32e87e30fbe1f7491792d1289217ac1df81db004900460098011000e0004001826d0d6e00145648aa915722c1494183230bae2a3c58593bf1535004e0088007000a00743c68af4802300440018657000209b42f380048023000c32b80012d72001c1368005003a004c29780110ab21fcca9c40138002000cb5c826d0496077cb4981ac8013000c0008c6718d61f0410340078766000c00080a5011e01f40fb812f000e49ac5dd80092d72004410380730e6a34d2008c6b714da1efc3e3922f0f7620bc37381ff246e4b4432986c3278d00265dd926b0766000400180a5000a04440048cf5002207fc42086fb27962b8a008cbbb288e156403e86b30d86223c08b8ae300c207742c4914e801302f40e88cf0800f00241d9807d2bc60dc40008003000a001c060818f050e0ee45b383592a3e1b0c10880110cae2a7c00d972319e5004667a863329d1001e00483b300fa578c097837105fe000c05286b3000a0004b5c80070022004c3628231022e009c57a819f03ba428a009c6b71a4a29b43df922f28ae51240ff8bbf0772182a008c00100060ecc05296b9000e1aa403e812f06e202f44348d230d52547c09f83b90a0e503498f4009876601f4af180010006001400480112d72001c63a80bd18e500461d980010006318405e8c5c8013000c052800124d62eec04a8009022256ac6304009977649ac1b8800100060c4435b8011188a240c4838c6b00121b9ca2481ff0cc60ee43058020802300043548bbb24d60ecc03e812f000621a40018001040e1cd46354009ad7220f442087dd0df64b441a485b10b66111c11d84e903c1001e35486b700de142c45c82f927920d94b0687bf2de1001600080030012001c028926b076600344728005006202f447286b7143a29940488a4e800f0024001800713da198c00086b70622004400685a106a21b9c02f883d07821f74009801706360f0c81240178d6e0d2404d40138006001c4f68009002200341d485a100be0f041e191c88023004c001800713da000435b801101ce0e6c001800713da198c00086b7077a4b6c42086fb11ca001401880172d7202445a689dd001628ea00bc009001e2762008c0130006001c4f686630002)) (q (ReplayFast.packedGroup 3 0xed400080032aee004c00b8c0a802700141da8013005e5102009c00507ca1462005c00b002300240028007003a067c0138834801f001c002826d0006000455c801318c1002e0038009000a00741da857307ca1b8c00f4009800e000400180110afe001400e819f0012066486a800b17ca1aac04b8c6080170a1c1ce884480130044003800504da000c000865716c220f441d87c325fe008c00482870d0a0efc1ce8aa28013000c136801100022d8441d92ff0cae001441e87c3004615fc003819f003a2f84004800f009e2c9c1d090d48013001c000800304da004400287c116c220ec97f8657107a1f0c0118be10afe) (q (ReplayFast.packedGroup 2 0x1460c801d009a000c1f593f3006a1b6c032952880070004a2a9525001a0ea460c8005003a1e341e194410c450006136800700120ed400280010006002c371801d002a259c4bd859b2aee22da005c3e50011000e0048007000a067c00e83b507ca1b8c4c8879315b1000600780070012001400e80110016) (ReplayFast.packedGroup 0 0x107520f0c006925313be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30821 : (runProg 6 (evenMask 217) (s30821,get4 s30821 0) p30821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h78 h79 h91 h96 h106 h114 h126 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s30821 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,Z7107,(R u1 Z4 1)⟩,⟨Z890,(R Z4790 u78 78),Z7810,Z890⟩,⟨Z1720,(R Z5372 u127 127),Z1720,Z1720⟩,⟨Z2680,Z6254,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4048 u78 78) u127 127),(R Z7274 u46 46),(R u68 Z169 68)⟩,⟨Z1101,(R (R Z4895 u78 78) u124 124),Z1101,Z1101⟩,⟨Z1928,(R (R Z5569 u112 112) u124 124),Z1928,Z1928⟩,⟨(R u57 Z2920 57),Z6578,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4398 u114 114),Z7418,(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5041 u79 79) u112 112) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5767 u106 106) u127 127),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3352,Z6794,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4659 u112 112) u120 120),Z7567,(R u68 Z589 68)⟩,⟨Z1471,(R Z5205 u124 124),Z1471,Z1471⟩,⟨(R (R Z2316 u46 46) u47 47),Z5958,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3586,Z6936,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,Z7135,(R u65 Z25 65)⟩,⟨(R u91 Z958 91),(R (R Z4822 u78 78) u120 120),(R (R Z7843 u46 46) u47 47),(R u91 Z958 91)⟩,⟨Z1789,(R (R Z5397 u112 112) u114 114),Z1789,Z1789⟩,⟨(R u53 Z2731 53),Z6330,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4112 u79 79) u124 124),Z7301,(R u65 Z212 65)⟩,⟨Z1122,(R Z4940 u79 79),Z1122,Z1122⟩,⟨Z1970,(R (R Z5668 u106 106) u120 120),Z1970,Z1970⟩,⟨(R u121 Z2944 121),(R Z6662 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4511 u127 127),(R Z7440 u46 46),(R u65 Z422 65)⟩,⟨Z1310,(R Z5085 u124 124),Z1310,Z1310⟩,⟨Z2145,(R Z5789 u112 112),Z2145,Z2145⟩,⟨Z3418,Z6831,Z3418,Z3418⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4708 u127 127),(R Z7656 u46 46),(R (R Z649 u78 78) u79 79)⟩,⟨Z1517,(R Z5255 u124 124),Z1517,Z1517⟩,⟨(R u126 Z2382 126),Z6022,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3642,(R Z6997 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,Z7173,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4854 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z5524,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2754 53),Z6410,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4175 u120 120),(R Z7340 u47 47),(R Z276 u78 78)⟩,⟨Z1158,(R (R Z4992 u79 79) u106 106),Z1158,Z1158⟩,⟨Z2011,(R Z5699 u124 124),Z2011,Z2011⟩,⟨(R u121 Z3039 121),Z6734,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4566 u106 106) u114 114),(R Z7470 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1369 91),(R Z5149 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2224,(R (R Z5817 u112 112) u114 114),Z2224,Z2224⟩,⟨Z3470,(R Z6865 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z706,(R (R (R Z4741 u78 78) u79 79) u106 106),(R Z7719 u46 46),Z706⟩,⟨Z1573,(R Z5289 u124 124),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6090 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3708,(R Z7028 u47 47),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4016 u78 78),(R Z7212 u47 47),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R (R Z4875 u78 78) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),(R (R Z5547 u106 106) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),Z6494,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4258,Z7368,(R Z329 u79 79)⟩,⟨Z1189,(R (R Z5016 u79 79) u106 106),Z1189,Z1189⟩,⟨Z2032,(R (R Z5737 u112 112) u127 127),Z2032,Z2032⟩,⟨(R u128 (R u126 Z3199 126) 128),Z6768,(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4608 u120 120),(R Z7508 u46 46),(R u4 Z551 4)⟩,⟨(R u91 Z1392 91),(R (R Z5174 u112 112) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2245,(R (R (R Z5842 u112 112) u114 114) u127 127),Z2245,Z2245⟩,⟨Z3528,Z6910,Z3528,Z3528⟩⟩,⟨⟨Z771,(R (R Z4762 u78 78) u114 114),(R (R Z7763 u46 46) u47 47),Z771⟩,⟨(R u96 Z1646 96),(R Z5330 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2658,Z6174,Z2658,Z2658⟩,⟨Z3759,Z7068,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R Z7114 u46 46),(R u1 Z9 1)⟩,⟨(R Z913 u114 114),(R Z4794 u78 78),(R Z7820 u47 47),(R Z913 u114 114)⟩,⟨Z1734,(R (R Z5376 u106 106) u114 114),Z1734,Z1734⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z6274,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4068 u79 79),(R Z7283 u46 46),(R u68 Z173 68)⟩,⟨Z1107,(R (R (R Z4902 u78 78) u124 124) u127 127),Z1107,Z1107⟩,⟨(R Z1948 u46 46),(R Z5577 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2927 57),Z6606,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4410 u124 124),Z7424,(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5046 u79 79) u114 114) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2086 57),(R (R (R Z5771 u106 106) u112 112) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z6800,Z3359,Z3359⟩⟩,⟨⟨Z599,(R Z4676 u114 114),(R Z7623 u46 46),Z599⟩,⟨Z1476,Z5226,Z1476,Z1476⟩,⟨Z2322,Z5974,Z2322,Z2322⟩,⟨Z3594,(R Z6942 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,Z7147,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R Z4839 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,(R (R Z5402 u112 112) u127 127),Z1808,Z1808⟩,⟨(R u117 Z2737 117),Z6350,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4126,Z7305,(R u65 Z219 65)⟩,⟨Z1126,(R (R Z4948 u79 79) u120 120),Z1126,Z1126⟩,⟨Z1974,(R Z5676 u120 120),Z1974,Z1974⟩,⟨(R u57 Z2949 57),Z6682,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4528 u112 112),Z7448,(R u65 Z430 65)⟩,⟨Z1325,(R Z5108 u112 112),Z1325,Z1325⟩,⟨(R Z2159 u46 46),(R Z5795 u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3425,Z6843,Z3425,Z3425⟩⟩,⟨⟨Z655,(R (R Z4718 u120 120) u127 127),Z7665,Z655⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5268 u106 106),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6042,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3651,(R Z7005 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3976 u78 78) u79 79),(R Z7184 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4859 u78 78) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),(R Z5531 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),(R Z6434 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,(R Z4188 u127 127),(R Z7349 u46 46),Z281⟩,⟨Z1165,(R (R Z4998 u79 79) u120 120),Z1165,Z1165⟩,⟨Z2018,(R (R Z5710 u106 106) u112 112),Z2018,Z2018⟩,⟨Z3062,Z6740,Z3062,Z3062⟩⟩,⟨⟨Z493,(R (R Z4574 u106 106) u120 120),(R Z7476 u47 47),Z493⟩,⟨(R u91 Z1374 91),(R (R Z5154 u106 106) u124 124),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2232,(R (R Z5822 u112 112) u127 127),Z2232,Z2232⟩,⟨Z3477,(R (R Z6878 u46 46) u47 47),Z3477,Z3477⟩⟩,⟨⟨Z711,(R (R (R Z4745 u78 78) u79 79) u114 114),(R Z7737 u46 46),Z711⟩,⟨(R u91 Z1590 91),(R (R Z5295 u112 112) u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2576,Z6114,Z2576,Z2576⟩,⟨Z3716,Z7038,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4026 u78 78) u114 114),(R Z7234 u46 46),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R (R Z4880 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),(R Z5552 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2845 117),Z6514,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,(R Z4290 u114 114),(R Z7384 u46 46),Z334⟩,⟨(R Z1207 u32 32),(R (R Z5022 u79 79) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2045,(R Z5744 u124 124),Z2045,Z2045⟩,⟨(R Z3233 u64 64),(R Z6775 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4626 u114 114),Z7520,(R u4 Z560 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5179 u114 114) u120 120),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2259,(R (R (R Z5847 u112 112) u120 120) u124 124),Z2259,Z2259⟩,⟨Z3540,(R Z6914 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z4767 u78 78) u127 127),(R Z7778 u46 46),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5339 u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2665,Z6194,Z2665,Z2665⟩,⟨Z3763,Z7076,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,Z7123,(R u1 Z13 1)⟩,⟨Z917,(R Z4814 u78 78),(R Z7828 u46 46),Z917⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5383 u112 112),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6294,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4084 u79 79) u106 106),(R Z7290 u47 47),(R u1 Z180 1)⟩,⟨Z1114,(R (R Z4918 u79 79) u124 124),Z1114,Z1114⟩,⟨Z1959,(R (R Z5583 u120 120) u127 127),Z1959,Z1959⟩,⟨(R u121 Z2932 121),Z6622,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4480,(R Z7430 u46 46),(R u68 Z379 68)⟩,⟨Z1288,(R (R (R Z5051 u79 79) u120 120) u124 124),Z1288,Z1288⟩,⟨(R u57 Z2102 57),(R (R (R Z5776 u106 106) u114 114) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3378,Z6809,Z3378,Z3378⟩⟩,⟨⟨Z615,(R (R Z4682 u114 114) u124 124),Z7633,Z615⟩,⟨(R Z1496 u125 125),(R Z5231 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2330,Z5990,Z2330,Z2330⟩,⟨Z3601,Z6964,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R Z7159 u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R Z4844 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,(R (R Z5407 u114 114) u127 127),Z1816,Z1816⟩,⟨(R u117 Z2742 117),Z6370,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z248,(R Z4150 u106 106),(R Z7317 u47 47),Z248⟩,⟨Z1134,(R (R Z4969 u79 79) u106 106),Z1134,Z1134⟩,⟨Z1984,(R (R Z5689 u112 112) u120 120),Z1984,Z1984⟩,⟨(R u57 Z2956 57),Z6716,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z446,(R Z4552 u127 127),Z7455,Z446⟩,⟨Z1331,(R Z5128 u106 106),Z1331,Z1331⟩,⟨Z2191,(R (R Z5799 u112 112) u124 124),Z2191,Z2191⟩,⟨Z3451,Z6850,Z3451,Z3451⟩⟩,⟨⟨Z663,(R (R Z4726 u124 124) u127 127),(R Z7678 u46 46),Z663⟩,⟨(R u96 Z1537 96),(R (R Z5273 u106 106) u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6058,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3675,(R Z7012 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3987 u78 78),Z7191,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1023,Z1023⟩,⟨(R u68 Z1854 68),(R Z5538 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),Z6453,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z302,(R Z4230 u114 114),Z7357,Z302⟩,⟨Z1176,(R (R Z5005 u79 79) u112 112),Z1176,Z1176⟩,⟨Z2023,(R (R Z5716 u106 106) u127 127),Z2023,Z2023⟩,⟨(R Z3075 u64 64),(R Z6745 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z515,(R (R Z4580 u106 106) u124 124),Z7481,Z515⟩,⟨(R u91 Z1381 91),(R Z5162 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2236,(R Z5829 u124 124),Z2236,Z2236⟩,⟨Z3493,Z6892,Z3493,Z3493⟩⟩,⟨⟨Z719,(R (R (R Z4750 u78 78) u79 79) u127 127),(R Z7744 u46 46),Z719⟩,⟨(R u96 Z1637 96),(R (R Z5300 u114 114) u124 124),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2585,Z6130,Z2585,Z2585⟩,⟨Z3733,Z7053,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4034 u78 78) u120 120),(R Z7253 u46 46),(R u68 Z161 68)⟩,⟨Z1077,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1077,Z1077⟩,⟨(R u117 Z1907 117),(R Z5559 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),Z6538,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4299 u120 120),(R (R Z7392 u46 46) u47 47),(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),(R (R Z5029 u79 79) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2053,(R (R Z5755 u106 106) u114 114),Z2053,Z2053⟩,⟨(R Z3237 u47 47),Z6781,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4636 u120 120),(R Z7528 u47 47),(R u4 Z566 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5184 u124 124),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2267,(R (R Z5856 u114 114) u127 127),Z2267,Z2267⟩,⟨Z3548,Z6922,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4778 u78 78) u114 114),(R Z7787 u46 46),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5356 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z6214,Z2669,Z2669⟩,⟨Z3778,Z7080,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,Z7131,(R u1 Z18 1)⟩,⟨(R Z941 u27 27),(R Z4818 u78 78),Z7835,(R Z941 u27 27)⟩,⟨Z1779,(R Z5390 u112 112),Z1779,Z1779⟩,⟨(R u53 Z2726 53),Z6310,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4100 u79 79) u114 114),Z7297,(R u65 Z202 65)⟩,⟨Z1118,(R (R Z4930 u79 79) u112 112),Z1118,Z1118⟩,⟨Z1964,(R Z5663 u106 106),Z1964,Z1964⟩,⟨(R u121 Z2937 121),(R Z6642 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4496,Z7436,(R u1 Z398 1)⟩,⟨Z1299,(R Z5067 u114 114),Z1299,Z1299⟩,⟨(R u121 Z2126 121),(R (R Z5782 u106 106) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3412,(R Z6825 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z645,(R Z4693 u120 120),Z7647,Z645⟩,⟨Z1500,(R Z5248 u106 106),Z1500,Z1500⟩,⟨(R Z2344 u125 125),Z6006,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3620,(R Z6978 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,Z7165,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4849 u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),(R (R Z5414 u120 120) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),(R Z6390 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z254,(R Z4166 u114 114),Z7333,Z254⟩,⟨Z1146,(R (R Z4975 u79 79) u120 120),Z1146,Z1146⟩,⟨Z2007,(R (R Z5694 u114 114) u120 120),Z2007,Z2007⟩,⟨(R u57 Z3001 57),Z6725,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z459,(R (R Z4561 u106 106) u112 112),Z7459,Z459⟩,⟨Z1338,(R Z5137 u127 127),Z1338,Z1338⟩,⟨Z2216,(R (R Z5806 u114 114) u127 127),Z2216,Z2216⟩,⟨Z3462,Z6858,Z3462,Z3462⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4735 u78 78) u79 79),Z7691,(R Z674 u46 46)⟩,⟨Z1553,(R Z5282 u124 124),Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),Z6074,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3691,(R Z7019 u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4004 u78 78),Z7197,(R u4 Z143 4)⟩,⟨(R u53 Z1041 53),(R (R Z4870 u78 78) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),(R Z5543 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2809 53),Z6470,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z311,(R Z4240 u120 120),Z7364,Z311⟩,⟨Z1180,(R (R Z5012 u79 79) u106 106),Z1180,Z1180⟩,⟨Z2027,(R Z5726 u114 114),Z2027,Z2027⟩,⟨(R u128 (R u126 Z3195 126) 128),(R Z6760 u46 46),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4596 u112 112),Z7501,(R u91 Z535 91)⟩,⟨(R u91 Z1388 91),Z5167,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2240,(R (R Z5836 u124 124) u127 127),Z2240,Z2240⟩,⟨Z3501,Z6904,Z3501,Z3501⟩⟩,⟨⟨Z758,(R (R Z4758 u78 78) u106 106),Z7757,Z758⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5306 u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2635,Z6150,Z2635,Z2635⟩,⟨Z3739,Z7062,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4039 u78 78) u124 124),(R Z7262 u47 47),(R u68 Z165 68)⟩,⟨Z1093,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1093,Z1093⟩,⟨(R u117 Z1914 117),(R Z5565 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2914 57),(R Z6554 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4304 u124 124),Z7400,(R u4 Z351 4)⟩,⟨Z1235,(R (R Z5035 u79 79) u127 127),Z1235,Z1235⟩,⟨Z2060,(R (R Z5760 u106 106) u127 127),Z2060,Z2060⟩,⟨Z3333,Z6788,Z3333,Z3333⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4652 u112 112) u114 114),Z7544,(R u68 Z581 68)⟩,⟨Z1447,(R (R Z5191 u124 124) u127 127),Z1447,Z1447⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5865 u120 120) u127 127),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3568,(R Z6928 u46 46),Z3568,Z3568⟩⟩,⟨⟨Z879,(R Z4785 u78 78),Z7797,Z879⟩,⟨(R u65 Z1700 65),(R Z5363 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,Z6234,Z2675,Z2675⟩,⟨Z3784,Z7089,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,Z7108,(R u1 Z5 1)⟩,⟨Z895,(R Z4791 u78 78),(R (R Z7812 u46 46) u47 47),Z895⟩,⟨Z1724,(R Z5373 u106 106),Z1724,Z1724⟩,⟨Z2681,Z6262,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z170 68),(R Z4050 u79 79),(R Z7275 u47 47),(R u68 Z170 68)⟩,⟨Z1103,(R (R Z4897 u78 78) u127 127),Z1103,Z1103⟩,⟨Z1937,(R (R Z5571 u112 112) u127 127),Z1937,Z1937⟩,⟨(R u57 Z2921 57),(R Z6590 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4405 u120 120),(R Z7419 u46 46),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z5042 u79 79) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R (R Z5768 u106 106) u112 112) u114 114),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3353,Z6796,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4672 u112 112) u127 127),Z7576,(R u68 Z590 68)⟩,⟨Z1472,(R Z5207 u127 127),Z1472,Z1472⟩,⟨(R (R Z2318 u46 46) u47 47),Z5962,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3589,Z6937,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,Z7140,(R u65 Z26 65)⟩,⟨(R u91 Z961 91),(R (R Z4823 u78 78) u124 124),(R Z7844 u46 46),(R u91 Z961 91)⟩,⟨Z1796,(R Z5398 u112 112),Z1796,Z1796⟩,⟨(R u53 Z2732 53),(R Z6334 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4118 u79 79) u127 127),Z7302,(R u65 Z213 65)⟩,⟨Z1123,(R (R Z4942 u79 79) u106 106),Z1123,Z1123⟩,⟨Z1971,(R (R Z5669 u106 106) u124 124),Z1971,Z1971⟩,⟨(R (R u121 Z2945 121) u125 125),Z6666,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4512 u127 127),Z7442,(R u65 Z424 65)⟩,⟨Z1311,(R Z5087 u127 127),Z1311,Z1311⟩,⟨Z2151,(R Z5790 u114 114),Z2151,Z2151⟩,⟨Z3420,(R Z6835 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4710 u120 120) u124 124),(R Z7657 u47 47),(R Z650 u78 78)⟩,⟨(R (R Z1526 u32 32) u62 62),(R Z5257 u127 127),(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6030,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3644,Z6999,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,Z7176,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4855 u78 78) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),(R Z5525 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),Z6418,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z277,(R Z4178 u124 124),Z7341,Z277⟩,⟨Z1160,(R Z4993 u79 79),Z1160,Z1160⟩,⟨Z2012,(R (R Z5702 u120 120) u124 124),Z2012,Z2012⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6736,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4570 u106 106),(R Z7471 u47 47),(R Z490 u106 106)⟩,⟨(R u91 Z1370 91),(R (R Z5150 u106 106) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2226,(R Z5818 u112 112),Z2226,Z2226⟩,⟨Z3471,Z6869,Z3471,Z3471⟩⟩,⟨⟨Z707,(R (R Z4742 u78 78) u79 79),(R Z7720 u47 47),Z707⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5291 u127 127),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6094,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3710,(R (R Z7031 u46 46) u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4020 u78 78),Z7222,(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R (R Z4876 u78 78) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),(R (R Z5548 u106 106) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),Z6502,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,Z4266,(R Z7374 u47 47),Z330⟩,⟨Z1192,(R (R (R Z5017 u79 79) u106 106) u120 120),Z1192,Z1192⟩,⟨Z2033,(R (R Z5739 u114 114) u120 120),Z2033,Z2033⟩,⟨(R u128 (R u126 Z3200 126) 128),Z6769,(R u128 (R u126 Z3200 126) 128),(R u128 (R u126 Z3200 126) 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4612 u124 124),(R Z7509 u47 47),(R u4 Z554 4)⟩,⟨(R u91 Z1393 91),(R (R Z5175 u112 112) u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2248,(R (R Z5843 u112 112) u120 120),Z2248,Z2248⟩,⟨Z3530,Z6911,Z3530,Z3530⟩⟩,⟨⟨(R Z779 u32 32),(R Z4763 u78 78),(R Z7764 u46 46),(R Z779 u32 32)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5333 u112 112),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2659,Z6178,Z2659,Z2659⟩,⟨Z3760,Z7070,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3826,(R Z7115 u47 47),(R u1 Z10 1)⟩,⟨(R Z914 u114 114),(R (R Z4795 u78 78) u120 120),(R Z7824 u47 47),(R Z914 u114 114)⟩,⟨Z1735,(R (R Z5378 u106 106) u120 120),Z1735,Z1735⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6278 u46 46),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4076 u79 79),(R Z7284 u47 47),(R u68 Z174 68)⟩,⟨Z1108,(R (R Z4914 u79 79) u112 112),Z1108,Z1108⟩,⟨(R Z1949 u46 46),(R Z5578 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2928 57),Z6610,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4472,Z7425,(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5047 u79 79) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2089 57),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z6801,Z3373,Z3373⟩⟩,⟨⟨Z602,(R (R Z4678 u114 114) u120 120),Z7625,Z602⟩,⟨Z1485,(R Z5228 u112 112),Z1485,Z1485⟩,⟨Z2323,Z5978,Z2323,Z2323⟩,⟨Z3595,(R Z6943 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7148 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4840 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,(R Z5403 u114 114),Z1813,Z1813⟩,⟨(R u117 Z2738 117),Z6354,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z4127,Z7310,Z225⟩,⟨Z1127,(R (R Z4949 u79 79) u124 124),Z1127,Z1127⟩,⟨Z1975,(R Z5677 u124 124),Z1975,Z1975⟩,⟨(R u57 Z2950 57),(R (R Z6690 u46 46) u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4532 u114 114),(R Z7449 u46 46),(R u65 Z431 65)⟩,⟨Z1326,(R Z5109 u114 114),Z1326,Z1326⟩,⟨(R Z2161 u46 46),(R (R Z5796 u112 112) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3427,(R Z6844 u46 46),Z3427,Z3427⟩⟩,⟨⟨Z657,(R (R Z4719 u120 120) u127 127),Z7671,Z657⟩,⟨Z1531,(R Z5269 u106 106),Z1531,Z1531⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z6046,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3671,(R Z7006 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3978 u78 78),(R Z7185 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4860 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),(R Z5532 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),(R Z6438 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z289,Z4190,(R Z7350 u47 47),Z289⟩,⟨Z1167,(R (R Z4999 u79 79) u124 124),Z1167,Z1167⟩,⟨Z2020,(R (R Z5711 u106 106) u114 114),Z2020,Z2020⟩,⟨Z3072,Z6742,Z3072,Z3072⟩⟩,⟨⟨Z500,(R (R Z4575 u106 106) u120 120),Z7477,Z500⟩,⟨(R u91 Z1375 91),(R (R Z5156 u106 106) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2233,(R Z5823 u114 114),Z2233,Z2233⟩,⟨Z3488,(R Z6879 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z713,(R (R Z4746 u78 78) u79 79),(R Z7738 u47 47),Z713⟩,⟨(R u96 Z1634 96),(R (R Z5297 u112 112) u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2580,Z6118,Z2580,Z2580⟩,⟨Z3719,Z7042,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4028 u78 78) u114 114),(R Z7235 u47 47),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),(R (R Z4882 u78 78) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),(R Z5555 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2848 117),(R Z6518 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4291 u114 114),(R Z7385 u47 47),(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),(R (R Z5023 u79 79) u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2047,(R (R Z5747 u120 120) u124 124),Z2047,Z2047⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6776 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4633 u120 120),Z7522,(R u4 Z561 4)⟩,⟨(R Z1418 u27 27),(R (R Z5180 u114 114) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2261,(R (R (R Z5849 u112 112) u120 120) u127 127),Z2261,Z2261⟩,⟨Z3545,Z6917,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),(R Z4772 u78 78),(R Z7779 u47 47),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5352,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2666,Z6202,Z2666,Z2666⟩,⟨Z3764,Z7077,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R Z7124 u46 46),(R u1 Z14 1)⟩,⟨Z924,(R Z4815 u78 78),(R Z7830 u47 47),Z924⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5386 u120 120),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2721 53),Z6298,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4088 u79 79),Z7294,(R u1 Z181 1)⟩,⟨Z1115,(R (R Z4920 u79 79) u127 127),Z1115,Z1115⟩,⟨Z1961,(R (R Z5585 u124 124) u127 127),Z1961,Z1961⟩,⟨(R u121 Z2933 121),Z6630,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,(R Z4488 u112 112),(R Z7431 u47 47),Z387⟩,⟨Z1290,(R (R (R Z5053 u79 79) u120 120) u127 127),Z1290,Z1290⟩,⟨(R u121 Z2121 121),(R (R (R Z5778 u106 106) u114 114) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,Z6819,Z3382,Z3382⟩⟩,⟨⟨Z618,(R (R Z4683 u114 114) u124 124),Z7638,Z618⟩,⟨(R Z1497 u125 125),(R Z5232 u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,Z5994,Z2334,Z2334⟩,⟨Z3602,Z6966,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z7160 u47 47),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R (R Z4845 u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,(R Z5408 u120 120),Z1817,Z1817⟩,⟨(R u117 Z2744 117),Z6374,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z249,(R Z4151 u106 106),Z7323,Z249⟩,⟨Z1135,(R Z4971 u79 79),Z1135,Z1135⟩,⟨(R Z1998 u47 47),(R (R Z5690 u112 112) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u126 (R u121 Z2979 121) 126),Z6718,(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨Z447,(R Z4555 u106 106),Z7456,Z447⟩,⟨Z1335,Z5130,Z1335,Z1335⟩,⟨Z2198,(R (R Z5801 u112 112) u127 127),Z2198,Z2198⟩,⟨Z3452,(R Z6852 u46 46),Z3452,Z3452⟩⟩,⟨⟨Z664,(R (R Z4728 u124 124) u127 127),(R (R Z7682 u46 46) u47 47),Z664⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5274 u106 106) u124 124),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6062,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3677,Z7014,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3988 u78 78),Z7192,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),(R Z5539 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2806,Z6454,Z2806,Z2806⟩⟩,⟨⟨Z303,(R Z4237 u120 120),(R Z7358 u46 46),Z303⟩,⟨Z1177,(R (R Z5006 u79 79) u114 114),Z1177,Z1177⟩,⟨Z2024,(R Z5719 u114 114),Z2024,Z2024⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6746,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4586 u106 106) u127 127),(R (R Z7483 u46 46) u47 47),(R Z517 u27 27)⟩,⟨(R u91 Z1384 91),(R Z5164 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2237,(R Z5831 u127 127),Z2237,Z2237⟩,⟨Z3495,(R Z6898 u47 47),Z3495,Z3495⟩⟩,⟨⟨Z722,(R Z4752 u78 78),Z7754,Z722⟩,⟨(R u96 Z1638 96),(R (R Z5302 u114 114) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2622,Z6138,Z2622,Z2622⟩,⟨Z3735,Z7056,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4035 u78 78) u120 120),(R Z7254 u47 47),(R u68 Z162 68)⟩,⟨Z1087,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1087,Z1087⟩,⟨(R u117 Z1909 117),(R Z5560 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2883 u64 64),Z6546,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4301 u124 124),(R Z7393 u46 46),(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),(R (R Z5030 u79 79) u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2055,(R Z5756 u106 106),Z2055,Z2055⟩,⟨Z3317,Z6782,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z574 68),(R Z4638 u124 124),Z7537,(R u68 Z574 68)⟩,⟨(R u91 Z1422 91),(R Z5186 u127 127),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z5859 u114 114) u120 120) u127 127),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3550,Z6923,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4780 u78 78) u120 120),(R Z7788 u47 47),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5359 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,(R Z6218 u46 46),Z2670,Z2670⟩,⟨Z3780,Z7083,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,Z7132,(R u65 Z20 65)⟩,⟨(R Z942 u27 27),(R (R Z4819 u78 78) u112 112),(R (R Z7837 u46 46) u47 47),(R Z942 u27 27)⟩,⟨Z1782,Z5392,Z1782,Z1782⟩,⟨(R u53 Z2727 53),Z6318,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4104 u79 79),Z7298,(R u65 Z206 65)⟩,⟨Z1119,(R (R Z4933 u79 79) u120 120),Z1119,Z1119⟩,⟨Z1965,(R (R Z5665 u106 106) u112 112),Z1965,Z1965⟩,⟨(R u121 Z2938 121),Z6646,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4499 u120 120),Z7437,(R u65 Z415 65)⟩,⟨Z1300,(R Z5081 u112 112),Z1300,Z1300⟩,⟨(R u121 Z2128 121),(R (R (R Z5783 u106 106) u120 120) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,(R Z6826 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4697 u124 124),(R Z7648 u46 46),(R (R Z646 u78 78) u79 79)⟩,⟨Z1505,Z5250,Z1505,Z1505⟩,⟨(R Z2345 u125 125),Z6010,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3633,Z6985,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R (R Z7167 u46 46) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z4851 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),(R (R Z5416 u124 124) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),Z6394,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z264,(R Z4167 u114 114),Z7337,Z264⟩,⟨Z1151,(R (R Z4976 u79 79) u124 124),Z1151,Z1151⟩,⟨Z2008,(R (R Z5695 u114 114) u124 124),Z2008,Z2008⟩,⟨(R u57 Z3002 57),(R Z6728 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z461,(R (R Z4563 u106 106) u112 112),Z7462,Z461⟩,⟨Z1339,(R Z5142 u114 114),Z1339,Z1339⟩,⟨Z2220,(R Z5808 u124 124),Z2220,Z2220⟩,⟨Z3465,(R Z6859 u46 46),Z3465,Z3465⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4737 u78 78) u79 79),(R Z7693 u46 46),(R Z675 u46 46)⟩,⟨Z1567,(R Z5285 u112 112),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6078,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3692,Z7020,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4008 u78 78),(R Z7198 u46 46),(R u4 Z144 4)⟩,⟨(R u53 Z1043 53),(R Z4871 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),(R (R Z5544 u106 106) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),Z6474,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z317,(R Z4242 u124 124),Z7365,Z317⟩,⟨Z1181,(R (R Z5013 u79 79) u106 106),Z1181,Z1181⟩,⟨Z2028,(R Z5728 u120 120),Z2028,Z2028⟩,⟨(R u128 (R u126 Z3196 126) 128),(R Z6761 u47 47),(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4600 u114 114),Z7502,(R Z541 u79 79)⟩,⟨(R u91 Z1389 91),(R Z5169 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2241,(R (R Z5838 u112 112) u114 114),Z2241,Z2241⟩,⟨Z3503,Z6905,Z3503,Z3503⟩⟩,⟨⟨Z760,(R Z4759 u78 78),(R Z7759 u46 46),Z760⟩,⟨(R u96 Z1643 96),(R (R Z5307 u120 120) u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2639,(R Z6154 u46 46),Z2639,Z2639⟩,⟨Z3741,(R Z7064 u46 46),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4040 u78 78) u124 124),Z7263,(R u68 Z166 68)⟩,⟨Z1098,(R (R (R Z4891 u78 78) u114 114) u124 124),Z1098,Z1098⟩,⟨(R u117 Z1917 117),(R (R Z5566 u112 112) u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2916 57),(R Z6558 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4310 u127 127),Z7401,(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5036 u79 79) u112 112) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5762 u106 106) u114 114),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3337,(R Z6789 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z583 68),(R Z4655 u112 112),(R Z7553 u46 46),(R u68 Z583 68)⟩,⟨Z1450,Z5194,Z1450,Z1450⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5867 u124 124) u127 127),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3570,(R Z6929 u47 47),Z3570,Z3570⟩⟩,⟨⟨Z882,(R Z4787 u78 78),Z7803,Z882⟩,⟨Z1706,(R Z5366 u112 112),Z1706,Z1706⟩,⟨Z2677,Z6238,Z2677,Z2677⟩,⟨Z3786,(R Z7091 u46 46),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3808,Z7112,(R u1 Z7 1)⟩,⟨Z901,(R (R Z4792 u78 78) u112 112),(R Z7813 u46 46),Z901⟩,⟨Z1726,(R Z5374 u106 106),Z1726,Z1726⟩,⟨Z2683,Z6266,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z171 68),(R Z4056 u79 79),(R Z7279 u46 46),(R u68 Z171 68)⟩,⟨Z1104,(R (R (R Z4898 u78 78) u120 120) u124 124),Z1104,Z1104⟩,⟨(R Z1945 u46 46),(R (R Z5574 u114 114) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2922 57),Z6594,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4406 u120 120),Z7421,(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5043 u79 79) u114 114) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5769 u106 106) u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3355,Z6797,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z592 68),(R Z4673 u114 114),Z7586,(R u68 Z592 68)⟩,⟨Z1473,Z5224,Z1473,Z1473⟩,⟨(R (R Z2319 u46 46) u47 47),Z5966,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3591,Z6940,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R Z7141 u46 46),(R u65 Z27 65)⟩,⟨Z966,(R (R Z4825 u78 78) u127 127),(R (R Z7849 u46 46) u47 47),Z966⟩,⟨Z1802,(R (R Z5399 u112 112) u120 120),Z1802,Z1802⟩,⟨(R u53 Z2735 53),(R Z6338 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4120 u79 79) u127 127),(R Z7303 u46 46),(R u65 Z214 65)⟩,⟨Z1124,(R (R Z4945 u79 79) u112 112),Z1124,Z1124⟩,⟨Z1972,(R (R Z5671 u106 106) u127 127),Z1972,Z1972⟩,⟨Z2946,(R Z6674 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),(R Z4515 u106 106),Z7444,(R u65 Z427 65)⟩,⟨Z1313,Z5104,Z1313,Z1313⟩,⟨(R Z2157 u46 46),(R Z5792 u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3422,Z6839,Z3422,Z3422⟩⟩,⟨⟨Z653,(R (R Z4712 u120 120) u124 124),Z7660,Z653⟩,⟨(R u96 Z1527 96),(R Z5261 u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2438,Z6034,Z2438,Z2438⟩,⟨Z3647,Z7003,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3935 u106 106),Z7179,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4856 u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),(R Z5528 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2757 53),Z6422,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4186 u127 127),Z7343,(R Z279 u78 78)⟩,⟨Z1161,(R Z4994 u79 79),Z1161,Z1161⟩,⟨Z2013,(R (R Z5704 u120 120) u127 127),Z2013,Z2013⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6737,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4571 u106 106),Z7474,(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1372 91),(R (R Z5151 u106 106) u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2228,(R (R Z5819 u112 112) u120 120),Z2228,Z2228⟩,⟨Z3472,(R Z6870 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z708,(R (R Z4743 u78 78) u79 79),(R Z7723 u46 46),Z708⟩,⟨(R u96 Z1581 96),(R (R Z5292 u112 112) u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6106,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3712,(R Z7032 u46 46),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4023 u78 78) u112 112),(R Z7224 u47 47),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R (R Z4877 u78 78) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),(R (R Z5550 u106 106) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),Z6506,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4274 u106 106),(R Z7380 u47 47),(R Z332 u79 79)⟩,⟨(R Z1203 u32 32),(R (R (R Z5018 u79 79) u106 106) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2038,(R (R Z5740 u114 114) u124 124),Z2038,Z2038⟩,⟨(R u126 (R Z3209 u125 125) 126),Z6773,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4620 u127 127),Z7510,(R u4 Z555 4)⟩,⟨Z1394,(R (R Z5177 u112 112) u127 127),Z1394,Z1394⟩,⟨Z2254,(R (R Z5844 u112 112) u124 124),Z2254,Z2254⟩,⟨Z3531,Z6912,Z3531,Z3531⟩⟩,⟨⟨Z780,(R (R Z4764 u78 78) u120 120),(R Z7766 u47 47),Z780⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5336 u120 120),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2660,Z6182,Z2660,Z2660⟩,⟨Z3761,Z7071,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3827,Z7118,(R u1 Z11 1)⟩,⟨(R Z915 u114 114),(R (R Z4796 u78 78) u124 124),Z7825,(R Z915 u114 114)⟩,⟨(R Z1760 u106 106),(R (R Z5379 u106 106) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6282 u47 47),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z175,(R Z4080 u79 79),(R (R Z7287 u46 46) u47 47),Z175⟩,⟨Z1110,(R (R Z4915 u79 79) u114 114),Z1110,Z1110⟩,⟨(R Z1950 u46 46),(R Z5580 u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2929 57),(R Z6614 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4474 u106 106),Z7428,(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z5048 u79 79) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R (R Z5774 u106 106) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R Z6802 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z603,(R (R Z4679 u114 114) u120 120),(R Z7628 u46 46),Z603⟩,⟨Z1487,(R Z5229 u114 114),Z1487,Z1487⟩,⟨Z2325,Z5982,Z2325,Z2325⟩,⟨Z3596,Z6944,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R Z7154 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R (R Z4842 u78 78) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,(R (R Z5404 u114 114) u120 120),Z1814,Z1814⟩,⟨(R u117 Z2740 117),Z6358,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z4134,Z7315,Z228⟩,⟨Z1128,(R (R Z4951 u79 79) u127 127),Z1128,Z1128⟩,⟨Z1976,(R Z5679 u127 127),Z1976,Z1976⟩,⟨(R u57 Z2954 57),(R Z6694 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z436,(R Z4540 u120 120),(R Z7450 u47 47),Z436⟩,⟨Z1328,(R Z5111 u120 120),Z1328,Z1328⟩,⟨(R Z2162 u46 46),(R Z5797 u112 112),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3428,(R Z6845 u47 47),Z3428,Z3428⟩⟩,⟨⟨Z658,(R (R Z4720 u120 120) u127 127),Z7673,Z658⟩,⟨(R u126 Z1533 126),(R (R Z5270 u106 106) u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z6050,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3672,Z7007,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3980 u78 78),Z7186,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),(R Z5535 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u126 (R u117 Z2787 117) 126),Z6442,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨Z295,(R Z4214 u106 106),Z7353,Z295⟩,⟨Z1172,(R (R Z5001 u79 79) u127 127),Z1172,Z1172⟩,⟨Z2021,(R (R Z5713 u106 106) u120 120),Z2021,Z2021⟩,⟨(R Z3073 u64 64),Z6743,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z506,(R (R Z4576 u106 106) u120 120),(R Z7479 u46 46),Z506⟩,⟨(R u91 Z1377 91),(R Z5158 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2234,(R (R Z5825 u114 114) u124 124),Z2234,Z2234⟩,⟨Z3489,Z6888,Z3489,Z3489⟩⟩,⟨⟨Z716,(R (R (R Z4747 u78 78) u79 79) u120 120),Z7739,Z716⟩,⟨(R u96 Z1635 96),(R Z5298 u114 114),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2581,Z6122,Z2581,Z2581⟩,⟨Z3729,(R Z7049 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4032 u78 78),(R Z7244 u46 46),(R u4 Z158 4)⟩,⟨Z1070,(R (R (R Z4883 u78 78) u112 112) u114 114),Z1070,Z1070⟩,⟨(R u117 Z1903 117),(R Z5556 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2878,(R Z6522 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z339 4),(R Z4297 u120 120),(R Z7388 u46 46),(R u4 Z339 4)⟩,⟨(R u96 Z1210 96),(R (R Z5026 u79 79) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2050,(R (R Z5749 u120 120) u127 127),Z2050,Z2050⟩,⟨(R (R Z3235 u47 47) u64 64),Z6777,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4634 u120 120),Z7525,(R u4 Z563 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5182 u114 114) u127 127),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2264,(R (R (R Z5851 u112 112) u124 124) u127 127),Z2264,Z2264⟩,⟨Z3546,Z6919,Z3546,Z3546⟩⟩,⟨⟨Z833,(R (R Z4774 u78 78) u106 106),(R Z7783 u46 46),Z833⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5353 u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2667,Z6206,Z2667,Z2667⟩,⟨Z3775,(R Z7078 u46 46),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,Z7126,(R u1 Z15 1)⟩,⟨Z930,(R (R Z4816 u78 78) u106 106),(R Z7833 u46 46),Z930⟩,⟨Z1765,(R Z5387 u124 124),Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z6302,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4092 u79 79),Z7295,(R u1 Z186 1)⟩,⟨Z1116,(R Z4925 u79 79),Z1116,Z1116⟩,⟨Z1962,(R Z5660 u124 124),Z1962,Z1962⟩,⟨(R u121 Z2934 121),Z6634,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4490 u114 114),Z7432,(R u1 Z389 1)⟩,⟨Z1291,(R (R (R Z5055 u79 79) u124 124) u127 127),Z1291,Z1291⟩,⟨(R u121 Z2123 121),(R (R Z5779 u106 106) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3385,Z6823,Z3385,Z3385⟩⟩,⟨⟨Z619,(R (R Z4690 u114 114) u127 127),Z7641,Z619⟩,⟨(R Z1498 u125 125),(R Z5234 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,Z5998,Z2336,Z2336⟩,⟨Z3603,Z6973,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7161,Z35⟩,⟨(R u4 Z986 4),(R (R Z4846 u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,(R Z5409 u124 124),Z1818,Z1818⟩,⟨(R u117 Z2745 117),Z6378,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z250,Z4158,(R Z7328 u46 46),Z250⟩,⟨Z1137,(R (R Z4972 u79 79) u112 112),Z1137,Z1137⟩,⟨(R Z2001 u47 47),(R (R Z5692 u112 112) u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2999,Z6719,Z2999,Z2999⟩⟩,⟨⟨Z452,(R Z4556 u106 106),(R Z7457 u46 46),Z452⟩,⟨Z1336,(R Z5132 u114 114),Z1336,Z1336⟩,⟨(R Z2210 u47 47),(R (R Z5803 u114 114) u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3456,(R Z6853 u47 47),Z3456,Z3456⟩⟩,⟨⟨Z666,(R (R Z4733 u78 78) u79 79),(R Z7683 u46 46),Z666⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5276 u106 106) u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6066,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3680,Z7017,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3994 u78 78),Z7193,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),(R Z5541 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2807 53),Z6462,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z304,(R Z4238 u120 120),(R Z7359 u47 47),Z304⟩,⟨Z1178,(R (R Z5008 u79 79) u120 120),Z1178,Z1178⟩,⟨Z2025,Z5720,Z2025,Z2025⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6748,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z523,(R (R Z4587 u106 106) u127 127),(R Z7484 u46 46),Z523⟩,⟨(R u91 Z1385 91),(R Z5165 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2238,(R (R Z5832 u120 120) u124 124),Z2238,Z2238⟩,⟨Z3498,Z6901,Z3498,Z3498⟩⟩,⟨⟨(R Z728 u47 47),(R Z4756 u78 78),(R Z7755 u46 46),(R Z728 u47 47)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5303 u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2623,Z6142,Z2623,Z2623⟩,⟨Z3737,Z7057,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4036 u78 78) u120 120),Z7259,(R u68 Z163 68)⟩,⟨Z1088,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1088,Z1088⟩,⟨(R u117 Z1911 117),(R Z5562 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2884 u64 64),Z6549,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4302 u124 124),(R Z7395 u47 47),(R u4 Z346 4)⟩,⟨(R u96 Z1222 96),(R (R Z5032 u79 79) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2056,(R (R Z5757 u106 106) u120 120),Z2056,Z2056⟩,⟨Z3321,Z6783,Z3321,Z3321⟩⟩,⟨⟨(R u68 Z577 68),(R Z4648 u127 127),Z7541,(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5187 u120 120) u124 124),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R (R Z5861 u114 114) u124 124) u127 127),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3563,Z6926,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4781 u78 78) u124 124),(R (R Z7791 u46 46) u47 47),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5360 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,(R Z6222 u47 47),Z2671,Z2671⟩,⟨Z3782,Z7085,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R Z7133 u46 46),(R u65 Z21 65)⟩,⟨(R u91 Z948 91),(R (R Z4820 u78 78) u114 114),(R Z7838 u46 46),(R u91 Z948 91)⟩,⟨Z1787,(R Z5394 u124 124),Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z6322,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4106 u79 79) u120 120),Z7299,(R u65 Z207 65)⟩,⟨Z1120,(R (R Z4936 u79 79) u127 127),Z1120,Z1120⟩,⟨Z1966,(R (R Z5666 u106 106) u114 114),Z1966,Z1966⟩,⟨(R u121 Z2942 121),Z6654,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4502 u124 124),Z7438,(R u65 Z418 65)⟩,⟨Z1302,(R Z5082 u114 114),Z1302,Z1302⟩,⟨(R Z2131 u106 106),(R (R (R Z5785 u106 106) u120 120) u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3415,Z6827,Z3415,Z3415⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4698 u124 124),(R Z7649 u47 47),(R (R Z647 u78 78) u79 79)⟩,⟨Z1506,(R Z5251 u112 112),Z1506,Z1506⟩,⟨(R Z2346 u125 125),(R Z6014 u46 46),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3639,Z6987,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R Z7168 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4852 u78 78) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z5521,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6402,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z270,Z4171,Z7338,Z270⟩,⟨Z1153,(R (R Z4978 u79 79) u127 127),Z1153,Z1153⟩,⟨Z2009,(R (R Z5697 u114 114) u127 127),Z2009,Z2009⟩,⟨(R u57 Z3010 57),Z6732,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z462,(R (R Z4564 u106 106) u112 112),(R Z7464 u46 46),Z462⟩,⟨Z1340,(R Z5147 u127 127),Z1340,Z1340⟩,⟨Z2221,(R (R Z5811 u120 120) u124 124),Z2221,Z2221⟩,⟨Z3467,Z6861,Z3467,Z3467⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4739 u78 78) u79 79),Z7695,(R Z676 u46 46)⟩,⟨Z1568,(R Z5286 u114 114),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6082,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3696,(R Z7023 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4010 u78 78) u106 106),(R Z7199 u47 47),(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),(R (R Z4872 u78 78) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),(R (R Z5545 u106 106) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R Z6478 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z323,(R Z4250 u127 127),(R Z7366 u46 46),Z323⟩,⟨Z1182,(R (R (R Z5014 u79 79) u106 106) u112 112),Z1182,Z1182⟩,⟨Z2029,(R Z5729 u124 124),Z2029,Z2029⟩,⟨(R u128 (R u126 Z3197 126) 128),Z6764,(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨Z546,Z4604,Z7503,Z546⟩,⟨(R u91 Z1390 91),(R Z5171 u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2242,(R (R (R Z5839 u112 112) u114 114) u120 120),Z2242,Z2242⟩,⟨Z3505,Z6907,Z3505,Z3505⟩⟩,⟨⟨Z762,(R Z4760 u78 78),(R Z7760 u47 47),Z762⟩,⟨(R u96 Z1644 96),(R (R Z5309 u120 120) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,Z6162,Z2648,Z2648⟩,⟨Z3756,(R Z7065 u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4046 u78 78) u127 127),(R Z7268 u46 46),(R u68 Z167 68)⟩,⟨Z1099,(R (R (R Z4893 u78 78) u114 114) u127 127),Z1099,Z1099⟩,⟨Z1924,(R Z5567 u112 112),Z1924,Z1924⟩,⟨(R u57 Z2917 57),Z6562,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4382 u106 106),Z7405,(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R (R (R Z5038 u79 79) u112 112) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2078 u112 112),(R (R Z5764 u106 106) u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3341,(R Z6790 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z586 68),(R Z4656 u112 112),(R Z7554 u47 47),(R u68 Z586 68)⟩,⟨Z1469,(R Z5201 u112 112),Z1469,Z1469⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z5870 u120 120) u124 124) u127 127),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3583,Z6930,Z3583,Z3583⟩⟩,⟨⟨Z885,(R Z4788 u78 78),(R Z7804 u46 46),Z885⟩,⟨Z1712,(R Z5369 u120 120),Z1712,Z1712⟩,⟨Z2678,Z6246,Z2678,Z2678⟩,⟨Z3787,Z7093,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3809,Z7113,(R u1 Z8 1)⟩,⟨Z911,(R (R Z4793 u78 78) u114 114),(R Z7819 u46 46),Z911⟩,⟨Z1729,(R (R Z5375 u106 106) u112 112),Z1729,Z1729⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z6270,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4060 u79 79),(R Z7280 u47 47),(R u68 Z172 68)⟩,⟨Z1105,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1105,Z1105⟩,⟨(R Z1946 u46 46),(R (R Z5576 u114 114) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2926 57),Z6602,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4407 u120 120),Z7423,(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5044 u79 79) u114 114) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,(R (R (R Z5770 u106 106) u112 112) u120 120),Z2083,Z2083⟩,⟨Z3357,Z6798,Z3357,Z3357⟩⟩,⟨⟨Z595,(R Z4674 u114 114),(R Z7619 u46 46),Z595⟩,⟨Z1475,(R Z5225 u106 106),Z1475,Z1475⟩,⟨(R Z2320 u46 46),Z5970,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3593,Z6941,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R Z7142 u47 47),(R u65 Z28 65)⟩,⟨Z970,(R Z4838 u78 78),Z970,Z970⟩,⟨Z1803,(R (R Z5400 u112 112) u124 124),Z1803,Z1803⟩,⟨(R u53 Z2736 53),Z6342,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4122,(R Z7304 u47 47),(R u65 Z218 65)⟩,⟨Z1125,(R (R Z4946 u79 79) u114 114),Z1125,Z1125⟩,⟨Z1973,(R Z5673 u112 112),Z1973,Z1973⟩,⟨(R u57 Z2948 57),(R Z6678 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4520,Z7447,(R u65 Z428 65)⟩,⟨Z1322,(R Z5105 u106 106),Z1322,Z1322⟩,⟨(R Z2158 u46 46),(R Z5793 u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3424,Z6842,Z3424,Z3424⟩⟩,⟨⟨Z654,(R (R Z4717 u120 120) u127 127),(R Z7663 u46 46),Z654⟩,⟨(R u96 Z1528 96),(R Z5265 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6038,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3649,Z7004,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R Z3970 u127 127),Z7182,Z88⟩,⟨(R u68 Z1010 68),(R (R Z4858 u78 78) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),(R Z5529 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),Z6426,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4187 u127 127),Z7347,(R Z280 u78 78)⟩,⟨Z1163,(R (R Z4995 u79 79) u112 112),Z1163,Z1163⟩,⟨Z2016,(R (R Z5706 u124 124) u127 127),Z2016,Z2016⟩,⟨Z3061,Z6738,Z3061,Z3061⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4573 u106 106) u120 120),(R Z7475 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1373 91),(R (R Z5153 u106 106) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2230,(R (R Z5820 u112 112) u124 124),Z2230,Z2230⟩,⟨Z3475,(R Z6874 u46 46),Z3475,Z3475⟩⟩,⟨⟨Z710,(R (R (R Z4744 u78 78) u79 79) u112 112),Z7733,Z710⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5294 u112 112) u120 120),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2573,Z6110,Z2573,Z2573⟩,⟨Z3713,(R Z7034 u47 47),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4024 u78 78) u112 112),Z7229,(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),(R (R Z4879 u78 78) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1888 53),Z5551,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2844 117),Z6510,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4288 u112 112),Z7383,(R Z333 u79 79)⟩,⟨Z1205,(R (R (R Z5020 u79 79) u106 106) u127 127),Z1205,Z1205⟩,⟨Z2044,(R (R Z5742 u114 114) u127 127),Z2044,Z2044⟩,⟨(R (R Z3232 u47 47) u64 64),Z6774,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4624 u112 112),Z7516,(R u4 Z557 4)⟩,⟨Z1410,(R Z5178 u114 114),Z1410,Z1410⟩,⟨Z2255,(R (R Z5846 u112 112) u127 127),Z2255,Z2255⟩,⟨Z3534,(R Z6913 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4765 u78 78) u124 124),(R Z7773 u47 47),(R Z784 u32 32)⟩,⟨(R u96 Z1649 96),(R Z5337 u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2661,Z6186,Z2661,Z2661⟩,⟨Z3762,Z7072,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,Z7122,(R u1 Z12 1)⟩,⟨(R Z916 u114 114),(R (R Z4798 u78 78) u127 127),(R (R Z7827 u46 46) u47 47),(R Z916 u114 114)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5381 u106 106) u127 127),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6286,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4082 u79 79) u106 106),(R Z7288 u46 46),(R u1 Z176 1)⟩,⟨Z1113,(R (R Z4917 u79 79) u120 120),Z1113,Z1113⟩,⟨Z1954,(R (R Z5581 u120 120) u124 124),Z1954,Z1954⟩,⟨(R u121 Z2930 121),(R Z6618 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4476 u106 106),Z7429,(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R Z5050 u79 79) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),(R (R (R Z5775 u106 106) u114 114) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3376,(R Z6803 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z609,(R (R Z4680 u114 114) u120 120),(R Z7630 u47 47),Z609⟩,⟨(R Z1495 u125 125),Z5230,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2328,Z5986,Z2328,Z2328⟩,⟨Z3599,Z6952,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,Z7158,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R (R Z4843 u78 78) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,(R (R Z5405 u114 114) u124 124),Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z6362,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z243,Z4142,(R Z7316 u46 46),Z243⟩,⟨Z1129,(R Z4967 u79 79),Z1129,Z1129⟩,⟨Z1977,(R Z5686 u127 127),Z1977,Z1977⟩,⟨(R u57 Z2955 57),(R Z6702 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,(R Z4544 u124 124),Z7451,Z440⟩,⟨Z1330,(R Z5114 u127 127),Z1330,Z1330⟩,⟨Z2189,(R (R Z5798 u112 112) u120 120),Z2189,Z2189⟩,⟨Z3430,Z6846,Z3430,Z3430⟩⟩,⟨⟨Z660,(R (R Z4725 u124 124) u127 127),(R Z7674 u46 46),Z660⟩,⟨(R u126 Z1535 126),(R (R Z5271 u106 106) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2472,Z6054,Z2472,Z2472⟩,⟨Z3674,Z7009,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3986 u78 78),Z7190,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4862 u78 78) u106 106) u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R Z5536 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u126 (R u117 Z2788 117) 126),Z6450,(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨Z301,(R Z4228 u112 112),Z7356,Z301⟩,⟨Z1174,(R Z5004 u79 79),Z1174,Z1174⟩,⟨Z2022,(R (R Z5714 u106 106) u124 124),Z2022,Z2022⟩,⟨(R Z3074 u64 64),(R Z6744 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4578 u106 106) u124 124),(R Z7480 u47 47),(R Z514 u27 27)⟩,⟨(R u91 Z1379 91),(R Z5159 u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2235,(R (R Z5827 u114 114) u127 127),Z2235,Z2235⟩,⟨Z3491,Z6891,Z3491,Z3491⟩⟩,⟨⟨Z717,(R (R (R Z4748 u78 78) u79 79) u124 124),Z7743,Z717⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5299 u114 114) u120 120),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2582,Z6126,Z2582,Z2582⟩,⟨Z3732,(R Z7050 u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4033 u78 78) u120 120),(R Z7245 u47 47),(R u68 Z160 68)⟩,⟨Z1076,(R (R Z4884 u78 78) u112 112),Z1076,Z1076⟩,⟨(R u117 Z1905 117),(R Z5558 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2880 u64 64),Z6526,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4298 u120 120),(R Z7389 u47 47),(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),(R (R Z5028 u79 79) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2052,(R (R Z5754 u106 106) u112 112),Z2052,Z2052⟩,⟨(R (R Z3236 u47 47) u64 64),Z6779,(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4635 u120 120),Z7526,(R u4 Z564 4)⟩,⟨(R Z1420 u32 32),(R Z5183 u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2266,(R (R Z5854 u114 114) u124 124),Z2266,Z2266⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4777 u78 78) u112 112),(R Z7784 u47 47),(R u65 Z840 65)⟩,⟨(R u96 Z1653 96),Z5355,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2668,Z6210,Z2668,Z2668⟩,⟨Z3776,(R Z7079 u47 47),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3832,Z7128,(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R Z4817 u78 78),(R Z7834 u47 47),(R Z938 u27 27)⟩,⟨Z1773,(R Z5389 u127 127),Z1773,Z1773⟩,⟨(R u53 Z2725 53),Z6306,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z187 1),(R (R Z4096 u79 79) u112 112),Z7296,(R u1 Z187 1)⟩,⟨Z1117,(R (R Z4927 u79 79) u106 106),Z1117,Z1117⟩,⟨Z1963,(R Z5662 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2936 121),(R Z6638 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4494,Z7434,(R u1 Z392 1)⟩,⟨Z1296,(R Z5066 u112 112),Z1296,Z1296⟩,⟨(R u121 Z2125 121),(R (R Z5780 u106 106) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3386,Z6824,Z3386,Z3386⟩⟩,⟨⟨Z644,(R (R Z4692 u114 114) u127 127),Z7644,Z644⟩,⟨(R Z1499 u125 125),Z5247,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2342 u125 125),Z6002,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3613,Z6976,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R Z7163 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4848 u78 78) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),(R (R Z5412 u120 120) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),Z6382,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z251,(R Z4164 u112 112),Z7330,Z251⟩,⟨Z1141,(R Z4974 u79 79),Z1141,Z1141⟩,⟨Z2005,(R Z5693 u114 114),Z2005,Z2005⟩,⟨(R u57 Z3000 57),Z6722,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z456,(R Z4558 u106 106),(R Z7458 u47 47),Z456⟩,⟨Z1337,(R Z5135 u124 124),Z1337,Z1337⟩,⟨(R Z2212 u47 47),(R (R Z5804 u114 114) u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3458,Z6856,Z3458,Z3458⟩⟩,⟨⟨Z669,(R (R Z4734 u78 78) u79 79),Z7688,Z669⟩,⟨(R u126 Z1544 126),(R Z5278 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6070,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3684,(R Z7018 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3996 u78 78),Z7196,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4869 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),(R Z5542 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2808 53),Z6466,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z306,(R Z4239 u120 120),Z7360,Z306⟩,⟨Z1179,(R (R Z5009 u79 79) u124 124),Z1179,Z1179⟩,⟨Z2026,(R Z5722 u124 124),Z2026,Z2026⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6749,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4588 u106 106) u127 127),(R Z7486 u47 47),(R u91 Z529 91)⟩,⟨(R u91 Z1386 91),(R Z5166 u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2239,(R (R Z5834 u120 120) u127 127),Z2239,Z2239⟩,⟨Z3500,Z6902,Z3500,Z3500⟩⟩,⟨⟨(R Z729 u47 47),(R Z4757 u78 78),(R Z7756 u47 47),(R Z729 u47 47)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5304 u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2634,Z6146,Z2634,Z2634⟩,⟨Z3738,Z7058,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4038 u78 78) u124 124),(R Z7261 u46 46),(R u68 Z164 68)⟩,⟨Z1090,(R (R Z4889 u78 78) u114 114),Z1090,Z1090⟩,⟨(R u117 Z1913 117),(R Z5563 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2885 u64 64),Z6550,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4303 u124 124),Z7399,(R u4 Z347 4)⟩,⟨(R Z1231 u120 120),(R (R Z5033 u79 79) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2057,(R (R Z5758 u106 106) u124 124),Z2057,Z2057⟩,⟨Z3331,Z6787,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4651 u112 112) u114 114),(R Z7542 u46 46),(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5189 u120 120) u127 127),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z5863 u120 120) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3566,Z6927,Z3566,Z3566⟩⟩,⟨⟨Z864,(R (R Z4783 u78 78) u127 127),(R Z7794 u47 47),Z864⟩,⟨(R u65 Z1698 65),(R Z5362 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,Z6226,Z2672,Z2672⟩,⟨Z3783,Z7087,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R Z7134 u47 47),(R u65 Z24 65)⟩,⟨(R u91 Z952 91),(R Z4821 u78 78),(R Z7840 u47 47),(R u91 Z952 91)⟩,⟨Z1788,(R Z5396 u127 127),Z1788,Z1788⟩,⟨(R u53 Z2729 53),Z6326,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4108 u79 79) u120 120),Z7300,(R u65 Z208 65)⟩,⟨Z1121,(R Z4938 u79 79),Z1121,Z1121⟩,⟨Z1968,(R Z5667 u106 106),Z1968,Z1968⟩,⟨(R u121 Z2943 121),(R Z6658 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4509 u127 127),Z7439,(R u65 Z421 65)⟩,⟨Z1305,(R Z5084 u120 120),Z1305,Z1305⟩,⟨Z2138,(R (R (R Z5787 u106 106) u124 124) u127 127),Z2138,Z2138⟩,⟨Z3417,Z6829,Z3417,Z3417⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4705 u127 127),Z7650,(R (R Z648 u78 78) u79 79)⟩,⟨Z1508,(R Z5254 u120 120),Z1508,Z1508⟩,⟨(R Z2347 u125 125),(R Z6018 u47 47),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3641,(R Z6988 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R Z7170 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4853 u78 78) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),(R Z5522 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2753,Z6406,Z2753,Z2753⟩⟩,⟨⟨(R Z275 u78 78),(R Z4174 u120 120),(R Z7339 u46 46),(R Z275 u78 78)⟩,⟨Z1155,(R Z4991 u79 79),Z1155,Z1155⟩,⟨Z2010,(R Z5698 u120 120),Z2010,Z2010⟩,⟨(R u57 Z3011 57),Z6733,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4565 u106 106) u114 114),Z7468,(R Z487 u78 78)⟩,⟨(R u91 Z1368 91),(R Z5148 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2222,(R (R Z5815 u124 124) u127 127),Z2222,Z2222⟩,⟨Z3469,Z6864,Z3469,Z3469⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4740 u78 78) u79 79),Z7718,(R Z677 u46 46)⟩,⟨Z1569,(R Z5288 u120 120),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6086 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3707,(R Z7027 u46 46),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4012 u78 78) u106 106),Z7200,(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),(R (R Z4873 u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R Z5546 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2819 53),Z6486,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4252 u127 127),(R Z7367 u47 47),(R Z328 u79 79)⟩,⟨Z1186,(R (R (R Z5015 u79 79) u106 106) u114 114),Z1186,Z1186⟩,⟨Z2030,(R (R Z5735 u112 112) u124 124),Z2030,Z2030⟩,⟨(R u128 (R u126 Z3198 126) 128),Z6767,(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4607 u120 120),Z7507,(R u4 Z548 4)⟩,⟨(R u91 Z1391 91),(R (R Z5172 u112 112) u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2243,(R (R (R Z5840 u112 112) u114 114) u124 124),Z2243,Z2243⟩,⟨Z3527,Z6908,Z3527,Z3527⟩⟩,⟨⟨Z765,(R (R Z4761 u78 78) u112 112),Z7761,Z765⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5311 u124 124) u127 127),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2649,Z6170,Z2649,Z2649⟩,⟨Z3758,Z7066,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4047 u78 78) u127 127),(R Z7269 u47 47),(R u68 Z168 68)⟩,⟨Z1100,(R (R Z4894 u78 78) u120 120),Z1100,Z1100⟩,⟨Z1925,(R (R Z5568 u112 112) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2918 57),Z6570,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4396 u112 112),(R Z7407 u46 46),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5039 u79 79) u112 112) u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2079 u120 120),(R (R Z5765 u106 106) u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3351,Z6791,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4657 u112 112) u120 120),(R Z7557 u46 46),(R u68 Z587 68)⟩,⟨Z1470,(R Z5202 u114 114),Z1470,Z1470⟩,⟨Z2295,Z5954,Z2295,Z2295⟩,⟨Z3585,Z6934,Z3585,Z3585⟩⟩,⟨⟨Z888,(R (R Z4789 u78 78) u106 106),Z7806,Z888⟩,⟨Z1718,(R Z5370 u124 124),Z1718,Z1718⟩,⟨Z2679,Z6250,Z2679,Z2679⟩,⟨Z3789,Z7098,Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30821 ok30821)
