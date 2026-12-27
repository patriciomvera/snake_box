import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s37677 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277089) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 1144052852273938437) (lf 3288670247) (lf 3288670247)) (node (lf 1153024871049330848) (lf 140752723230734) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 66528037642341) (lf 1153043560330412052) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1646737) (lf 3342685) (lf 1646737) (lf 1646737)) (node (lf 34637770743823) (lf 113263388508236) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132458639373) (lf 124805576359972) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 8191147090228696973344) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187981) (lf 12080701492) (lf 1187981) (lf 1187981)) (node (lf 101716973740181) (lf 1035945568885194782) (lf 101716973740181) (lf 101716973740181)) (node (lf 16376168596) (lf 140753059471464) (lf 16376168596) (lf 16376168596)) (node (lf 8523800679) (lf 1153043562209460272) (lf 8523800679) (lf 8523800679))) (node (node (lf 52229017165839) (lf 1080959577006932014) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399648923) (lf 9371954909019137376334) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364353055) (lf 6936723447322287325198) (lf 69825364353055) (lf 69825364353055)) (lf 1153061708849987774))) (node (node (node (lf 1335431) (lf 3457327) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 16912449566) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 1022439171136667668) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117020816129196200) (lf 8560009908611962896406) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 139651802185806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879339945998) (lf 1022435874480783408) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577312605488510992432) (lf 1153040262600785952) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 15435874309) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308711) (lf 8264952087519248678956) (lf 12819308711) (lf 12819308711)) (node (lf 135804653068439) (lf 1153009474932572172) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466164280) (lf 140750105575484) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297054836638023696) (lf 1080966174076698682) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 139100906021045) (lf 1135033558256894052) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555800609) (lf 7969849201842958352398) (lf 53332555800609) (lf 53332555800609)) (lf 17249050849))) (node (node (node (lf 1351813) (lf 3473723) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 102266258800686) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286983) (lf 1022405086678351898) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 1153025968278323222) (lf 1958059) (lf 1958059))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702697) (lf 16643981412) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491791) (lf 972880880249536572) (lf 131406606491791) (lf 131406606491791)) (node (lf 974965) (lf 7010609514903689986084) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 17046757502) (lf 3825410071) (lf 3825410071)) (node (lf 1107986675349635222) (lf 9150548926545760272430) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12691900407449987383320) (lf 5534689832924518449166) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9445854497302812229816) (lf 1153049062452035672) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8338730055520019054755) (lf 1035941172919189582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564847) (lf 1022408384273760268) (lf 1564847) (lf 1564847)) (node (lf 811075) (lf 6789077440436839301140) (lf 811075) (lf 811075)) (lf 3293449))) (node (node (node (lf 598033) (lf 3457357) (lf 598033) (lf 598033)) (node (lf 130304007577765) (lf 12080414772) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 1022420480244023328) (lf 5302231115) (lf 5302231115)) (node (lf 16980517101) (lf 8191147086930162090010) (lf 16980517101) (lf 16980517101))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12148170899) (lf 1135001672419213342) (lf 12148170899) (lf 12148170899)) (node (lf 16175079569) (lf 124807723843652) (lf 16175079569) (lf 16175079569)) (node (lf 8389599349) (lf 1153024869840420902) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563942553) (lf 837764097616855084) (lf 14563942553) (lf 14563942553)) (node (lf 2039993) (lf 9150620987438333214772) (lf 2039993) (lf 2039993)) (node (lf 14899822746) (lf 7969687072256372719630) (lf 14899822746) (lf 14899822746)) (lf 140754468897004)) (node (node (lf 56628003282983) (lf 1144037459580928096) (lf 56628003282983) (lf 56628003282983)) (node (lf 17248542881) (lf 1022405085873045518) (lf 17248542881) (lf 17248542881)) (node (lf 131407277777063) (lf 6789194534027151147028) (lf 131407277777063) (lf 131407277777063)) (lf 3293461)))) (node (node (node (node (lf 155659) (lf 3260709) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 11543085086) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 1022405086275698708) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 7010456384819777716246) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793767374980) (lf 3490145) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 126457528238156) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980293) (lf 1022418281623388198) (lf 13758980293) (lf 13758980293)) (node (lf 16175194287) (lf 8560118000500578123808) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 13825064965) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 1144031961552699422) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 8190993956846249820172) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 1153024871048380472) (lf 16712130791) (lf 16712130791))) (node (node (lf 52228882915351) (lf 837768495663366196) (lf 52228882915351) (lf 52228882915351)) (node (lf 855787295844221098) (lf 9372081009808703979598) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025162959) (lf 6936768483318561112078) (lf 123710025162959) (lf 123710025162959)) (lf 141304359002353))) (node (node (node (lf 1597579) (lf 3424565) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 102266124582956) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821735768159698950) (lf 1022405086409916438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 892971) (lf 7010555464011580047382) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 3441003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 131955757547606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972619) (lf 140752723509296) (lf 14966972619) (lf 14966972619)) (node (lf 16175194345) (lf 1153049058693939232) (lf 16175194345) (lf 16175194345))) (node (node (lf 810731505810817156) (lf 16107217008) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405095) (lf 9371783753541599313964) (lf 16577405095) (lf 16577405095)) (node (lf 1108007568621101206) (lf 1153018271025725452) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775456441) (lf 1153040264614051902) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10625756950164884619280) (lf 963882479369502796) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 16980091053) (lf 1144050653250650212) (lf 16980091053) (lf 16980091053)) (node (lf 15101321433) (lf 1153025967741452302) (lf 15101321433) (lf 15101321433)) (lf 17248952545))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 123156980039726) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 1022424877887946778) (lf 7047159881) (lf 7047159881)) (node (lf 1071986468854513834) (lf 999881586957320214) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 43433863553039) (lf 3449251) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 136354877866086) (lf 11879686289) (lf 11879686289)) (node (lf 16174932173) (lf 999902478013808700) (lf 16174932173) (lf 16174932173)) (node (lf 974899) (lf 1153025969217847332) (lf 974899) (lf 974899))) (node (node (lf 5972893717) (lf 113258623778846) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119913) (lf 8855473078959908634670) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564384921) (lf 8559955861018387841038) (lf 14564384921) (lf 14564384921)) (lf 1024123)) (node (node (lf 88255274378863047984037892) (lf 1135020364721520718) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 1022420478901846028) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 6493974571253223391252) (lf 1859747) (lf 1859747)) (lf 3244301))) (node (node (node (lf 79791760605869320014184452) (lf 3490127) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 138550545711156) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980291) (lf 1022435873407041568) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 7969849208440028119066) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 3506559) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 1135006070465789982) (lf 12550824099) (lf 12550824099)) (node (lf 1080987069697327248) (lf 124807858061382) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8389566517) (lf 1153049059096592422) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270031589404983306) (lf 94566926286892) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416622745) (lf 8855364999165921312826) (lf 12416622745) (lf 12416622745)) (node (lf 191321466445900) (lf 6493974567954688507918) (lf 191321466445900) (lf 191321466445900)) (lf 139104597409980)) (node (node (lf 10847144907794660253702) (lf 136348368306276) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12685025441) (lf 1022413881966198798) (lf 12685025441) (lf 12685025441)) (node (lf 131407143297191) (lf 7010591491709087449108) (lf 131407143297191) (lf 131407143297191)) (lf 3227927)))) (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 13690830878) (lf 7046897705) (lf 7046897705)) (node (lf 11953940559313576148996) (lf 1022418280415428628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 1153006177068728342) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3424613) (lf 2885787659) (lf 2885787659)) (node (lf 97318524477583) (lf 139651667968076) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758931085) (lf 1022435873809694758) (lf 13758931085) (lf 13758931085)) (node (lf 17114718415) (lf 1153024869437767712) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 14362001413) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 1144037459110920222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 7305577262904345001996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 1153040264211398712) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636696838159) (lf 98962757812231) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548349) (lf 1035945568885309526) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 1153018271159943182) (lf 17114587351) (lf 17114587351)) (lf 17249067257))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 123156845821996) (lf 11611234467) (lf 11611234467)) (node (lf 127008023109831) (lf 1022421579084578838) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 1153022669743390742) (lf 614443) (lf 614443))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695688745) (lf 15033204832) (lf 62125695688745) (lf 62125695688745)) (node (lf 13893165199) (lf 1022424879901212728) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 7010555471708161441828) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256777027746147745798) (lf 16643981319) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 9372080991117006307372) (lf 12013854871) (lf 12013854871)) (node (lf 53332287348809) (lf 1153022669072302092) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641238713) (lf 1153049060707205182) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123156108083344) (lf 1080976069681348684) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576082975) (lf 9372081023002843512934) (lf 34638576082975) (lf 34638576082975)) (node (lf 141302345490593) (lf 972855591012335630) (lf 141302345490593) (lf 141302345490593)) (lf 3260675))) (node (node (node (lf 1237127) (lf 3293509) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 136351119769646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 1022439171539320858) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 6493974574551758274586) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370651179753903570950) (lf 3375485) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8855234388183685070992) (lf 138554572243056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16175079631) (lf 140752723607612) (lf 16175079631) (lf 16175079631)) (node (lf 2023669) (lf 1153043561404153892) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 123154228576286) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 8486511179185817124916) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711950553) (lf 6493929531958414721038) (lf 16711950553) (lf 16711950553)) (lf 68727329235005)) (node (node (lf 99517413499043) (lf 1035945570965700694) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819341489) (lf 1022435872064864268) (lf 12819341489) (lf 12819341489)) (node (lf 107598678058756990325784612) (lf 1153009475469443092) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3211535))) (node (node (node (lf 1384583) (lf 3211609) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 117660227125306) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695947) (lf 140752723378208) (lf 1695947) (lf 1695947)) (node (lf 8523751535) (lf 6493992592248802672672) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 1105950) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 1135009369000722462) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443449541) (lf 1022439175700070488) (lf 16443449541) (lf 16443449541)) (node (lf 16712114357) (lf 1153022671488221232) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454295) (lf 1135001673023848492) (lf 18144022454295) (lf 18144022454295)) (node (lf 1531963) (lf 1144016568390025274) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 720654011879129102) (lf 69825498701911) (lf 69825498701911)) (lf 14093884496544902398014)) (node (node (lf 15503532199) (lf 139647037456484) (lf 15503532199) (lf 15503532199)) (node (lf 17248493745) (lf 1022424877082640398) (lf 17248493745) (lf 17248493745)) (node (lf 8781695141208057757862) (lf 846758099980615700) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162395)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 819230) (lf 15637749927) (lf 15637749927)) (node (lf 918844288368394372) (lf 1022424877485293588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136905372803241) (lf 7010483406417541988374) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 3408231) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904807) (lf 126457662455886) (lf 105015105904807) (lf 105015105904807)) (node (lf 1695823) (lf 1022418282294476848) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 8560145022098342395936) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 15033491552) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 1117019159478976542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 1153003977374351372) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023639) (lf 1153029269363392572) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572614550798350) (lf 1144013270325116980) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723570810925) (lf 8855473106447699329120) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 846754801445732366) (lf 1843297) (lf 1843297)) (lf 141304224751841))) (node (node (node (lf 303109) (lf 3326265) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 136350985551916) (lf 12550791339) (lf 12550791339)) (node (lf 8486466157489772093574) (lf 124804636835862) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 7969849206241004863510) (lf 1941707) (lf 1941707))) (node (node (lf 112711552835723) (lf 3457393) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124826914795094032) (lf 138553498501216) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609439695047) (lf 140752723574840) (lf 122609439695047) (lf 122609439695047)) (node (lf 17248952553) (lf 7010591500505180471332) (lf 17248952553) (lf 17248952553))) (node (node (lf 963853893275631750) (lf 16912449543) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577257623) (lf 8264979110216524578862) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769369) (lf 1153030365653811212) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956054201) (lf 1153043563685855302) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3422871587) (lf 963883578881130574) (lf 3422871587) (lf 3422871587)) (node (lf 1432213954964602910) (lf 1022399588180606988) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 17248821409) (lf 140747018567694) (lf 17248821409) (lf 17248821409)) (lf 3178761))) (node (node (node (lf 204807) (lf 3227975) (lf 204807) (lf 204807)) (node (lf 103915460059301) (lf 112162266251316) (lf 103915460059301) (lf 103915460059301)) (node (lf 1777865) (lf 1022408385615937568) (lf 1777865) (lf 1777865)) (node (lf 7315693613) (lf 8191075029336124031002) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198713999) (lf 3473789) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959840787) (lf 139654889193596) (lf 3959840787) (lf 3959840787)) (node (lf 16175079629) (lf 1044959920871243838) (lf 16175079629) (lf 16175079629)) (node (lf 2023603) (lf 8560081975002093977638) (lf 2023603) (lf 2023603))) (node (node (lf 10805780629) (lf 139646903238686) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 1035926877187637300) (lf 12416622761) (lf 12416622761)) (node (lf 9150593986187843141784) (lf 8191029986742780477454) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 14020088513050675216444)) (node (node (lf 810740302977712260) (lf 1144031962157006934) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12819308705) (lf 140752723214348) (lf 12819308705) (lf 12819308705)) (node (lf 108203214782563847118798918) (lf 8560027921910960783380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178773))) (node (node (node (lf 1384581) (lf 3342681) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 846766896543399972) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 1153011675298037792) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 11678048302) (lf 11879456911) (lf 11879456911)) (node (lf 64325524299797) (lf 1080977167783411742) (lf 64325524299797) (lf 64325524299797)) (node (lf 16376332484) (lf 127558583386204) (lf 16376332484) (lf 16376332484)) (node (lf 2023543) (lf 1153029268558086192) (lf 2023543) (lf 2023543))) (node (node (lf 18144022421519) (lf 918829990421299246) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550600218) (lf 1135019264605716556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701855) (lf 6493992582353198022670) (lf 69825498701855) (lf 69825498701855)) (lf 141304358756543)) (node (node (lf 15503581351) (lf 1135039056419192944) (lf 15503581351) (lf 15503581351)) (node (lf 1153025970829459632) (lf 1022439170734014478) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 66527500755045) (lf 1153029266679037972) (lf 66527500755045) (lf 66527500755045)) (lf 3490079))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 1144052852743716988) (lf 3825541159) (lf 3825541159)) (node (lf 1597507) (lf 140747018821646) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 1153049057888632852) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1384601) (lf 3318163) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 117661435084876) (lf 34637770711055) (lf 34637770711055)) (node (lf 59929625468941) (lf 1044959919126413348) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194343) (lf 8560081971703559094304) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 12483354682) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995733) (lf 1080981565829988382) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 5534662810227242549260) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 1153049059767681072) (lf 8523800663) (lf 8523800663))) (node (node (lf 52231030448159) (lf 1116988374025961518) (lf 52231030448159) (lf 52231030448159)) (node (lf 103916399583387) (lf 8855473096552094679118) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321431) (lf 8560036925811680657422) (lf 15101321431) (lf 15101321431)) (lf 1153061708313116862))) (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 17046683678) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 1044959918052671508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579047833768) (lf 1153009475603660822) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 123159664394326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879339913230) (lf 124806381666352) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171696) (lf 999887084515459104) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1243022086067363844) (lf 15436128358) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12819308695) (lf 9150395803058917769260) (lf 12819308695) (lf 12819308695)) (node (lf 135804116066455) (lf 7305649320498383061004) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466033208) (lf 1153043563014766652) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10625756950164884619280) (lf 1116994971095728186) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100906021037) (lf 1144040757645852772) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401457348696) (lf 855762000700489742) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141303956250849))) (node (node (node (lf 1613957) (lf 3522875) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 112161863598126) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 1022407285701640218) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 1153029266813255702) (lf 1859787) (lf 1859787))) (node (node (lf 918828891447050372) (lf 3375481) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702673) (lf 16912449636) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 1022435875286089788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 846766896073637924) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 95666437472286) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287171734) (lf 8486511175887282241582) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101272279) (lf 6124985643284297842702) (lf 15101272279) (lf 15101272279)) (node (lf 9187586568371679461560) (lf 140752387293276) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1351717) (lf 1080977169192976462) (lf 1351717) (lf 1351717)) (node (lf 2089151) (lf 1022413881831981068) (lf 2089151) (lf 2089151)) (node (lf 811043) (lf 7010438369321756573716) (lf 811043) (lf 811043)) (lf 3326217))) (node (node (node (lf 335897) (lf 3359055) (lf 335897) (lf 335897)) (node (lf 103915728511117) (lf 126455917625396) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996995) (lf 1022421579755667488) (lf 5167996995) (lf 5167996995)) (node (lf 16175177933) (lf 1153018271965249562) (lf 16175177933) (lf 16175177933))) (node (node (lf 927837190414786694) (lf 3408255) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1532083) (lf 837768490630152222) (lf 1532083) (lf 1532083)) (node (lf 1080987069697327304) (lf 1044959921273897028) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8121131109) (lf 1153025969352065062) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139161) (lf 918828890909671468) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 9150666023434607001652) (lf 16711622825) (lf 16711622825)) (node (lf 1654938) (lf 693632414114856974) (lf 1654938) (lf 1654938)) (lf 1153060609204256956)) (node (node (lf 10846892702916925472774) (lf 126452763508836) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12685090993) (lf 1022407284896333838) (lf 12685090993) (lf 12685090993)) (node (lf 135805324288199) (lf 6936768486617095995412) (lf 135805324288199) (lf 135805324288199)) (lf 3326229)))) (node (node (node (node (lf 286731) (lf 3309861) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 11677319198) (lf 7046766629) (lf 7046766629)) (node (lf 1017924579749298371) (lf 1022407285298987028) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 108807456308923179341512744) (lf 7969687076654419230742) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 97318524510375) (lf 131955086458956) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980237) (lf 846767996055027750) (lf 13758980237) (lf 13758980237)) (node (lf 17114718439) (lf 1153022670414479392) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 13825515598) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 1035951066443415582) (lf 101716973625493) (lf 101716973625493)) (node (lf 47834326425623) (lf 8559928838321111941132) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 855785090444673080) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636696870927) (lf 918833288956182580) (lf 34636696870927) (lf 34636696870927)) (node (lf 855787295844221082) (lf 8855446079352376918102) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862871) (lf 7010555459613533536270) (lf 140202833862871) (lf 140202833862871)) (lf 17249067261))) (node (node (node (lf 1335443) (lf 3473717) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 112161729380396) (lf 3959791659) (lf 3959791659)) (node (lf 118211393151171) (lf 1022408384944848918) (lf 118211393151171) (lf 118211393151171)) (node (lf 909411) (lf 8191147084731138834454) (lf 909411) (lf 909411))) (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 136353804124246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13893197967) (lf 846777891659677752) (lf 13893197967) (lf 13893197967)) (node (lf 132507192074417) (lf 1153012775078117412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 16107044871) (lf 1237015) (lf 1237015)) (node (lf 16577405079) (lf 9298167914032467279916) (lf 16577405079) (lf 16577405079)) (node (lf 1108004270018969750) (lf 7305739392490930634764) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956283625) (lf 140750239793214) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1297089471455625232) (lf 1008918475643289676) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139100905971885) (lf 1144052852273938532) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025179297) (lf 1153029266276384782) (lf 123710025179297) (lf 123710025179297)) (lf 9482770506747171700960))) (node (node (node (lf 319495) (lf 3178821) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 11677761582) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 1022425977399590938) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 140747555438614) (lf 1941613) (lf 1941613))) (node (node (lf 43433863536651) (lf 3473785) (lf 43433863536651) (lf 43433863536651)) (node (lf 16174686381) (lf 138553901154406) (lf 16174686381) (lf 16174686381)) (node (lf 13893214353) (lf 1044938474623098940) (lf 13893214353) (lf 13893214353)) (node (lf 811059) (lf 8560181053094384680996) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 113258757996574) (lf 3825475609) (lf 3825475609)) (node (lf 66524279119897) (lf 9372080992216517935150) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509769) (lf 1153002877996924942) (lf 123709622509769) (lf 123709622509769)) (lf 1040507)) (node (node (lf 88255274414891845003001860) (lf 1144027563976278094) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866543) (lf 1022421578413490188) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 6789122476433113088020) (lf 57731139018789) (lf 57731139018789)) (lf 3260685))) (node (node (node (lf 1106053) (lf 3162451) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 139650057355316) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 124805307924512) (lf 1679563) (lf 1679563)) (node (lf 15906480301) (lf 8191210137324945391642) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731791) (lf 3539327) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 927843783054671902) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069697294480) (lf 1022439174492110918) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7852564533) (lf 6936804530807277813808) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627475) (lf 1035922481221517356) (lf 12550627475) (lf 12550627475)) (node (lf 16711622837) (lf 8855446063959214129210) (lf 16711622837) (lf 16711622837)) (node (lf 191323345494092) (lf 6936696425724523053070) (lf 191323345494092) (lf 191323345494092)) (lf 2089087)) (node (node (lf 10847144907794593103878) (lf 136347495727111) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17248526513) (lf 1022418280012775438) (lf 17248526513) (lf 17248526513)) (node (lf 135805189808295) (lf 828743701471100948) (lf 135805189808295) (lf 135805189808295)) (lf 3277079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 13825064990) (lf 11342766245) (lf 11342766245)) (node (lf 11953940561512599404548) (lf 846758100450377748) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789404841) (lf 6493974572352735019030) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033271307) (lf 3457381) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221927) (lf 117661569302606) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480269) (lf 124805710577702) (lf 15906480269) (lf 15906480269)) (node (lf 17114718383) (lf 7969849211738563002400) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 14362386518) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 126450683117598) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 1153002877862707212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2089207) (lf 140749837140024) (lf 2089207) (lf 2089207))) (node (node (lf 52228882882575) (lf 1080962875541815348) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504365) (lf 9372026971011221946454) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587343) (lf 828740402936217614) (lf 17114587343) (lf 17114587343)) (lf 141304358904033))) (node (node (node (lf 1089541) (lf 3227961) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 11543543852) (lf 12550774955) (lf 12550774955)) (node (lf 7896134315035445444742) (lf 1022424877619511318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 846759199492243478) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887797121270128132100) (lf 3375473) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62125695688721) (lf 126458870415456) (lf 62125695688721) (lf 62125695688721)) (node (lf 16040845519) (lf 1022435875017654328) (lf 16040845519) (lf 16040845519)) (node (lf 132507057856689) (lf 8560081973902582349860) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256777031044749778950) (lf 16644104312) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819161239) (lf 810743597149618222) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769431) (lf 1153024868095590412) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641107641) (lf 1153043563551637572) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1335331) (lf 1117004866700378188) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 9372081032898448162936) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248821465) (lf 1153040261392826382) (lf 17248821465) (lf 17248821465)) (lf 3416479))) (node (node (node (lf 1368199) (lf 3342661) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 138550143057966) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646789) (lf 1044959918455324698) (lf 1646789) (lf 1646789)) (node (lf 7584194605) (lf 7010483408616565243930) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 139654083887216) (lf 1466419) (lf 1466419)) (node (lf 16174932113) (lf 140750105829436) (lf 16174932113) (lf 16174932113)) (node (lf 2007267) (lf 1153049058962374692) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 8926298142) (lf 10805780631) (lf 10805780631)) (node (lf 1405189058262794264) (lf 8855446060660679245876) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101272217) (lf 6936651389728249266190) (lf 15101272217) (lf 15101272217)) (lf 68726792364093)) (node (node (lf 99517413531813) (lf 1080981567239487574) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819341473) (lf 124803965747212) (lf 12819341473) (lf 12819341473)) (node (lf 107598678076771388835266596) (lf 6493992585651732906004) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244303))) (node (node (node (lf 1646727) (lf 3227993) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 123157785346106) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893197963) (lf 1022408385884373028) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 6789140497428692369440) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288604689) (lf 11543814188) (lf 3288604689) (lf 3288604689)) (node (lf 31339638464533) (lf 963883575726948382) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564237461) (lf 1044959922616074328) (lf 14564237461) (lf 14564237461)) (node (lf 2072821) (lf 1153024870511509552) (lf 2072821) (lf 2072821))) (node (node (lf 18144022454287) (lf 1144008872278605868) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638710399003) (lf 9372026955618059157562) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690001951) (lf 8191075022739054264334) (lf 53332690001951) (lf 53332690001951)) (lf 14093884496544365527102)) (node (node (lf 11745419427) (lf 1080990363332509798) (lf 11745419427) (lf 11745419427)) (node (lf 17248493729) (lf 1022425976594284558) (lf 17248493729) (lf 17248493729)) (node (lf 9076870067985174806694) (lf 1153024868632461332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 15435874334) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 1022425976996937748) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465800) (lf 7969714098252183502870) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11476770955) (lf 3424615) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 131955220676686) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104534087) (lf 846773493613166640) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856913457) (lf 1153025968949411872) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 1089636) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 1144046255204073502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 6493974566855176880140) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 1153030368875036732) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 918836587491065914) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 9372026976508780085344) (lf 12685107381) (lf 12685107381)) (node (lf 53332690051161) (lf 8191201123528620867598) (lf 53332690051161) (lf 53332690051161)) (lf 17249050873))) (node (node (node (lf 565253) (lf 3359035) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 138550008840236) (lf 11745452171) (lf 11745452171)) (node (lf 8486466157489704943750) (lf 1022439171270885398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 855766398747000854) (lf 1941675) (lf 1941675))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914660876304) (lf 139653010145376) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609439694991) (lf 855787289937690684) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175145137) (lf 828752497564123172) (lf 16175145137) (lf 16175145137))) (node (node (lf 1253401) (lf 16912539772) (lf 1253401) (lf 1253401)) (node (lf 855785096216887446) (lf 7896134300734210031662) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12691792317210438467608) (lf 1153040261258608652) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136904835801273) (lf 1153049061244076102) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11208532131) (lf 963883579015348302) (lf 11208532131) (lf 11208532131)) (node (lf 1564859) (lf 1022401787203895308) (lf 1564859) (lf 1564859)) (node (lf 1153045214564909216) (lf 1153043559927758862) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3211529))) (node (node (node (lf 204805) (lf 3260743) (lf 204805) (lf 204805)) (node (lf 95119232770189) (lf 113261777895476) (lf 95119232770189) (lf 95119232770189)) (node (lf 1908937) (lf 1022413883174158368) (lf 1908937) (lf 1908937)) (node (lf 8389501005) (lf 1153009475872096282) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198697611) (lf 3506557) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482931) (lf 810742494416699422) (lf 1482931) (lf 1482931)) (node (lf 15101173905) (lf 140750239850558) (lf 15101173905) (lf 15101173905)) (node (lf 1859763) (lf 1153018272770555942) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 139647037456414) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 1080962874132430900) (lf 16711622837) (lf 16711622837)) (node (lf 14966939803) (lf 1153003977508569102) (lf 14966939803) (lf 14966939803)) (lf 14020088513050138345532)) (node (node (lf 810742502000967812) (lf 123154228609120) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17248542905) (lf 1022398488803180558) (lf 17248542905) (lf 17248542905)) (node (lf 108203214782563847118798886) (lf 1153011674492731412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195157))) (node (node (node (lf 1646725) (lf 3195229) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 136351925076026) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132458688581) (lf 1022420480512458788) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927727) (lf 1153012774809681952) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187983) (lf 12080021509) (lf 1187983) (lf 1187983)) (node (lf 93091568025198314593337380) (lf 1117005965339246622) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14497120404) (lf 17181728860) (lf 14497120404) (lf 14497120404)) (node (lf 8523817079) (lf 1153030368069730352) (lf 8523817079) (lf 8523817079))) (node (node (lf 34636831121431) (lf 95666437914670) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178115550791936065562) (lf 8265105228598277226574) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364418639) (lf 738668410388643854) (lf 69825364418639) (lf 69825364418639)) (lf 140204310388959)) (node (node (lf 8486285992611741450374) (lf 1144046255673950320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1153025970829459616) (lf 1044913185855660046) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 57731273498665) (lf 8560181044298291658772) (lf 57731273498665) (lf 57731273498665)) (lf 3178785))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 1144052852273938439) (lf 7046766631) (lf 7046766631)) (node (lf 4765294659) (lf 1022399588717477908) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738601) (lf 5903651740395191353366) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646745) (lf 3375457) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 123158993305676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601153092) (lf 140752723410980) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114734831) (lf 1153018272367902752) (lf 17114734831) (lf 17114734831))) (node (node (lf 1319057) (lf 13690830855) (lf 1319057) (lf 1319057)) (node (lf 99517816152213) (lf 1117010363385823262) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 5903597691702104670220) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 7010609525898806263864) (lf 7986798679) (lf 7986798679))) (node (node (lf 17044242358287) (lf 1135002772535476270) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911276699) (lf 9371981930616901648462) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321423) (lf 1153012773601722382) (lf 15101321423) (lf 15101321423)) (lf 1148553160883421374))) (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 95669054717996) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 140752723279892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621220008) (lf 1153011674626949142) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 11476885643) (lf 3359083) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 14362116182) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644899552838074382) (lf 1022439173015715888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792662138928) (lf 140748226527264) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12147925139) (lf 15435874311) (lf 12147925139) (lf 12147925139)) (node (lf 16577454265) (lf 9371756731943835041836) (lf 16577454265) (lf 16577454265)) (node (lf 1108007568621101254) (lf 1153011673955860492) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 141303956299993) (lf 1153049060572987452) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1297089471455674392) (lf 1144016568860000314) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12685058221) (lf 1135039055815114852) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517664) (lf 8191210130727875624974) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 17249018097))) (node (node (node (lf 1105927) (lf 3162431) (lf 1105927) (lf 1105927)) (node (lf 33538124898341) (lf 113261375242286) (lf 33538124898341) (lf 33538124898341)) (node (lf 5973286981) (lf 1022408385213284378) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 1153030366324899862) (lf 1859755) (lf 1859755))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686383) (lf 17046683748) (lf 16174686383) (lf 16174686383)) (node (lf 13893214409) (lf 103360737542204) (lf 13893214409) (lf 13893214409)) (node (lf 958515) (lf 1153024869706203172) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 102263507337246) (lf 2214797333) (lf 2214797333)) (node (lf 1107989973884518550) (lf 8855446057362144362542) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14564384969) (lf 6493920524759159963662) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302006923448) (lf 140753058463836) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 55528894341157) (lf 1080977169327194190) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 1022418279878557708) (lf 17114325167) (lf 17114325167)) (node (lf 1892579) (lf 1153003977911222292) (lf 1892579) (lf 1892579)) (lf 3178765))) (node (node (node (lf 598041) (lf 3440975) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 131953475846196) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167996939) (lf 1022424878290599968) (lf 5167996939) (lf 5167996939)) (node (lf 16175177901) (lf 1153022670011826202) (lf 16175177901) (lf 16175177901))) (node (node (lf 927837190347636870) (lf 3441023) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1466531) (lf 1008905279020367902) (lf 1466531) (lf 1466531)) (node (lf 1008919579920498832) (lf 140752723673156) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8121131061) (lf 1153040263003439142) (lf 8121131061) (lf 8121131061))) (node (node (lf 7969822190145161576596) (lf 927836090164428844) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 9372080995515052818484) (lf 16711622809) (lf 16711622809)) (node (lf 14899822746) (lf 8191048001141289992206) (lf 14899822746) (lf 14899822746)) (lf 140754468896956)) (node (node (lf 88859811084653856798556166) (lf 126452897726564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685090977) (lf 1022408384407977998) (lf 12685090977) (lf 12685090977)) (node (lf 135805324288167) (lf 7010555462912068419604) (lf 135805324288167) (lf 135805324288167)) (lf 3162391)))) (node (node (node (node (lf 548875) (lf 3326245) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 12080021534) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 1022408384810631188) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 693636812161368086) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1006739467) (lf 3375461) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 136353133035596) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 1022424878693253158) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 846764697050382368) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 13825064967) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 1080987063388209182) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641372183) (lf 1152999579327774732) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040055) (lf 1153025970560024632) (lf 2040055) (lf 2040055))) (node (node (lf 52228882915343) (lf 927840488210939956) (lf 52228882915343) (lf 52228882915343)) (node (lf 846779546229620890) (lf 9298167937122211463254) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 140202833862863) (lf 8191147080333092323342) (lf 140202833862863) (lf 140202833862863)) (lf 141304358969585))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 113261241024556) (lf 3959808043) (lf 3959808043)) (node (lf 127007486173379) (lf 1022418280549646358) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 1153018271696814102) (lf 909355) (lf 909355))) (node (node (lf 42334217707533) (lf 3506539) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1022420481854636088) (lf 14966972615) (lf 14966972615)) (node (lf 17248952559) (lf 6789194542823244169252) (lf 17248952559) (lf 17248952559))) (node (node (lf 10256524826167014998022) (lf 16107233392) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819259559) (lf 9371954890327439704108) (lf 12819259559) (lf 12819259559)) (node (lf 1108007568553853078) (lf 828739303424589836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283609) (lf 8560289153779092930622) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15100813465) (lf 112159112331340) (lf 15100813465) (lf 15100813465)) (node (lf 1135011022429913260) (lf 9298276032309361573990) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17248821471) (lf 8560181040999756775438) (lf 17248821471) (lf 17248821471)) (lf 3162371))) (node (node (node (lf 581639) (lf 3195205) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 126455514972206) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646791) (lf 1022435873004388378) (lf 1646791) (lf 1646791)) (node (lf 7584194661) (lf 1153043560464629782) (lf 7584194661) (lf 7584194661))) (node (node (lf 43433863667727) (lf 3187075) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 139653412798566) (lf 16174686377) (lf 16174686377)) (node (lf 15101190345) (lf 1044959920737026108) (lf 15101190345) (lf 15101190345)) (node (lf 679987) (lf 1153040262869221412) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 117656670355486) (lf 5972959257) (lf 5972959257)) (node (lf 1405154423310975000) (lf 8264979113515059462196) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136904298930391) (lf 5682272792713718054926) (lf 136904298930391) (lf 136904298930391)) (lf 1007675)) (node (node (lf 88255274414894044227608580) (lf 1144027564110495822) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 1022424876948422668) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 6936696429023057936404) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293453))) (node (node (node (lf 1187975) (lf 3424599) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 112162668904506) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 1022439171941974048) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1153025968546758682) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 245765) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 1008908577555300382) (lf 1482805) (lf 1482805)) (node (lf 1080987069563076752) (lf 1044959921408114758) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16980582645) (lf 7010591507102250238000) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627467) (lf 1080958477495304236) (lf 12550627467) (lf 12550627467)) (node (lf 16711622825) (lf 9298167921729048674362) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 7010483402019495477262) (lf 1826911) (lf 1826911)) (lf 14093884496544902529118)) (node (node (lf 11342766243) (lf 138547391594596) (lf 11342766243) (lf 11342766243)) (node (lf 17248526497) (lf 846754801915494414) (lf 17248526497) (lf 17248526497)) (node (lf 9076870068535266394310) (lf 1153022669609173012) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293463)))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 14362001438) (lf 11879653543) (lf 11879653543)) (node (lf 13758931139) (lf 1022420479438716948) (lf 13758931139) (lf 13758931139)) (node (lf 136904835915945) (lf 6789122477532624715798) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812062219) (lf 3539301) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 123159127523406) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 1044959919260631078) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040714415) (lf 855771896305139744) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 14362001415) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 136347495727134) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 5903633720499123699724) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 1153043562746331192) (lf 16577781975) (lf 16577781975))) (node (node (lf 52231030431767) (lf 1116991672560844852) (lf 52231030431767) (lf 52231030431767)) (node (lf 68723570860085) (lf 1035951066443448416) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579599) (lf 8560117990604973473806) (lf 140202699579599) (lf 140202699579599)) (lf 17249067249))) (node (node (node (lf 106501) (lf 3277113) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 126455380754476) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 1022425977131155478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 8191201127926667378710) (lf 1958125) (lf 1958125))) (node (node (lf 9887797121270329483268) (lf 3408241) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966972559) (lf 124806918537272) (lf 14966972559) (lf 14966972559)) (node (lf 17248952557) (lf 1153018272636338212) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429659287) (lf 16912449541) (lf 14429659287) (lf 14429659287)) (node (lf 16577454247) (lf 9150395804158429397038) (lf 16577454247) (lf 16577454247)) (node (lf 66526426882121) (lf 1153025967607234572) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185305) (lf 1153040265150922822) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2617548835) (lf 1135019265209892940) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705567) (lf 1022395190134030348) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272225) (lf 999877188910809102) (lf 15101272225) (lf 15101272225)) (lf 3514795))) (node (node (node (lf 1630343) (lf 3162439) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 139649654702126) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 140752723329050) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 7969714100451206758426) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723245044522893318) (lf 3416479) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (node (lf 15101173961) (lf 1022424880303865918) (lf 15101173961) (lf 15101173961)) (node (lf 2007219) (lf 6789194543922755797030) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 131950321729566) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 9298167918430513791028) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885001) (lf 7010438366023221690382) (lf 16711885001) (lf 16711885001)) (lf 14020088513050675347548)) (node (node (lf 6641602578041397330052) (lf 1117010364258517078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248542909) (lf 1022439170599796748) (lf 17248542909) (lf 17248542909)) (node (lf 1892455) (lf 7010501419716539875348) (lf 1892455) (lf 1892455)) (lf 3260687))) (node (node (node (lf 1187973) (lf 3277145) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 12483067962) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663171) (lf 1022413883442593828) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 6936714450018637217824) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 11543830572) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864357) (lf 1008919572671741982) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443449493) (lf 140752723837016) (lf 16443449493) (lf 16443449493)) (node (lf 16980549813) (lf 8191210149419573297200) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121435) (lf 810743599364210734) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178124558541550665770) (lf 9372080998813587701818) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701903) (lf 8560009904213916385294) (lf 69825498701903) (lf 69825498701903)) (lf 115457101795695841518534718)) (node (node (lf 127005338427555) (lf 1117019160351539302) (lf 127005338427555) (lf 127005338427555)) (node (lf 17248428193) (lf 1022435872199081998) (lf 17248428193) (lf 17248428193)) (node (lf 1908841) (lf 855765299235373076) (lf 1908841) (lf 1908841)) (lf 3277083)))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 16107044894) (lf 12416524453) (lf 12416524453)) (node (lf 56629748359235) (lf 1022435872601735188) (lf 56629748359235) (lf 56629748359235)) (node (lf 1117024664621465768) (lf 720658409925640214) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624254603) (lf 3457383) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 136353267253326) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 1022421580829409328) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722695729) (lf 1153030366995988512) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 819207) (lf 1220629) (lf 1220629)) (node (lf 12819308723) (lf 9297942734051098345516) (lf 12819308723) (lf 12819308723)) (node (lf 135804250415255) (lf 8191075021639542636556) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 972880879779774524) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 53328528793625) (lf 963872583764852794) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685107373) (lf 9372081019704308629600) (lf 12685107373) (lf 12685107373)) (node (lf 53332690051105) (lf 8560136005003482988558) (lf 53332690051105) (lf 53332690051105)) (lf 141304224686305))) (node (node (node (lf 1155205) (lf 3391803) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 139649520484396) (lf 12550758563) (lf 12550758563)) (node (lf 1646665) (lf 1044959918186889238) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 8191210135125922136086) (lf 1958115) (lf 1958115))) (node (node (lf 774698310208405636) (lf 3424627) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 15435874404) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491847) (lf 882808887701962812) (lf 131406606491847) (lf 131406606491847)) (node (lf 17248952497) (lf 8560118002699601379364) (lf 17248952497) (lf 17248952497))) (node (node (lf 1677910037) (lf 17046741118) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287270054) (lf 8855364992568851546158) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12691900403601495359512) (lf 1153043559793541132) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854497302812360920) (lf 140751984623704) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11476967587) (lf 1008919575154917454) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 1022405085738827788) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 1153049057485979662) (lf 827491) (lf 827491)) (lf 3227913))) (node (node (node (lf 204817) (lf 3293511) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 117659824472116) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638143177) (lf 1022418281220735008) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 1153011674895384602) (lf 8389500973) (lf 8389500973))) (node (node (lf 783705509597364358) (lf 3539325) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550840499) (lf 837764092583575582) (lf 12550840499) (lf 12550840499)) (node (lf 16174915729) (lf 1022425980218163268) (lf 16174915729) (lf 16174915729)) (node (lf 135256306630834) (lf 8560118003799113007142) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 14563877013) (lf 783720902088310828) (lf 14563877013) (lf 14563877013)) (node (lf 1515689) (lf 1116991671688265780) (lf 1515689) (lf 1515689)) (node (lf 1818826) (lf 5903651735997144842254) (lf 1818826) (lf 1818826)) (lf 114852565098911132447113276)) (node (node (lf 810742502202318980) (lf 1035951068523839584) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819243169) (lf 1022399588314824718) (lf 12819243169) (lf 12819243169)) (node (lf 108203214782563297027211302) (lf 7010510426915794632724) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227925))) (node (node (node (lf 1253521) (lf 3244381) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 138550948364346) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 1022421580024102948) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 6789194540624220913696) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 12080685108) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 1008923970718318622) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16376332436) (lf 1044959923018727518) (lf 16376332436) (lf 16376332436)) (node (lf 8121147495) (lf 1153040263674527792) (lf 8121147495) (lf 8121147495))) (node (node (lf 52229017165847) (lf 1035923580733145134) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124557991190806554) (lf 8855401038958056620110) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232641437727) (lf 8560027918612425900046) (lf 52232641437727) (lf 52232641437727)) (lf 1153061708850118878)) (node (node (lf 1384489) (lf 1144046255808168048) (lf 1384489) (lf 1384489)) (node (lf 1153025970829394080) (lf 1044959917650018318) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 66528037642343) (lf 1153040261795479572) (lf 66528037642343) (lf 66528037642343)) (lf 3211553))))) (node (node (node (node (node (lf 286727) (lf 3227941) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 1144052852877934716) (lf 3288670245) (lf 3288670245)) (node (lf 13356277955) (lf 1022401787740766228) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 6493947550754970746902) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646761) (lf 3408225) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 13691027532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153036) (lf 1022413883576811558) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194319) (lf 6936804522011184791584) (lf 16175194319) (lf 16175194319))) (node (node (lf 1450129) (lf 13691314252) (lf 1450129) (lf 1450129)) (node (lf 103916265447589) (lf 1135024762163740702) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775720983) (lf 6493893502061884063756) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114800375) (lf 846777891189915704) (lf 17114800375) (lf 17114800375))) (node (node (lf 34636696870935) (lf 1144009971790233646) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911211163) (lf 9372026966613175435342) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603743) (lf 6789194530728616263694) (lf 17114603743) (lf 17114603743)) (lf 141304359002361))) (node (node (node (lf 1335435) (lf 3375413) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 1022401787874983958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 1153012774138593302) (lf 909421) (lf 909421))) (node (node (lf 13624369291) (lf 3391851) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 126458199326806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893198023) (lf 1044959919931719728) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792527921200) (lf 1153043561135718432) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12147957909) (lf 15436144742) (lf 12147957909) (lf 12147957909)) (node (lf 12416508055) (lf 8264979109117012951084) (lf 12416508055) (lf 12416508055)) (node (lf 999917878962077846) (lf 1153012773467504652) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 136905775456473) (lf 972881979291402302) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1297089471455674384) (lf 927853682350473292) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 16980091061) (lf 1135043453861691492) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348640) (lf 8560145012202737745934) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 17249018081))) (node (node (node (lf 122887) (lf 3350935) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 117659421818926) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028805) (lf 846761398985261082) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 1153040261929697302) (lf 1663147) (lf 1663147))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 131956831289446) (lf 11879686313) (lf 11879686313)) (node (lf 15101190349) (lf 124807186972732) (lf 15101190349) (lf 15101190349)) (node (lf 974947) (lf 855774095328395300) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 112159112134686) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 9298167915131978907694) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 7010429358823966933006) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 1153049062854688862) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88253503491431971867082756) (lf 1117005966212005966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325103) (lf 846753702403866636) (lf 12819325103) (lf 12819325103)) (node (lf 1859779) (lf 6051252713483388846100) (lf 1859779) (lf 1859779)) (lf 3195149))) (node (node (node (lf 598057) (lf 3457359) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 136351522422836) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 1022425977802244128) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 1153024869035114522) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 98962757812254) (lf 1466515) (lf 1466515)) (node (lf 1080977173958426768) (lf 1022435875957178438) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8389566565) (lf 140748629180454) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 963864887183458348) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 8265069188806141919290) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057741) (lf 1153006176531857422) (lf 68725987057741) (lf 68725987057741)) (lf 140754468831420)) (node (node (lf 10847144904496058220550) (lf 131950321729636) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17248526521) (lf 792711606386950158) (lf 17248526521) (lf 17248526521)) (node (lf 128108608413863) (lf 1153018271562596372) (lf 128108608413863) (lf 128108608413863)) (lf 3211543)))) (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 12482723870) (lf 7046832169) (lf 7046832169)) (node (lf 11953832472922519257092) (lf 1022413882368851988) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751488355205487591464) (lf 8191048005539336503318) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1812045835) (lf 3391845) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 138552156323916) (lf 105015240155303) (lf 105015240155303)) (node (lf 15906480325) (lf 1022425978204897318) (lf 15906480325) (lf 15906480325)) (node (lf 16040911023) (lf 8191201133424225517600) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 13825531982) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 1135030259721961502) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 6051198665889813790732) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 972878680756518968) (lf 17114783975) (lf 17114783975))) (node (node (lf 52231030431771) (lf 98964972798004) (lf 52231030431771) (lf 52231030431771)) (node (lf 855786745484361882) (lf 9371954913417183887446) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967038159) (lf 8560081961807954444302) (lf 14967038159) (lf 14967038159)) (lf 141304358969569))) (node (node (node (lf 1597603) (lf 3178809) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044291) (lf 846759199962005526) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 828744800982728726) (lf 811051) (lf 811051))) (node (node (lf 9887652990688889487364) (lf 3539307) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 139652339056726) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714439) (lf 1022421581366280248) (lf 16040714439) (lf 16040714439)) (node (lf 16175194289) (lf 6936768495413189017636) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517438318590189256710) (lf 16644087928) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819259543) (lf 1144008871808630828) (lf 12819259543) (lf 12819259543)) (node (lf 1777753) (lf 8560117989505461846028) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 1153043563148984382) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15100813457) (lf 1035940073407561804) (lf 15100813457) (lf 15100813457)) (node (lf 1564735) (lf 9372063008604333998182) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 1153030365788028942) (lf 15101321377) (lf 15101321377)) (lf 3195139))) (node (node (node (lf 1171591) (lf 3260741) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 131953073193006) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270279) (lf 124804905271322) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 1153049058022850582) (lf 8389533805) (lf 8389533805))) (node (node (lf 81604190059559036492267526) (lf 3219847) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16174686353) (lf 136355548954736) (lf 16174686353) (lf 16174686353)) (node (lf 16174932169) (lf 140750105632828) (lf 16174932169) (lf 16174932169)) (node (lf 111830139851395718072385586) (lf 140748494962724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 117656804573214) (lf 5973155865) (lf 5973155865)) (node (lf 1405189058262892568) (lf 9371783757939645825076) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 15101272265) (lf 5903633721598635327502) (lf 15101272265) (lf 15101272265)) (lf 2072701)) (node (node (lf 95119098552483) (lf 117656670470230) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819341497) (lf 1022425976460066828) (lf 12819341497) (lf 12819341497)) (node (lf 107598678076773038304280612) (lf 8560009907512451268628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162383))) (node (node (node (lf 1253511) (lf 3178841) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 113262180548666) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198019) (lf 1044959918857977888) (lf 13893198019) (lf 13893198019)) (node (lf 7584211047) (lf 1153043560733065242) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 245767) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 1080966172666970142) (lf 33538930286629) (lf 33538930286629)) (node (lf 1522263958621798418) (lf 140752723689542) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 2040053) (lf 8560118009296671146032) (lf 2040053) (lf 2040053))) (node (node (lf 102264984453258) (lf 1116987274514333740) (lf 102264984453258) (lf 102264984453258)) (node (lf 16711622809) (lf 9371954898024021098554) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001999) (lf 7969714093854136991758) (lf 53332690001999) (lf 53332690001999)) (lf 14093884496544902529086)) (node (node (lf 11745435815) (lf 139646903238756) (lf 11745435815) (lf 11745435815)) (node (lf 12416589985) (lf 1022421578547707918) (lf 12416589985) (lf 12416589985)) (node (lf 9076870068535266394278) (lf 7010609506107596963860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326231)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 15033171998) (lf 12416524455) (lf 12416524455)) (node (lf 13758963909) (lf 1022421578950361108) (lf 13758963909) (lf 13758963909)) (node (lf 136905372803273) (lf 6936696430122569564182) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 3359079) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 13825245262) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062962225558880396) (lf 140752723427366) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9372026984762097385646) (lf 8191210140623480274976) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 1080990361923141662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653084887) (lf 8191029985643268849676) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023655) (lf 1153025970828460092) (lf 2023655) (lf 2023655))) (node (node (lf 52231030431759) (lf 1116991671687872519) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860077) (lf 1080987063388242016) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621446862) (lf 1153022669206519822) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 17249067233))) (node (node (node (lf 172037) (lf 3309881) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 131952938975276) (lf 11745452195) (lf 11745452195)) (node (lf 8486466154191170060422) (lf 1022435872735952918) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 1153024868766679062) (lf 1941731) (lf 1941731))) (node (node (lf 95117487743115) (lf 3441009) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695672337) (lf 136354475212896) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714383) (lf 1044959920468590648) (lf 16040714383) (lf 16040714383)) (node (lf 16175177905) (lf 6936804524210208047140) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429642899) (lf 16912523388) (lf 14429642899) (lf 14429642899)) (node (lf 16577454231) (lf 9371756733043346669614) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769417) (lf 8560181039900245147660) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185273) (lf 140750776664134) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2886000675) (lf 1144026464464650316) (lf 2886000675) (lf 2886000675)) (node (lf 69823216607263) (lf 1022398488668962828) (lf 69823216607263) (lf 69823216607263)) (node (lf 141302345441441) (lf 1044913185855602702) (lf 141302345441441) (lf 141302345441441)) (lf 3383707))) (node (node (node (lf 139271) (lf 3211591) (lf 139271) (lf 139271)) (node (lf 97318390292621) (lf 102266661453876) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 1022407286104293408) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 720660608948895770) (lf 7315693645) (lf 7315693645))) (node (node (lf 96216999387275) (lf 3441021) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959840803) (lf 139654620758136) (lf 3959840803) (lf 3959840803)) (node (lf 16174915785) (lf 1022435875420307518) (lf 16174915785) (lf 16174915785)) (node (lf 2023651) (lf 6936768496512700645414) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 131950455947294) (lf 14563877015) (lf 14563877015)) (node (lf 1515701) (lf 9371954894725486215220) (lf 1515701) (lf 1515701)) (node (lf 16711884953) (lf 675618015605342222) (lf 16711884953) (lf 16711884953)) (lf 14020088513050675347516)) (node (node (lf 774711505958748292) (lf 1144031962022789206) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819308721) (lf 1044959917515800588) (lf 12819308721) (lf 12819308721)) (node (lf 57731273252903) (lf 738671708923527188) (lf 57731273252903) (lf 57731273252903)) (lf 3293455))) (node (node (node (lf 1253509) (lf 3293529) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 126456320278586) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663115) (lf 1022418281489170468) (lf 1663115) (lf 1663115)) (node (lf 8523735143) (lf 8560027928508030550048) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 11678031918) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 113256409186334) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443285653) (lf 124809468690524) (lf 16443285653) (lf 16443285653)) (node (lf 2007221) (lf 1153025970023153712) (lf 2007221) (lf 2007221))) (node (node (lf 52229017165851) (lf 837765197128482862) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665754) (lf 8486466156383682871372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332689936415) (lf 1153009475066789902) (lf 53332689936415) (lf 53332689936415)) (lf 141304358953183)) (node (node (lf 15503515811) (lf 1144040758115811430) (lf 15503515811) (lf 15503515811)) (node (lf 855787295642878112) (lf 124804099964942) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 62129454243941) (lf 1153025968144105492) (lf 62129454243941) (lf 62129454243941)) (lf 3408159)))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 16643981342) (lf 15637749925) (lf 15637749925)) (node (lf 56630687899719) (lf 124804502618132) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080992019110232232) (lf 8191075027137100775446) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403045515) (lf 3211625) (lf 10403045515) (lf 10403045515)) (node (lf 131404458745999) (lf 138552290541646) (lf 131404458745999) (lf 131404458745999)) (node (lf 12322920488879339946054) (lf 1022425978875985968) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657386792662171752) (lf 972865486616985632) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1243006692703223812) (lf 1106020) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416606359) (lf 9371729710346070769708) (lf 12416606359) (lf 12416606359)) (node (lf 122609976533143) (lf 8560009903114404757516) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164312) (lf 1153040264479834172) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 53328528793617) (lf 102263507681338) (lf 53328528793617) (lf 53328528793617)) (node (lf 16980091067) (lf 1117019159478976612) (lf 16980091067) (lf 16980091067)) (node (lf 53332690018337) (lf 1153024868229808142) (lf 53332690018337) (lf 53332690018337)) (lf 17249050865))) (node (node (node (lf 1220741) (lf 3440955) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 98967723868206) (lf 12550758539) (lf 12550758539)) (node (lf 4899528773) (lf 140752723296278) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 8560145016600784257046) (lf 1958091) (lf 1958091))) (node (node (lf 918813498284261508) (lf 3473779) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030849709) (lf 16107044964) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609439662223) (lf 891816086956720188) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464107210014896) (lf 1153022670682914852) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214797335) (lf 17046683655) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287270038) (lf 9371873826633658515502) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103972048137830297584074776) (lf 1153049057351761932) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9445854497302812360888) (lf 1153043564893814872) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013838499) (lf 113258623959118) (lf 12013838499) (lf 12013838499)) (node (lf 17114325179) (lf 1022407284762116108) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 5903633724897170210836) (lf 843875) (lf 843875)) (lf 3260681))) (node (node (node (lf 335889) (lf 3342663) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 123157382692916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 846764697520144416) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 7010555466210603302938) (lf 7315497005) (lf 7315497005))) (node (node (lf 927820697673220230) (lf 3359103) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170915) (lf 1008900880973791262) (lf 12148170915) (lf 12148170915)) (node (lf 16175079625) (lf 1022435875822960708) (lf 16175079625) (lf 16175079625)) (node (lf 2007157) (lf 1153022670817132582) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 810742499852582956) (lf 12416458905) (lf 12416458905)) (node (lf 1515673) (lf 8855473082258443518004) (lf 1515673) (lf 1515673)) (node (lf 1818778) (lf 7010456380421731205134) (lf 1818778) (lf 1818778)) (lf 141304224719037)) (node (node (lf 1368103) (lf 1080987064797626464) (lf 1368103) (lf 1368103)) (node (lf 17248542897) (lf 1022401787338113038) (lf 17248542897) (lf 17248542897)) (node (lf 131407277777095) (lf 1153012774004375572) (lf 131407277777095) (lf 131407277777095)) (lf 3277077))) (node (node (node (lf 1384593) (lf 3277149) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 139650460008506) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132458688525) (lf 1022435873675477028) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735087) (lf 7010555469509138186272) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 12080021511) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 117654455762974) (lf 101716973740197) (lf 101716973740197)) (node (lf 134154915709076) (lf 140752723886174) (lf 134154915709076) (lf 134154915709076)) (node (lf 8121147479) (lf 140749300269104) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636831121423) (lf 1035923580867362862) (lf 34636831121423) (lf 34636831121423)) (node (lf 105016045559963) (lf 8855446074954330406990) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 1153011674090078222) (lf 69825364418591) (lf 69825364418591)) (lf 1153061708850118846)) (node (node (lf 2751782949) (lf 1135043454465704056) (lf 2751782949) (lf 2751782949)) (node (lf 1153025970560958624) (lf 140747018625038) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 66527500754985) (lf 140747421220884) (lf 66527500754985) (lf 66527500754985)) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p37677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226a885c6830bdd442601f80430a01441e34482c50d7d226e1b0870d0e7d219644d88c910c94416171833ca207151c29251019176224a87fc361062d43f633b85d88f7b23043de8068a1f70c6c1a050f98dce19542de8317062a070c1c885cf0eae43de44888c911ad21ce46088730a8143d60aa8088851f0a3c0fd50f390de1f9646687e4a1e3068c86ad0d50fd143be43887db919e1f6a876c395164d43ae59290e9872a2ca2873d0d10f75439643988c121c71ffc0d550e1821604ba7f2c1a10f8f3f943e350df89c2022286ec05100a60d1286dc8c110e543663fd87cf919a1f3a86bc87321ab23043ff50d386c21d02868c8cf0f8d433e0b081030111433602880530681257e1cb839512bd432e1b0873ea193041404450c780921f9c09750c58aae1d023dfc0690f7e21d2403c7d31182201a4f8c9ef13e20222861c0fb011143060b18088a17f151c29450bd859e0b3404450bb84560e5c1bc50b9857e42de34482a68a2305040a78510a16b0d1419e811702aa04e2859c40709f142c6387868b0efd21b6464886ca15f222c43450ad820e0222855c849108542a615e82a2913b22ec44e50058c66401442050a78e2642961e1877ea147160c2ae50a1886217b284fc8df10761dbe3a5876f0d920dd284ecf8311a1426e35082ad054542668138648a12f0efc1cf878b1f21425646a8886a1272344431c8e110c5401e2df9006a1231c0433b876ca11f03e406f508d8c86158a845c2392049422621085d8a10f1b5417484f9082a00c2842c239077a0e7c7b750838cc21e7c3b150818a3e0d1283fcf752049400e1719002a0fb115c04450319eea0e342b182e905d640c27c8c7650ece1b547c8507b8ff61fc646687f0a0f3200483bc7bf00d141d63ff8833918220ca41bc883106d41ce2a18528a0e319c43b648ab915618ca837c6850ef941b63798764a0d71994823c471208d41a634482a2a0cf1c443be5065871e0ba417590310ac9418e323855c8f671ecc46947b78f6e23443ab50618472192282fc6d509f91dce3a58772847f08fc0b6838ca0bb020404281b0a0b710c47a550598cfa1dca444c46b0ab91ed63da8888a0af08cc7b7505583e640ca829c6f309f941463338f50a07b197481e876ca09f1c64296504d87923d22825c3c90f0141261e48784a08f1a1c324447388e611bc01850458e961d54821d00f20831d2c38086770edd17762df85dca07f171434684310e2a17ca81ed00f0eb540de3309036a07717142e481faa06f0e7c81b48a58f6e229431950398c66234447088a4a06f1e7c81ac6f30ec540c623b9030a067029c0b5903188ea00c2817c2331f030b8c7c0502d88da11a4018502b8bee176a814d00d11c9409e2e385c9006140961dd902385c60e3a810c7030af61db2430c8bb10c1407e3338766a03b1a8480dc8d311aa22d280ccf531165405e3358fc4a02b19c4809c74b0edd404611c82a6a01f3fd446f500d9192226a805c22d0509402611482af0509229e4538632a00f10842ee5005917622aa801c6411f014006165826e9fff0a2431884a09ffb16442ae4ffb8c7e15727fcc56d0ab91db63a5876c9fef1bcc3b04ff591c223427f9c8bb10413fc607280e3004a01f409c4fef8e1a3fb61b087429fd70d4c03488350f7f22c43df4fe985ce1b722f0c40708690a4e02985e1052607ea18dc041042606ec0ec431186221b5418d4fe78fb63f9646787fc9fc703bc0d04fe1822a1b727efc2dd07113f7638c81389fb70b6c19f4fd9807e0b6c17381289e971c5c7a54fd7889a12bc2734fd58a2e1b727e9c03f02b602222f4c5c50bd219227e8c1bb03ad3f3e37b83149f9b0154204846708653f2e1cb8f669f9312a42d484e49f8f0854109826e897312e420484329f8b08cc3244fc380a6085c0444fc1822604a27dfc20d06993ef60b783871f77156c3244fb98226056c0944fb7845e19ac7dac46b0c913ece22684ad09d53ec602a845101113ebe13380bc9f5b044c18581288e6f116c39b86b90c4502f601e80bc9f570f641f783f31ded2016467880490ab233442a4fa98e0e3e9a41ec4d501111fde41e88d50fed3e9e34983c50efd3e961d880cd03313e8e1b6836f01113e8622d8088917b1b3c1ba88bd119220fa7cfc5510b753e762c28f789f371a542614f9988ea10d27c1c8e1107507b6172835d03da0cf2274cf830b45138e271808109d1121e23084869f2f0ea43b44f958c8e15927c9c74b076619fc11687731ed60de27afc5bd0dd619647af4f918c760e227c7c6690de63e361d4876286330b7418c4f8b8fd223043e94f898e321b727c3c36b06293e1617186dc9f073d4c4424f8187760e227bfc6ed1efb1e6c3b24f7b83a602227bcc4710ab93d662c78f589eef0e347bac6470ac53dce23585629ee31ba432e83990ead3dbe17183889edb1d2c7b64f678e963d9c3db88d11eb620f43d988e31edb1dc43b986c10c4e1d5a7adc3770d8a3d6a7b5c8e31ed3235441e4f678e9620ec46f83770d921dc27a6c4711e993d9616a83749ec70b8c7b0c23907113d7e0e285d29ebb1bd43b44f5b86f218a43ab4f5988e215927abc63311c6229e46a88a69eab1b8432d87569ea7238446f4f518de61da27a7c7b511d13d362c7855c9e97171434781f90be53d2638987848c3b15bc2308421093d186e30d80870c39) (ReplayFast.packedGroup 6 0x44c2467d0dd216923363a48f5a91931c14844461d8cf21872463c5bf1e9d23063a68f64917f012487048bb8b7e43f245cc665136d22c63329128851f014c14748af85c6444a456c74d217522ae33a9008915301447f8489788b23f22447c15b1f590de63a683788b9b16f42e645d98b7e17620e4c0390391072e01c81ca838f00e40e344138076104a207c03b081d104601d8410816700d405940af806a02ba058c035016102d601a80b482630124098412f809204ba099c049026504b6024812c824300dc09040cf808e033a069c04701a5034602380d081ab011c06a41e5809607920f3c04b03cd078e02581e283d7012c0f54123806e048a0e6c039039907a602581e8823f00dc08f4425809a1092213c04d084d108e02684228853013421447718e961dc22edc5bf0bb5222e46a888e90b7238444b40139162004a427c8b1109d20564588814901322c440447cb91621f2a3eac8b10fa92166458885a9027230440947e991821fa23eec8c10fb921264608858905b2124416481f9092207a3fcc88b0ff1228e45d88aa914322ec45c48919192231a414c8c9105122064648890908f211c4404853908e214a441c847114521e6423887890bf211c42f487b91062282412c8831049205e44188169017220c40547af919e1eba435c8cf10f52136467884c89df233427747ad919a1eb2422c8cd1089203e466880e8d9f22fc3674633915e18ca3e1c8ad0c651f06454863289df21ac27740698f8601a23ddc7c100d11ee63dd80688f631ee403440138f62004a3d7c7af002544de0e185d2a05719bc2df902aa0b31d2c82c43758e9a0dd21bec74d06f90dde3a6837686f71d341bd47558e921d523aec7490eb91d6e3a4875a9eab1d247aa47758e961dd22e7c5bd0b9d17462de85d08ba716f42e94f9980aa3e6287fc04f21fd423e027908ea217171488550b9845e42e289ac5931ef13f760288fdc8527085414945e180aa1782810c67d204112e602a84b89fa3084c7e84fb9807e3ee27e0c03f1f811cde112873683f7014c0fd443780aa10da21dc055087510d602a843488670154219443980aa10e20ebc04103ad030e01e80c2817f00f405f41c18b920702205c5c7081504a601f812881c3013c07040e5809e03922f9c5c50be504e6028813881c7013c07140dd809e037206fc04f01bd030601e80c0818b00f406245f18b8a17c22f7c5c50bdd17b62e285ec83ab01040ea41dd808207720ecc04103b1076e02081da8833010c20c4f718e923dc2891c04f2245261e0208986a237199488d503b80a640ea7d4c7911f5144ce12582471a491eb63d68012a2630374050912f81461922896c4370b8e1b72893c6450db902a632286430152409a7a7c6770bb521a63a5867d09421dd47a78868a24703ec25590fe9f33129c7cc510f8da61b5c39e50ff8146037a862c239078e0a9a850c04f00a60a92421c5c503f2210a84ac659038a093a821c70b0d0e171430890a09caf118425049f78dde43124f7cda904fa3b8a3a3c70b0dde151c3a047458e8a1b443a349a582ae05543a0499f8dde1b724c3c0710042076241dce571c3a06146b8406ba1fe01aa3dbc7490f6d20867a9888c80d701ac00a807500ee2084162883b22360d841e0898690770b143448239077a0a9c1b083ff0362134406f4821a1fe24dc8938961107644944108975131e26244cc86550dce08b44aec3b3133d208649b912712c220ec4ae8820930f0eb41fc495d86c2090c1d691229043208447b48d3a12a234a410d125224e20844ae83b3076225624aed125134a0edc4a24821a24a449c4c3882112b920ee49b91271076258601e8041072226dc4af8989073225824dbc2cb04ed20ee1d7912713de197441d8975131e262411486e7078626644cfc67f12f71d244db483b875e1d244fb897b133e3d9441d88e111a23dc24fbc70d0dd219741d78749038a27dc4bb82d504560dd441d88e10dde44b24fbc1c5002a01d403580dd06c20064020807913ee3b140fd83d1213d27de0208d7f22460f44755827d1d6927be89389ef11fa0ebc893895d075e20824aec6e90e9225744b089691eca19543db4821a24e00f402082cb04e2427c32288f70e1a1d244fb8821133d27de49186550dd2410a46fc8e111be41024f7c9ef078626624f7c3af0786261e4f789730596443c84f85f5130e27da893c06b00f20064893512d8b7a223441385cf05f617d41a3873ea2571b9c32a87578e921d5a894c2cb046609c2893c70d05c6444c0fd8611221944963839110903b22ec40e5123807e0104890cec51be60bcc784511f807e010437883188eb31d243ac4f65845a3d92421c6110e12442a410c67f045a0b541ba8841108622ec424882111d641044f186112216427c0ef82ad0509427e30890058d061afa7fac1c51d6926de3ab8ff5213d219e45d8866930f19542de86e90e9200f402189a5200a261c11682d506ea117c41d88e1111a23442e6875d08f6125c4db47b78f6e20ea821c74920861d5a802c9a5130e08b416a83750cf6401288ec5b50361224e17d882b912622ec415511b807a010415f822f04e1206e44888c9103543fe378803f00820b6c87f511983fe3252873d0e700d1445e03490e7016944563448239078e0aaa889c36107760cf2888c6850efd443e01e80410d7e1904138510d8dde)) (q (ReplayFast.packedGroup 6 0x4b662a3864f25b21d543608671202623a43da852f0b462cee2b685710aea3de459d52d98c9e19c42b392d925b64b76520839714494b6e52192db072a290296dca410ce211ac2ae856d0ee6238c7b48f7302ce0e442aa855725b6089c322837d05a6488a96dc66b11f223dc51f908904e609bc05d8f7aa5b31d5c36086c52026238c7b48a4106ee059c7b98a42a5af406434f52d58c3201ac04452d389c613b407d84c2a5a313ac3088438a59f0464393472f820a4472393c72f0e4e1b72966c28303c54b2e17981c6a593046436e52c7812e03d405e80bf24a60374962c4670d2a4a52961c15102521bdc7ee8fd90db94b0611b81f5257f1a3c151527182ae49c295ec10b02414aee09092b9869a20dc3f052b7887e101408f9293081d4ad62eb81e4a567203c0f1827901b94ac62478418a55f03bc01a804902164ab63dc92ab8fb6047a954c02b004e05ba358c6b10d521922872c06700c6017c872853aa54f217c3f752a58d161e12951c0830ab14a8608384ec9e8301f42ac4ee59dca3d0294fc10109d54a76096800f03c54a6e3898780a533114421c52978da213f294ac66b23a54a4e42987e2a52305842ac528f810e01fc275501d8c9e4072946c4430f794a2e16d9244a5131c5c34781f90bdd4a1e31c864704dd0d0e24584930c910cee1a186d906754a1627886dca50745dc2a184e4a503046c36e527f8216047a93ec11f243622fa93dcfad0a0149e616d86dca4ef1b740dfc1bf03b149d61828128a4e701940308067038e202c3f087cd02420024057526b80ca0184005800f24d549c628d8138a4df0cac18f86dca4db0cc436e526b815e483408f5269821a047a933c3a91ea14996256851f0865498e04c80bea4c3079c92fc80f1005497604680d101621f4686887d0a4b7048490d812ea4b30b9c0185257811a034a3f9c10f02d204bc3f487f2a4ab05a43f887c4a4a7025c07a80de8edf3d4c7c1876ea4a31b6c36b8340a49f1d3492688a31082239c3b7524d8d8e1b2c925d01324933dac1ba52478436076280ed01d0ea94916386833ca0fb010c83e524391221c82920c6c906e948fe087812ca47b0254068523b8e2e17ca91cc67f045a25ea91bc1b503cd48d66738c910bae33ca919c701208240a445d5231845a0a1a7d6c44b1f5948be44888e4a45b06d40e3522b84be075a914cc2305ee320a913c2e31f114896807875aa4471c344cf52218e1a19144cf521f81ee038a90ec12124371f6c3f3521981ea031290bc67f0ee948560c28d6ca4270b8c19f5211841641da907c6e10eb13dde1718f76a41b1f2c3ef5209a0ee4822905c6fb0ee1482643a853c874719a41d18762a40f1c348de520583f20d12901c1170271480611491b2a2930d6c8a451ff8e260f243bf43a187421d8a8ddc70d237547f637b86dc9f1b19a47c651fb873e47e631d8f80a3ef1a348fac715086217b28f9c45d0c4947c60e286eb0b9d47be1db8770a3cf0edc8f351ed86ae47ae16d8fcea3d30e5446051e78cfe1dca8a4c2db2291473e38691cea3370e748cd51e58dea1d8a8f1c723068e0cfa8f0c7131f4d477e37a83a70ec5477617281faa3b70d843a351d985b60d6c18951d7845e09ca8eac22f054d474e1178648a3a30fcc19f51cf8dde434a8e6c7070aa21cf2893c2dd224e3f7a8e5c4730c9147263aa900f0ee1471e38a86dca3731ba432e91b8a38b025c018519f8d26467a8e1c65d0ea92d2633f8b48a36b0ef48da51c18e1646f28dfc707237b1bc48ddc36b0e8146e61cc875c9e6b1a0479a51b78bea17ba8dac239231946ce0668681050d38e60b881751c7141e683c81a0a36303343408e56a35f106c28951ad8dc244e27c3c6f11f0d46ae3238272a35301fc04181b0a13305b40b583872131469e20c84faa34b105427c51a380fa13b28d0c2dd0629467e1e28784a33315e433e90592332395a8cec6950c913d6e7b9816d1eb5466e1198388a33305fc2d351978caa1b9c3aa5195814203928c9c2332319464604d80bca31f221c2d2518d87363f7a8c5c55d0c723fda8c4c5f50bd93d861de8f60a30f0ed411583791ed61dc2443c887110a1ecc7a987550c4e1db28c2c5f52307106c2f651818a5e1c7a8bfd00f0ead45f634785eca2f706fc0ea517981f60a9a8bbc407086545d62b3913921f343e446d51738eae42741bb51718d161c3c227845d0bd945be345870f0be617b410c8624a2db05c472040d78476035c153516b822e3f728b4c40f10a601a28b3c8c90e3e459642d88c2a2c7105c27c51619d423a742848e22a2bf0d1c189515d813e03728adc6ef0aaa1d028acc7b31189455e112861ea2ab1b8c2fc8720a2a7056c0945151813e03928a7cfe1025145367548ea10e3a3a2a15cc7bb104a0ae28a5c7af0fa145263788314a28f04c48a2c7e50f61450e04f908ea283027c06f513f822e05ba89ec5510e890b0e16182c1011144ee16a837ca273159c898c65b0ea944a607d80e2a22f1a4483351138cce1d8287ec105036143e63da85a2a1c335dc0bd8d5aa177086c0ee50b58446187a844c2c9058e0222843c7bb104a0aea822c65b0ace411281ec5330e3d4026116837c9fe31a443be4fc981f2038a79ac22911453b9677285d71e693eb620384369ecb17e438f4f5b85d6421a7a7c035222d26de3a490f891c31d2481e48d5809e) (q (ReplayFast.packedGroup 6 0x3df498f533f8a064d642cb80b9149e1a1c52a8a490ada3df43cf87a514a629441dd91af11c61ecc98fd1390992290a8d7c5330e063df48488a4d05c6171438b919b1f0a289499f88d710da224498f871f068e17d419f85ed025646ba9b3c2dd231a1bdc189823d03ad4d6605c8a4f0f2a02e452793578d0a47fa99bc15302714cd61df877ca30716343cb8ff0a0971d54462d1590e3d1dee3898f848c3b176438f841b0a5e149205cc0b914aa187437c877b14a21bf437f8a4d266e291a431c5910f091dee30e86f9017229543bd8a470e0a29341e4868b0efb1e443bf477b8c3a02e452a85910ef61e3c9ab477b8df2412a30ec0b914aa1df49b393350ef6231430e864f0ca2294c3c38a428c3b02e452a936714921dec3be9335118a291c2b68593148a19cc431869f0bea187438388f711f21bbc7b9816b02da425e8138f848c3b02e452a8707149229143398f7d1486118484b8a5322722364433861d093e460c52650978172425c52a48638e0e3df445a88b30f66218c9ac8a430c3a44e45268a530b8a1bb47c247878dda1e1c889535988d61c1c47b88f91ee605ac0b69027202e267c51282dd070a28fc3bf8f710f0e294a462ca49017229542c98a450ce6291c34c8f7d14a214cc8b38a4d0b8a138c2359017144a194c462871f261e1a7a3bdc0b914aa4cd42c98a4526ce29243be8a471efa1a2c526877b14a214cc8b3477b8172295499a877b0c7a1bbc7c25335a6ce02e452a8699266a29449a0870726b54cd69ac936714921df45238533017229547be9167149a1c3c99a51678ce616fc2fe9166a6cf02e452a83c901724d8c52a53658d223d229b1c58726c33d242c38ffaa6bf216c468477d817229542c8871126ae157431f87970ef94d7646c88a10d3d4d6e3489048a6af02e452a859126ae4d667bc8a44a6af02e452a85910d3212649a0c88909c502e605c8a491f3a4d029a6d34d14994d5621887150a494d468489021149a4d3452350e38f7a438a9a7c70d1f094d0605c8a49105a294c3279341148a4d1c9a78a4d0e02424447388e5220222449aa935109f14d567be852f0aa229442fe871ea6a34d442fb8a4aa6a7118424f5351881a3df42e68a4aa69f1c5c9a085c51f094d362e29226a69705440945341a68202e4524934726933e7452253478b02282a9a2c6010e3d4d0e17785cea68302e4524882d14a64cf4338876d11c61ecc36a83bb2336289499fcf710dee28fa99ec6fb0dde294205cc0b90e021bec3818a4d14a2291c2e2933b8dde489a05cc67125b61db447187b30172294c8fdc39f23f63d4299cc6670ed14cde2c8933587924a92999c39f1f014cc61c88f80a65f0f0c858532d8f4a184444d532b91ca224438f532984660e747c05327874a0c4a992c5830abd4c8e0fd833c839f073c2e753218b06222298fcf7d0e454c764168a52a3eb404c82087710cda19f45268571148a291c35c91f4a6371c6419f53198f9202ba98bc1cf0e3d4c5638f91650bb120b6379882ca627404c3168374905b1e8441653118e424c3e44888b6a61b1c542f6482d905a4c2e52793098cc23fda983c68520cd20b63b29113148619444168a511efa0e447fb86390cd228945258601073e290411583a7147e0b540e285cf111a3e0c1bd81670ac54c1688085cea60748bc80952df8b0e1df28ddc21f03b920b63cc85511fee1d9431b864b0cd20e445128a4b237628fc0e284f914963df420685d309fa225408e882d05fa0b4c96f530188ae1062978c421204215ec4738867093d429634890a4a5c31c4c93c4f7da5e24b845298a4b0dd628fc36f83a71ef94bfe33886510d3d4bf61158374a5f708ac51252f98bea4bde15686a0a5eb1e6c3b052f1a5e22942979c7170db94bc63718a4aa5df19c437d860125ae404a976c5bd14954bae23a8418a5d31054205515f91ce239488088910b9e1c840e1915ea5cf1b6418952e3a5c6239a96ec5830a49490e44588b49677490c47240b98c9e19c405c86fb0dc244e4521846b0aba15b43b688e711421a7c462c601149502e605c8a50847f18042e641cf9116231205cc0b925c244e205cc0b907221d4205ccb3b047e290c37788f911ee290452591631ee644ac27c84fd25ba0e5420a81130cd628fc1b5812721124b6405d80b9011200c40e782df06254b6613b827303a208d40184b3b8c9e2cec96c8391147e3dc4817d02f14494b962fb85cca5c7228435052d98eae1ba451f4b3b8ea20e4459d823f0ce24b64473877325b715e450552d985ba1bbc1b583130386193c8808a4b0dce174c910c40d09f144de41085ce86331c341ad8fda847f08fc18c8a41076a282a88fc6e9072a1d5a18cc23f075e1bbc2ab8319147e2cec3a84fdfa0321db259dc2dd075e0e449108fde86330bb43748f712272290c18c8f730a0205b40b58043082a23e4512803105d2466a11fc5470a5e19c459d877311d21ed496d8a43047e1d468958a4a847f4b8c338854716761dcc473910125b215542ab86ef0c9e0e443a8823f05da3dc418c85010086103447c8a2514964224119866b0ba6070c13743199f823dca11fd2e30ea20e44338854716761dcc473910125b21bbc3278a4b147e447c16e8319024a23e411f902725bd0c662808319081a44da971c64f0eaa4b863738a4a9e8b175c7a252df8e1a1b7296dc5670b45) (ReplayFast.packedGroup 6 0x1f940964b998b924d325cbc5c5156617e45584b95972e2e543008b98972f17e42fe8b96904f3e0c413539d8b9631929cdc13f025d4e66026804918694e5e05f9395804a04a29c9d26d21194e4636b85c50b8e14ac294938f895a10d29c6cd0119ea1c7465c538b8b8a4e2656385f9157d4e1e2e49385843e07629c1c4b524a54e0643d87baa6ff17142e38515086d4df686880ae91fb23f44808088a6f7114c20c50cd8dae1b6c866526d807e49b29bccc8318460bcc65b53778b8a4dd65608acf0bee2b229b9c5c514ca298c2fb8a60a6e3114c080849109d94dbe24884f8a6db171403980710c3d4dae55985f715694d660b1808904424d629b4c31b05454d6610e8270a6ab040427253518af62bd25bdc58116f54d3610e81d8a697051410292aea68f317462b82f318114cfe6758cf10a1230ea99ac2bf0d7d4cc610a81faa4db044c04c9026a25b171404280830c3d27ae08384ea932f19c437d90128a4701242918d5a8f7f1efc29d499185e617ae0948d4a8a47012c6c28c01009a36bc29185eb24da01346d7804b1b0a148c2f38dbd0bd64cc460086d5064e0c6c6cb8d7f132e36cc94284f51b564cd46a54523a662012c6c2804d1b5e0144600833906620c9c6cb89910a36148c3a38db3063644b46bf89971b7926466cb804b1b0a01346d78fad1b5627ac377831b1afe44b46de89970b9636cc4c884f5267d44b610c934693d701346d78fad1b2e012c6c2912d089e11448ad8db3063636f46d589eb1afd4d1e2288620932f1bbc4f5871d1b56265c27b933f85e6352a99ec11102514cc637b804b1b0a300499849eb8e3a172c4f5484f909e21d299ac2f30b962642291c5230db94cc619c926ca60b3f7493652ed8376075296dc6f322253b5e1418ed6a3f30b8c38b833ea383076418d821f0bdd0e26174823d07113d6e7b9801b05ba1b547ad84150a0244de0ae8fc0847f1b8c11f50498e0e4cd27e2c105020e0ff2416c3fb0d7a0fda1d1c0f722b90da635b86af0c9102e605c8a4f06d20e8c5238fc514aa20b42bf8a0a905b20b452983a3148e0da47be87030aba191c238846b148a290c33e865b26624262821c6ef269d40be23585609f8b1a148264f999f46022430c87448a9b153438584e109be3e8c3a286111f3214921d1d02f149202e452783a309a229121d1d02f14920e8c52a882d14a61d2405c8a4f1efa19f47e28a4d0b7e1c049a3904311ce1364521865b08c242644518391044e3e027e2c0b9149e1a0c38a85c50746295433e902f149220b45298369268e150c29485250836410c47388e310ce1ecc82486f7147e3dc451286651f8a117c24f50498dba13f416e82eb2695410e33e9351267a1db2817c3a314aa20b452983690172293c96d902f11b2235c46888db10ce22447a987b5212229344448a430ace410c52291991415410e7be904323ee4d5452885f50a5e1bec38f502fa05e28fc41691f914a540be8178a510e160b741d18a5525b60da405c8a4f23fa1e9467f502f85ba0e8c52a92db105a294c1cd86fb1efa466c37b8a4d149647d484843a386d202e452786850e2241221d0c21d03b90da605c8a4f205e0e8c37b836914a619841d0436986d2291c9ac8a55074644dc52886fb05ba4bb48e09304a63f0b748fe52ed86d2291c9ac8a55074644dc52886f70df615b48488771149a0ebc38a839b224d47061cd83a2a26f0da4523902f07461b262a391c0874728fc817935914aa0da452380b9149e4bb45288a4b074628943648a530cc21bb41cf87628d9319640e2870b0ada3df47b8839911b2235c468910110523d4c2e790910bea293434190430bda291428a867d0e8a42641a386c905f50e8e1b48a4725da2944385902f26b229542b680b9149e3df433283a314a6195498f8a4d0b8a1a0c82186110bda3f1452291370836117c33e8391093e424c3ab531fa05e4bb452883a314a619549ac8a550ada3df433b870121320e4489b43a38dda0e8a89bc6ef0172293c332823306d2291c385902f26b229542b68f7d0746294c32a85470e7a17d430886bb149a09bc84881c3226d4bb64168a5325da4d6452a86fb06d2291c2b6876d0cfa163c522502fa6b229541b48a47205e0b748cd8a4d0e0215b484880b9149e1e7c3d2839b14a62944982d19b149a1bdc7be8a4b23eb19542fc915ea337171438a91fca05f02e45278a3f0f3e294c98f86d51496466c47187b31ee244ac1c8902ea33702e4527879f14a619549ac8a550f4a294437d87a914920da4523856d1efa42443b691f5149a19f41d78a45233647dc51285f51ee2071498288d8a63f0da4523935914aa15b4976909126994bb647187b323f33dc49948a24a35f1f543fa50358cc240d284cd17f0ed920b605c9037149d0da68d7882d14a61d2405c8a4f1efa23dc47c85870b0a2954522867d2042239c47187b3263e290c230865b0eae0e44818855b02d605b4813900321324bb41b45099872247e21b4c16b11f223dc0b690270ab602e452787a9105a294c84c8fc50d7e137c2d78a25217a0fec7b88369147d4bb644e85f5119229343418649044e4bb4451531f81724c2e26c8a4e919316fc46451af8172293c28193590b2e1a1c52a8703149215b49858a53263e23447a9877121220ebc52682e30b8a1c5c8d7899f14a14c2e99f80b926154c7e05c8a4f1492)))) (q (q (ReplayFast.packedGroup 6 0x116c95844af88a212baa17c161285d0c960a88324a7ef087c9fb54258b6a5092916c1ff245908fe326823ea5170d6c94548c98cf22322932c44d24c9495e0749256a457086c91551bf8f2246fa463c701118d22fe09e88be91771c0445d428f842a0a3a457c70d115d223e01f888e948302e4520549d81ea53523ccc79929391e763ce9308a80f025ca0353cf81f24f3a291c0470a454eae07a93aaa54b1c3c9525177889645da2f0c44b0bc13f460208fd09eaf16fc7ab9040a9cb0f247b754ab85c252aa8ebc2bf23ad47967c1837487570eac8f254e38c4e18a492544a5819a1a041db85810eea239c7f98867051218c425250819e9607e484050c184424302a70c41900520302a6fc21b03a9213e0a184050a121044427853ca9bb040406254db889a12b421c54d988ae1882a6bc4f70db9535604b92530d2a0372a69c71d06a5534602481430f79533e10285cb299b06d40e4512f81f203849e7912ea997179c21a54c981f612d48a054c7821a052408f54c58422530e0a787bca983053c38e8540a97f03fca42527381f24572935d26b24e552f61798122a9771f1c0d554b98f9621fa968c4ad0a2a4b442ac54b78d32139aa5ac47909c94f1e0b993c6a967010c08084910112008c20c5479820251e27d0c2231f4152c605380a50c9152be08382230d760b42a56c10509d912be2ef84af086951960809464a9570b7c01854a9805e075aa53c4b501f61392a52c6630c91528e0b58030a193054c8645455a8aa103a888c71122215286146949f81f22352242c46109094c9e16d9326a93b1bb4889549b889a10d2a4cc4fb09f21bdc7e04f418f9e1f94068800902590aa60408f4085430aa432082a0a92f23ac3b94ff1a7fa0f847f85495857a0fe2a49c4930132423404d5491a65228c2a41c3c310e91fe617183bb290506663fc8198a5cb1934972548f81ee45023fcc7f911d152361ab8fdaa91700a4016948982de158aa43c6d5067d521604c80bca9070d8419f54818c9e447aa3fc6e1213151f634185ec96b7042c5ad547b827a49fa43ac795222114fe83b88750a7d51e624880c0a8ef10cca0b8436a8eb0234a3a41e9850607a2a3ac0e9016151ce12d8648a8e30d0c05f546f880a10fc20753a1a74202c2a36c44f011151ae2d781b0a8d311342588432a8cf12fc92950ef823e43bc29e5465892202faa31d0771002068a0f4c5d703d1518626e8418a7c312c406f427785e64f82136c26d0c7609daa2fc04d25595176098945ba54e109aa2cc7170c41515e0b09404a5e700ac0fd82e725e55156427853aa8a703f405f545189221392a27c08f016151360a2817d286d512e388859527f9512609f817121e204baa23c225011151160a08211025a0d4c9eac8370fd92d6e09e93d516b5510e04680e901a151069648138a87f068483a8352a87b058c7e15125865e0cdc36e478d8f1a4492a1dc44f086550e63fe81aaa86f042c9e65435812e03d405f4325822204e218ec325063a1b72a19c21f1f6150b6868884d285950c627a926e92b71574053816e92b3256c4ac80888f071a443c1542f88b216d42ac542d8902103c00680b0a85701349465429802e007c044430d802a007404442ff861a0bfc36e5427890202c2a12c459020a1392a11c459095a14542195421801202c2a0fc1290dde3f82a0ec04d080a45a2a0dc2250c4150660be939aa82f1a342f75415828a49a204ec3091f71026e04d809d0c91504e28c9408a8230a0c06752ed84264bb2a07c7ff034150360c2923ca55b00dc956540b94ea29841ca8ac2a813055c901540781ea02f2a02c03d01fa0222255c4ab096e1922a01c4590b6613b2a00c43f080a108c20793ff909a215a9fec6910f09445e3708756852f165488b428d851a0a5c32453fb8a1204ba9fcc083010a179c31153f788ae18929fac5a121af068c86b853aa7e7055c28c8138a7e31eec9f7c83706994fb602584430bae1eec9f5c81703cd484601c81430092112490853e9827e043c0b890f102594f9e08693e58292047c877853aa7c712ec87f53e184120d329efc4bf08654f760fd802701b94f6e25f9140a7b3151c37784fea7af04f4085818924f94f5690d811ea7a713ac27293d18cc6125a9e7c0a1051a03829e6c1a31fce047a7d0c1071f414f2e14881fb004e03829e4c03b088a41da9e3c095019d4f165118a0f0766282a445c88b11314f0e7e3828f067d4f0607780b4869f052c1a7536b813e409a919d36b156132b655d8ab115664dac9194c15982a31dc65682f718214466178814702412d7609e8b5b821604b25acc5c516b22d742fe8b5a98e731cc88c8c82a77f1f7c08f53bd81ea025c06e53bb85da0bc499e8c22a73f4e7c0d04f978cd21b4c7cb53b9808200f413a4b638c8a1b6c2e486d304e609bc9368b62a76f03bc9dac08f015d491e2e4924696c70c540ec4b6196c62d8260ad3b5182a0bbc60553b585e20bcc63d4c73841608146394b97972e2ada9d9ca890bf22a1a9d8c01d00da02fa9d7c30b17314eb6025804717c94eae04b80e0a7534ea4653820119294ea61078205190d4dfe227937ea74f09f45fe52ef8c9a4bba9bbc5c526ed4e2e09f8145186e4cf460e50f3825e43cc29d5377a6ee4e2c9d2c5fd0c022af25b1c5f716c54e8e7e0806f24d94cf60a8933ca7431f1c0d1539f8ff6) (q (ReplayFast.packedGroup 6 0x102aafbc15f03615746021803d092d46163888fa6846f57444cb41a788c21a7c8c2849e834b069402e81a683eb08dc0fa55f588b61392af9c0ed210d4c5e3009317047d57c63a6822b1c2f118470b55ef8bfa1762af6c6fb20e157ae1d888c0abd3171430d8d00abcf193415791f11037206c84a556d8e2e55b2a29c09928a557961d98996905707148f8882b05f9578e1db9012904f0b5411581c506f6209c17e55e1876a4bf2925c3b30cfe08b492555dfa96205baaeecfd10675576e1bd95d99f062232aebc2db06ae0cf2aeac1df22c9574e431863f1ff957464718f6925f9573e3408461114957360cd83fea1ab435409955cb8e2e51f2ae4c64104e5571e33f944cab8b199413855c388ea1592ae0c67d0cba5132a7fd4fd29fe1572adfc8e30f663dc2adec67d0b021db2addc5f9118d56e63328272ab330b2c33290b9045e5662adbc5f923e156d60c1909092bb0e5c115865d12b953de16a94e329ee447aad9cf63071207eaab4c08306ba55a2ad8c2d52b5f08b41bd55ad88d63ff2ad5c3b1019a3682ad4c22f057a4afaad3c64d1145569608692baa79708549e555a3876253a2ad0c0f701bd567e081821505a156763698fd1062546ce11583b1055e46caa41c7132905566e2c89534a4b30b9492c5503845e540aaccd25304e555ee7fe863f2af5565e78f8f250e3a3c229dcc64708ea11dc9dc8030ab2b19843c48760ab2716442b255918d26218aac7c59327f9218e38888629eaf19dc7ab4d8b9cfe38a40bc8d8aab1b08bc33282bf2a29562e33f9012ab133d4c4cb53518e2e442a5bdc21303f52bf657e857f26a12bf65bd8afcab0f19c4327917ea6271a247db462f907e2394989462b8c5e18aaac2cd9f03023a42830c68920c153d634494f4ab0705b40b59026ab0352c4aa6557f8e2216443c0557d8d263edaabdc59120cd55e67918d9f032638daabbc3830c9155d603d8043007a01d49e94e959b4638ec0bc8e94a43b042c09e921caae71a2c2f651d38cd23e5c8e950c78f5e04f48635055a0aa5442ab8c6430db914fe224853eaadf14bc378556d8d1a17b2ab5d4ab0db94be62fa86f083eb07d497c46f18e1a1bc41ad8742aad304e419f5567a1ce51d284bc16b212d559638485ecaac71b5436c8742aac31184451555f8bea4a22aaec05300aa17ca40ac1e3102a1faaa93c66f2a4d556e5459321155155660dd81faaaaf19bc2fe86fd0bb5555686c81a2a743023c07793a0a43b487409655538bfa1bf439055518bea1d0aaa7c4710b0a1582aa6d28102dd476637891d8aa97077c2ed55498ce61a7aaa3c69508e21922aa2c1f9067955063009540aa174a24a858f4aaa8702140418624aa83194c2e788951102207c45b824f0c5a1a82a9fc64d0c021a7aa9ec23f2487490c34f553b9fe6228414286a1236f077c8db553983be0d1c19e47c191021f02a9bc041007a09b2a9ac693079a3d22a99c587205d54c6014802d02dd54be0c08d8a96f319443268b789f6b198c7da4ea387223d8a747c7152215030607f80c09c6b3a0472881891c25385e32f88a29ad735ac70b81931d1d366e6b88e1d03263a8a6a9cd9b1c6a06046a94d9b82fa05e46cd4d159a3a34140c98d14aa5b480c19f552b8ce61a8aa94c1811aa1549e2fe86a0975b1a4482644958c022eb2246c48d092a1922a92c8a10d45548e33a86a0aa43366474681791c653d8e1e38f62aa3f01542178030aa3b1a4c826551b820252125d8c5f7176154660ab8138a57f07e495f52058e2e48125d1c5fd1745545e139943505415456139943523a9544e1c08562aa230a8c84782aaaa1f07ec19d51658dfa19bc2fe85db22ca1c82128c65304a15436987871ea0cb3e5483240c38132030aa85c22508a21892973c6d125cd542688088a10b9e091c350550783f21c5c944833d0bea0d1c39052f98d1e0a8c97c85eeaa0b454407280a10719540e34482bf0cca1afc13785f50386540632a86e70b9d53fe23b8030a9fb11d42ae54fb8cd6125a80bc46b202d20f626d883ca9f32cec4cb52e38ce219344cb860125c547fe8ff864129c9426e347928903f217d484d54f7a2fe4796468862d23c953d611786650c9153ce7a5928929e3114421954ef9ee2403c8f341998cfe160406681990ee94c4698886a0a9a70e4ca6954ed873208a41578f71212a207c46e517fa2fe404a86fc4df21bd53ae32786e90df6265c30088e711ca238c88088910f66173c39082ef0ead53a688f909d23d14bf616a839325f9534e16a822b06ea210441f881d10521bac0e2909505f60ab41a383f89f331e947cc454d8f4e153296ac61725a93d5e3a58f56a5a316a49685455888a51529fac14d27e943be0a490eea83b10fca0e53ed840a4fb25b1c63716c54f360a293cca577051c95d51678e0a459a427c441109d53160a794d2a8ff1124a625449821e51220f4c20503d14bce81d92f2a89b1beca3f542d81de50b2978c59d28994abe09f92aea587044496152838cfa4bc2926c453250518ae315924ca9831124a6054bd828e52f2a59c4532965432602890c8a64f0d5c99353fb82864feaa45c47529154e2e0a6938aa79703e49e552cb828a047a92ec0e924b91cbe0ac872ea56b081495a51cd84124b2a8aac6fd22a946c62bb91b08f1f1e3c8e654e7843e5362a6ac4b52251532e22894caa563) (ReplayFast.packedGroup 6 0x2dce8a580d095df2dfc5b9936116fe2dcc7ce8aee894f150c990933d1f82149c03e84a696d3150c992932125d602142258fc125ba13f2577cb690b022bba9b0cb6b0af22bba5bfc3c316fd16363cb858c96ff574c2b68b7f26ca5cc42be936117155cc65bf93650ada4d8458653658aee15bc5814b7f96fe5cc457c857316f92dfeb99856d26ca2dfab99c56d26c15cc62b69364ae5f0a3446a4fd7876a47bc7b5900883330edc0cc40c5817e0314332809a894f11347eb84e7094e1922a36c05528d95746323863b2ba1564e334876890c7564c31f8862ae5b1a441e18f48ae57164ca9a508185c607e4845920521020cf4b94c15524055c9e1d39632ae4b0e5c11583b32e4719fc36057218f425c7e1cf906cae3b0e6484c53ffa7fe109ab8dc1731b495c668209717a052231a984c44d086d1e263c49308ad830e94b6057158e0615fc3ba57138d8a1d5a803c705200d55ae37b864308ee55aaab8d5710ac95c460fb923aab4f16f4ad350398b7a195481c912a8f6f1edc1bd56cb8ba6220446b912aa49308b4b65497b8b8a1882360c97b0d821b1492446c1a0261b044bd570f8c9e1d5ab86c5f30bde1024a7850a9845e42a2b85c21f03ad5c26174823d071d3e567ca9024ae0f0b8c37b835707360c4ab82ce3702f2367ab81d33d067d5c061cf9050a00f19e480356ff8e26563ab7ec219067542a634990a8adf7026401856f9876a16043ba51e5a9c658348f28756adef1bdc020803f062d5bd60b38378a36f1e5c94d501d8cea193c3aa88d91fe60abc45591b7203952361e1948cade7365c71881791d1549860da926124595bc62fc88c8addf0e5c456909d22554c5637f84210cf24c52b76c8d1225540f637f903c9e6b16f479a51d78cca475ab75c1bd0481187637e861cadd3456488b56e78786218ab72c797265d5b8e8da8a6eadc317e445d56df872244aab6ec3b5072e45fa98ac5f92629578e33f95e2adb7094c078824eadb34fbc3f656d38b6616d47534f358cb23cd2747c6831d1e17b40ef96d2a5bb1b4496e5075829606ac83a834cac271a0c3d486652a6e584ab6bd1b501715b5637d95ed245e4d12b69c41b09495b462bc91e6ad9f1c0c55556cda01e1dcab65c3b106f15b261d98772914f08a445356c784560ed41bc52418ee61dc43169240ad8b239c8f34835901220d2b61c5f716315b061ab83f8ad7f0ed47e556bd8ce21dcab5dc5f7119154e62fb965c8bb7235c44888d9113a1bf436f86d50da2176ca9c8720ad731a247da56b78f2e3e9ab5ac3c325495ace36a86d12a891ace3598648a0df1e5483756b18f2e4782b57c66320c1412e37e864f0bfa412ab56c64f2aae4d7c3aa56ab8766402a59dc6fb167657b259fc6730cea2cfa5d3c5fd0bee2e9a9c0c5510dde1d02307d3810c1d13a627495ecad5305fc6dc458d8b1a4a6a89fc09f227d5a9e3cb96a0ad4b19c42bf87030ed95a8e2278436ad43161c94d569f8786512ab4ec09f02dd5a6e330879f1fed5a662598648ab730b2cadc5697857208341078720ad2b234c2d35693a41a51eab48c58120b14a6e1e1929aa88f116ca23568f9b7605e4726568d8ae25a2e3819070ad131e948e7568786c21c343a056858df61db2b41c3a92105499e3349266ad0311acac9529d8fd2204c94e567f811a033a131c263297d59f622a8043009e03e4860567b82b23f02abac46b2ae959e62999174acef17f4aa4519d84724672b3ad50121ee465aadbc10b2559567632c95b6a98b1b6cace4f5b84225312011c0231eb558563819614aaeb1364aba55a9878256a25bcc64f16f147c632c91f08f1f1bbc3c751df8cc2477a8fac6e723e9457e371915eac4b0af4b12567380fe1892449c65923e2071444956718cc61afab37c1fd03c959b60158240a5f708b497d55738e1e55cab35c587111159a61c98b30accf199c7ae46f58dea0e9c3b2566580fa13928efc79f23bd3d761d38f5cacc715dc8ba566191425522b2fc64d261f18049a2930f2a914c362fa930cacbb19bc34f56518c022b12983c0952ca11e4e3c99306acb70d9c7e953078b164c1a92dc10b24b559661168374acaf1944a95553f8ce654fab0cc7152c3159562ae8f518c723d42b29c40708314cd63328689266959460c287f2ac9f1944351564d8ce21a7ab25c67d1c2d59262e2868f1f6d591e32d8655150d472e34391caa1e7050c87956298dee13e427e84172c51591627e85010a9e1062b21c1bb2709558632d9560ac8316f432b9636ac7f1064280563d82ce3dcab1dc7a1203d58e631f8496ac6f1d3433f822d114558d629c9078ac671e8483656318e9a08ac32988a2ac5f08fc9a2840d0a5e13e29a2c6e3268958b633b8ac6aa131b8ca84562b88aa1402b14c127011154561179514ac4f1b8c32b85ce875719a41d55625845e09ba8eac69523a9588e2f0852aac4314cc2d1561f845e1a2415f82a2ac3b14a438a85e0ac3717f44645619886214b2b0bc6610f3e441ab0ac67d0af61dd2b09c6bf0c26437ab08c25504c21922900c2af2401583e06685811b495836a71917eac171a548e951c78b8a471a986c68f261958262068484ac0f45446dc56058cca1afab01c375213a1d72a9ec6012a7954263009508ac032c9c7b88b4caaeb1324aba55ffaa3e17caafec64f0ea957ee1108fd2abf301f4168442b8856))) (q (ReplayFast.packedGroup 6 0xcf412583c117ae2d2c04b93a6a73b433436d86d3062a18dc123863d0d7e26dc0888151196e329c10682ed03861b5cb3a939d1fa20cf41f08c6f01e641d42d0859d2e7e33ca9cec6450c6e074c1398fc729665d629c6c6d313f61714a73821f12f64bd622e84f8a443091c36b863d0db618dc2e49751074a5c2c7e897650d7d27ee02090cd048e1b4c9289221020a05848a589faa4a31b5c36987430d721d02910c2470b921b4c4fd87a5270e1aecb85912d874a10027e3c4590db61b4c18a815d1ef50aee10680f305752e8e12386d30bea27ec5d14f7b8082191431b827303a604040444c1d892210625d8c5c50b8e146c21b4bab84360b2c0eb4ba38b8a5a125b1c71d1fd5280e81386370b8e4b6405b8f7a936f49447e3831a8ed3010c2e3845328c23e8a3b1c6d70db617142e4833f051e49422a5d39d18ad091e2e286d315a626dc12385f51746226c3cd8bb11755091e12386d70db618dc2e4854b05da1da465b87631f2e076c641937905de333499e833f07aa3fda3b4c54b05da091c4db8ad30dae1b6cbb093870ed20cf41e08a03267a3052503c39318f5280e1c88ad91f2e28f456295e714a91da617682472ec22ebc89685c50c364334369973d04321cd483e975c8a97152c3b482470b8a186c4db86d70db6280c19e973d0f362b62501c2470db626dc2e486d314060c4cb858f9715b1280e36d85c90da60e941ea970b183a0c5a3b4c5c50c3626dc31b86d325ea2d922a5c54b0ec60e9c5354763936e2b622a5c247219a26dc36b86db0b8a1724369876314062d9418a83130ed2074c50382bd27860b240fd815101120cf41ef832511362eccbaf854b2719281e4db86451f022dd45018ccd048e433436b86db0c6e17142e48ca704e62d8c629837319b20f040fd8b4b06824e9c0888097204d1da636982470db60c4c4db8ad30dae172459894c503ae0cf410d83c1194e0abc5a547638c6e1b4c3b44247936e2b4c31b85c50da60d841ab8b990c362e8c6418a0716ca3e5c5929221199a1d8c12383f1194d281e56983611746171430d8a0724430f9c6804a078b8a0d8430d8ad317460d5c5cc8c83136e191431b86d31f0233349148a07192e1d8c1ed83f11f7233646538c53048e0dcc5944c97975607145984a07999a191431b8f9704de09d45038b7507ae49b466c837318a5321617992ba983b5d842e2861b23b60c924dbd75b2ed25dacb9c9761158a321464b87a70e6a26dc99e97672eb126de65985f50db61b4c4db8c1d270e2d5c1798c7e992f3214bb4976b0dae4e0455d4c85958a5ce42fa976b0e365da4569864f0b8a1664910873508ba5cf465c861f192e07f410f91a9190a31c4ba181b502960e441a9912b105e236440788a12cba079abb7c7a727015ce6bb5976915a65ce42e2976d959a17dc56257398da6226c7f786d70db62b14bb7976d136e29ac9bc973906365d94666576f8dae1b6c19f8fc707aa29acb9c8cccaedb151c192576b8e9e2b4c5d1975f2eb6171430d8cf30b6657a2bb4cad30b8a0d841ab861b174629acaf4973907ce3332bb3d0cd0dae1b6c3698fef240e44b45d7907d043e08648ec976587aa0cf2badc52f24435d6c569864f0b8a2b34562866f24421a7abb1c0f320e93f1e1ab86d70c8a1b6c31b85c50b920cfc92883c107aa53147e381fa970b19bc3398b84aec31b5c36d833f24a20f04ba9575f8f5657a2baed33d09fd5d6e56986d30bea3fbc5d157598da613e2babc3d5067d488645b88810da61b9c91085cc85f70b541ca82faaeab3214654824917b15d4e10c903a975f17145d4c08100fe187a5d1c5c5174618042fb8bae974717145d18ba8a7871b5c32286db0c6e17142e493c2aea3172412e974f8436075aba6c333054d5d2e13981d6a7874f0c92857499902172c670574788aa13f2ba2c00925954cc6998833cae87171430d86d70da610043a0845d21695d060bf817517fa314c9b5c11726d55cfe9f98cfcae7b1b5c2e286d30c3608643a0845d0c3d5cee5fe8cd904fe329a9d3d3a719295ce61cc8395147a4ca453f4ec385e20bcc761573787820ffab9ac45909d5579e11495e6ae67116c4bd57319ee611ac331849709ba5212b42cad7158a17e456656618c76190435f51278dee449a2c5c58b0f01560e5668ad70bfa2b4aab5c0ef297305140d050c58d124312861c459218550ce1cc88fca6cb22744634f89a4b23e229b0c65b0dc217f49ae9130a297185c30c8088a0cb05bc01394fea0971b848254f658f3e1d825cdc46125052e2e37e8f6496ff19f4b424b7d8caa42442fb966111cd2c36345870f2ab9229e32e88a695f30104a194aef816252e42b449fd8242003c0e549fb8f4a226a4abcaef16fe15b44fd8b7d15f2255c2c0871913fa3e742ae94fd138655ac25349fd80a2015429649c5938a270c018495792aa255c5be8aef0ada0b8c38c89fd244e560cab849fd96fe2bbc2b68b7d13fa2be64fd8b8b161a15d47a68af8971727ec2bc8ab496fb2dfc57789fb16fa2e6c581857917152e6e2b8857f16192df65778b7f13f63e745b4cb690afe15ec57c4b69960616045be49fb93f62c6c8a58b9293f72c6c4fd8b9b0aee3d345c349fb8ada27ec4fec6f7094d27ee4fd89fd0ada0eec913958320c9129e2af855d0a86418c31c8643094e2da427d514b8ae615f45cd8f9d170d) (q (ReplayFast.packedGroup 6 0x59a43698a1702f230cc9f984f8962f4e3c60c86d30e5e13e257dc0fd036110ee21d8ab715f63194b34938f1832190c67085630b42044ca6c8cdf17e24fcc50f8179186510ee58b8cdd271e306421d8b19809e33648464b17acd211345d5443b97e259a49c78c190da610ec2c784f916170574580c4590ab110ee20d843b2cd24e3c60c859719ca2c04619933d0a32337cb6f835719612c0621d824719ca2bec63296690ada1b5c2e2812b02f214ac2978a19143617e4b6a8ce30d72287257dd38f2bce306221dc43b19c92bde9c78c1902e205e462494d917e110eeb3485910b8a171c2c9843b19ba4e3c60c832518661b5c3bc8cd523a231940bd8afb15ee2c4c5858b010dc614cc37f931710ea2c5a57bc5c52cd216442c985c7087633743bc8cd5271e30641928c3323a231940bd8afb0dae2bdc57f85f92e72338a57bc5c50b8e10ec66e8afb271e30641928c330a12108466f8af702ba15642fc845d19c52bee58c8b0508422bea8e8d6690ef216449c78c19064a4742b9cc8750c352e562e28b94ae67044481353b38b8a4ecab7dc11127e55ba6176933cadbf171438d871d19c61ae430d51d18dae1b6c8e856698c861572b01cbb109f157ce2ce813f0345579e0ac90fca9b3013c66c53098b8a171c98454c581ee06c2a59c5c90b8e00f4b7d5461842a0a4481d4277828e09da9e1c20f28554eee04680aea73b0a548ae538f823a4e363698500a6df089439d9732a5eb012c10287b8a5ab0d4441a81c6862b1b6c3699751062a491a914c82f0699488610181e2a21f18f4322974d2ea543ae07580f317d143a63d3889aa18b0864b9950018bf217dc5674f7b9ef605c40b98bdc96fb15d45be4fc78d42406cb874f7b985206145f04cd9807e17242e3809f022600c2668c22b2c052dd65358b6595b20e5453f4b3196622dd4b348b64999b15448874c9798da30845ea92af18752ece5d98c6698f712642f04c27888611046794bb398b2175c6374bab8b8a171c9c74ba38a9631ba5b8ca3d077329fc1cb8ad8848f091c1dc879f169f1b4c31b87609697207c1294b37a3e2576497e4b2588ba088c4bd46bf8b925d3a1dcc3b90d7e08941b097328d7f0ee45d18247164a2d2c1ab86bf166e33325a5c3b91746091c3228b4b06ae1afc6668f8116612d2e1dc82470c8a18dc1ab82cb0d7e2e641374b258772091c59286bf8c7a18dc1f183e70d7d2c961dc8ba3048e191436d8ccd16962e646418b2527460e345a78b31192e2d92598cb3121d52d3e322863720012cc61cc8397169d2c965d183b91732320c66686450c6e2f5c13a824d16622c947c090e896970d5c1dc4b37973248a45b24b2f8b8a0894a6c4b1f977a316c1248c56860f075c1838272940b5ba439049b784fa31624cccc2717be05e46204973843207ea411c45d12f514e6040807f12f50ee612383b90a721b5c36d89b707ba0cf229cc3b90a72091c31e86db0c6e171c369882307c20f4c35f8313020a5d8499e815303621364b224823877214e486682470dae1b6c369833f067a054c41183ed06264cf460a8a6a904718f431b85c50d7e116c082821925aa18821dcc5391746091c36b86db104625cc121899907720bb41d683bb067e0ffc99e86b926f1266636b86db07a226dc19e43b992e6208c29c8ba3048e190c36d86d313325bdc18b83b9075e0f441ea8a052ec2044458f93f30ab92ca66518c8104922f4a58fc243163e5d52500cc99140231da58fc6d326de53721dcd0cd048e1b5c36d86d3067e0cf44db83ff0f4a0ee410c897b08ae4bd2500c24917892116104820d18e90ee61218cb7194e320c6378cd902963efc1249741105e2f5c42294072e760ee24ccc9730486208c8668ba3048e1b5c31e86450db626641d683bb204a0cfc19e8117204e027c4db82a7166e40ec10c973a936f17142e48a0092e714e44b989b71479281e42a8422936f1b4c9938a6a92e714e45d18973136e2b624b9c2ed219a091c36b86450db617142e483bb204a4ca419f833d022e25cc99e902726f2027c10c81fb13f70b1486249b793f626da500c2cd058a07ea4fdc6db0dae0ebc19e833f05da208c29c8ba3048e1b4c1d6933d05964de41ff82190f4a25ec22b845d09fd26de4118ba3048e27ec1658a051402091c22d89b714a9281631e86370d7e0f5466c4a0194fe47a485588dd158a5b7c41149fb85da0eb441149b78dae1b6c2e283c1058a0cf466c83ff04321e9431048238a7243345d182470c8a1b6c36983131f02208c3b182cd05960b3c4db8b3112e62c945948c15072a054466690bd20fa4bd24dbc6db0dae091c41182c5059a40ec19e83df075e0b2c3228f810a7226dc36985390db60c4c5b28b4f072e3342411c6451f021b4c29c86db062618dc13783f7075e0f044118a6b136f26dc5ba8c97140d26de7b8839911a231ec7c181c525fa2dc2411cb2f16622c9458f8b290caa53a229ccba3048e1a6436b863d0db618dc2e48539248e07640ed831b270e07f4121833d068232dc35f8ca707aa0f846668c6f0576052c411883327760d3229cc2470b922eac36d86d324420c544fd8041219a2e8c12386990c7a191431b938d196e1afc6538ccd0f5226dc10681510222409c562939d140228145ce8bb31696090c1398f7b1f8e025c21e8cf317fa14e4af94b4b97461b5c36d8fd11662) (ReplayFast.packedGroup 6 0x33b2647c14d027e30da630d0770f72200486881a301622ee40b88bba98af2d7c9cc8bfd17ea2fdc5f18bb517ba2fcc224814d0b42082c07785090f7d3026026804b191d2d860a6814b19652d7e01c8035177d2d660fe903b18e52c7e0b99555278d2c6661e8443186916e636d86d7067d07a62e28b5916c240043008b5e816702cc2dc843b0c8604142ae85b119b9034e08790f2816716e4069843b0da62f8405981e9195e13f20f4c5c7016613cc6348457083211e42e28c1d0d7231f439b8ce5177a187c6338c5d18b632b40fe804d0882053c67040b3809e114c07d80b303d257ec2798c690b8a31f40599461176631bc36b86d318ba1d0c38e8ac883d307a405986bd18de1b6c36984fd2cfa4d1c18b93728167114c07d8c1d03d2315c3698b1f163202cc27e41e998de013c02185c708a603ec20c81e9043a2e6404481632c5107a62e28c7d18ce110c60e8bbd006a172462e81e904861afc0ed8fd118b60bb462c80f1049631841878c09028e048c3ed92f483d3317410885c518fa319c221804d0b8e114c20c8479183a2ef40f484f318120c540a38c5b19c303c47a745b981a616e463840b389e630242e3841908f22ef40218ce10fbe1f2c40480b5016603c40058c5b239a59f462e4ce19812013c32286370b8a51eca5e8c2918ba2ec40ab93591f862ecc51a4cd9844a3f4a666c30f270d32be60e845319ca32b45de8c5b01e2171c20c847909e64dbc6048c5d028e02d43e487dd02460bb49c39346995b1724121970b163d32762da8c6498fb12c42f04c6381fa30ca5b0c5c516c22d6243acb95156d16e621d8875180207a622986d309fa171c20c94d91ee5034e21d80d30b7207a2620c64d2a7916e621d85b90da621d427e4c17827a496a43ac105223916e6b3482478b5e579a0f4c5c50932178436b85c718ce12746368453183a10645de8479006a03a4a3a87c90fba436c12384f318d211040f48c290a561424a688143154e07f429e85ff0e3625ec63741e990262ef40748035008e031c0f48c6f19ca443c62d8c5904fa08040f190b5036a31749d78c56848f190c3698c0909fa51ec61494130ac5034e21d80d3048e171c633844b083211e42e285e100aa010c3228c1d095a131c2648c6b177a31b492e818d0326065c6208c2918c6045c8328bb106fe31a42cd94e51959091e21d85c50b8e114c0828419048e337426385b909b2471454c8a97199a400467642478b8e114c20c85c50bc2131c0828cdc81a710ec67193170b8e1b4c229841908f2034ca3a925d0f921f143ee87cf24ae338466c84fd048e4cfc43a83dd07c232a243acc9d182e32bc18a94bd18f9091e08285b50dae18f41d783b7048e1dfc43a879109d6512ca174cd981a6171c229841908f251d43e287cf24ae497408286d70c7a33641d783b7048e1e142d78cdc99b3338466c91d1267f0fbc1ec8c9ca3a332641ee8cae99b313cc67080d30b8e114c20c847928ea1f2407480350836010c8e890c919b1474602381fd216a32841ee8cd699c3034c2e38453083211e4a3a87c50f9e495c13c87c90fba43440748035008e031c2e285c904fe09f467093a703f6085c10981fd196e320c85a94bd19e613cc6114ce1820a106c3698443041e1ee4670811d09fa44762da8cdc99c330740218ce1223a0144054811123a1447699f84f319b3114c9c885c70832041466e84c70b5e3362670c13b0b8e114c20c8105223a4cfc2798cdd098e16bc670533f8b8a17246068c0503f6085c0a08c10a23b44748e8cc0d0666305a88eccd5020a1b5ca3f40d3983a041420d80470dae2f5c221933f178603b410780d323a2054c66a911d176e51fe279946b0a4944760a981050da6047488e84fca3a330745dc91d1176e4e3e09e95b6a3a330745dc85c708a610642798bd12722142454984c72bcd034e0768453183a010c5dd80d317720614a0687d30fba1fa48e840d39776025410780ed0886041402380c700a243240a980a9021204445db92ad028e2f147e1821d17822efc13e81b501a64ad43ebc8170fad4cfe60e83f517b14746a3d810f176e4fec8e853178b8e115c20c8105238a33728e8c4f317a1337666e81b0a38b1b5c2e286d30b7213642da861b22ae1d02672c5c519c942d622094c299c717142e38453183a10645de8479006a023407480b10f921f143e780d304f2338cba98c5904fa316c672c6bb2169338e3ee804718de110c0f48c6909e63024a3d8c2919c631740a382110f79338e1938c5905060c8c63141e98886204c02386d30a5e51fc27e8c5d275e315c10594d118520c8c1938c6303d23162670c6d70a4a335466cccd91525337e2e386d32e8e106266ec0430b8e0214041806f00fa058420c96290da6105c27e8159285204a260ec5c708a6307266cd33f19b214142838c3499b3339c2868c3699ab054c9014cb180a2045ca594c8d8b5231960828c3382c206c260cc7350c352fc636984fc979b05640d8443b8c8610ec2ae4bab8fa202ba21dd7590b5210ea58bc44f17612bde02791c486a3080c1a8443b887659a49c78c190c861714670856329b22fc40238b1718ca03ac5d585a119be33949bf94130e6a1ce466e8c3319c632c409f8af7088608445e6926d00a6249c2eb8c8c979b2f3401a907898931af49504bab962e31949c78c190c86158ca6c8bf10226))))) (q (q (q (ReplayFast.packedGroup 6 0x35c22a84f319be2d6467284790b8a17240bc817f17722c6461e8c3128ea0a3c86892f518552fa62cc843b01ae13cc66f8b59020e11e422a80b3183e2edc2ce8c21184a1af42758499096a2f6c92e817902e62ebe6029413180d2d8622182169263110c83b491d82461f6ca1c48258b924ea49158c72860f191431b85c918ea0c1c5cc45d19f162d721b2c0f927390aeeba280b0842f043495641b9821a517a0dbc4dd175d035e10b86d30876114c27e85c708322d6405980430dae1b6c2e285c9036e06e406b85d106ca2d8407782bb104a0a3c10a8fd30112054419f4825994e209465145d18b8a041c26e84db194e328c2d09232857710ec02184530b8e10640db893101ae02cc10b814d16b217141b28b61006a174463e8737123a0aec87345d181662d642e3843b08a6106410b81b70086035c1b28b61006a24c40a68c27181217443de87c91239035e0db86d309fa014400f806f219a315c9d780d6923b06dc0598217029a171c21d8453083211e45ac80430b8a0d945b0891d01623eb40459391026e409a498c6d309fa17240fe8c7327524ebc0ec876300a2041cb14491d806a02c4a3a800b17fa2f949f68bf28ba306dc0598217029a171c21d8453083211e436984fd16b2010c2e4804f01f60d945b080ef0ba207f4639962903b10d9636b86d3123906e60db80b3042e05342e3843b08a6106423c86d309fa2d6402186d70b8a03cc18481b9009e03ec63e8c2706ca30242e88b61123b3e8c3a145d1a9b200d43de87b10f9202c4045800b011e4acc6224365836e171421d81b918fa309c369845309fa536418480b301e6085c0a685c7083211e45ac804306ca2d842e8804d123a249449885f919d9174601a8f4f0f7a090c12487c91fa2513c62141b98da610ec22984fd036e0c2405980f3042e05342e3841908f22d6402181b90e6e0d945b082bb0ba12d865eb8bd3104b16849bb84d9172d0d9636b86d30e860d945af47cd8b8a132426392328e6f171c22984190b8a0134023891d124a2fcc5fe85f70bc2132449542bb88920aec5fe45d1806a1ef47a787c904860924a3a8fd117c50c261078207041a320c9d78cb68577171c21d8453083211e405985c5184e11242f084ad0932323c67e41b9816603cc15681b7042e05342e3843b08a6106423c8b5927524eb40dc8035057632545f284492acd0aee0598b590b8e10ec2298419042e06dc0dc8035275a0ab49d480f3029a11e415d8bfd17ee11242d090e2857700d42e2947504fa1f243e287bd0f9e309c63d92568373191431e82ad054a17145eb8bd3176a2f042d0827d1496293452485f7261506de0598217029a1b4c21d845309fa171c20c8b5900861b5c31e86450b8a339465681b906120a940db8bc1176a2f4c5e1827d0b4223e405c8b1f14921cdc5dd84d90226419430d85ad0e8106de9d6843b08a63394059814d0b8e106423c85c5006a06dc6518c8717d21684a3a82bb0f92434439b87fd1932068c10190b50302327c65284ad0bc10c260dc86d309fa1b5c36d85c5009e31f439b8341067a0c9429283c129a906e60298308836f02cc0a685c70876114c20c8479036e324c5f285a1297651d20dbc6450c7a10ec2298ce5054a17d42e3841908f202cc10087cd28ea09f43e487c5149629047be88130f9e078cb3f93c7036a06dc0dc817f06fa57642e847cd8b8e10ec229841901661b5c36d8bf70b420aec39b8beb06824cf4176907485774db426c8918842f171c21d8453083211e436984fd16b202cc31e864517a203bc61b87c90f9a20cc412821719ca32845b08bf50576014c85088f904fa32425b0c43b08a6085c36984fd0b8e106423c8b5917a202cc0778c370f9a20943e48833009e0aea501c22520f90aee21d845319ca32841848c91040202cc5ac8bd10da613f402186d70db6172439b8b6106820aec99e811102a25c2c6668a028613114c2e290c504321cdc928861e842f1b4c21d845309fa171c20c847916b22f4405980ef186e4344657803519e6085c613923519220c2497a4c37816251d40478bf529b23132184cbd10c8a18dc2e2938b16c20c249d78275198631fc1268a34842f2d645e88caf184e33cc673804d016603bc01a85c70876114c20c84790da613f40218053186e2fd407d94d928c23134650808f041e02c463087c9267a085cb144c3781de00d42e285c928ea1f243e287cf042e07ec13c967f02fe05e466b8333186d085e0fe821716c250aa657c5c70876114c20c8479016617142f08c7d095a12645fa8cf1191f060492e4b5f8c7a19142e285c9042e07ec7e18321020e45e25accc1d08752cbe028973290571bac4154769a4da158a39bc4570b8a455c3b48b2e8577171463f82490e6e32cc15d83530d321c6c30d47378b8a1cdc67a40d7816603ac2e2843b08a64e447d68c27191e4e6460e8b5f01ae2f5c5e88bd317722f3c5df85a10a12082c3df40d7887630745af80b301d6171c229841908f2010c31e85c9011a51d43e487c50f7a1f3c0fe8c7316b2014c13c80310112033c08380d702f221141908c2c81a705c40694c578b8a10ec22993911f5a309c9cc85c7083211e436984fd183a02cc02185c9275e2d7c62b804f01f653640188fd3011607f41108c61195b03cc0778bc298c3323c63087b921a202c45e885a117a5309e6138ce70892) (ReplayFast.packedGroup 6 0x1f166298bfd299233f239bc5c517b21f345eb44db8ffa0aee21d80d7015202cc3ed941509e6337c23c82bb28f630740dc80d701662f4c5dd8bb90b3a504c5ea41b9816602a40a28037000610ec06b84f319be11e460e8cad09b61cdc0dc87fd0ffe0aec5e193c3179d06e6059843b183a000c65681b88e6f136c21d80d709e6337c2e285e11f5a1324263854710e9136e059843b183a000c65680a9028a1cdc26d87c528711f3635c8c188f8b02cc21d80d709e6000c65680a9028a337c23c87db0576048c5e282ed05e64e1c5df44db816610ec06b84f3183a000c65680a9028a337c23c84da8e6f02cc21d80d709e630740018cad0152051466f847926de136e5eb9439057743443ed82ba836f07f421d80d709e6337c22a820d040232dc64481b712f6014c2ab907c837302a40a281aa816b3d342ac40a98876035c2798cdf0b8a02a42f08fad0a8e02d4264861a816b10ec06b85c501523eb42a38543016613cc60f937f1842167455b85e119be308c2648b94815310ec06b84f3183602cc001843b01ae13cc60780f319be11e42e48c1d176e02a4611936f1822052c0dc81ab0ffa434405a824304925c2c60541b98876035c27980b3183a2edc9b78c11029606e45ed8cdf036e307c22a85990b3a308461284b503d31ae427541b98166000c21d80d709e6303c0798c1f19be11e4a3a90d10ffa06ac0d0859d02f205cc5d78c20815310ec06b84f3183a2edc01a80b3009a000c60780f319be11e422a80430c7a19142e2820f088606e4608816316be02a460680fb09b6175c1528bdb28ea09f43e487c516861ef43e7819d2cfd06e622180030876035c2798c0f041e30745db8035016601340798c1f19be11e40a5942b21c61f242ce9475289e30845ed94c9180d02a6001843b01ae13cc6078c1d176e115402186450c6e17140b18fc3181a175c0548bdb009e430c9ac821d1816092451a40a98876035c279845502c6010c7e18c0d0bae2edc0018c0f19be11e431e86450b8a031ca3a827d054a1f244bf881301124ad410e81b51815000e21d80d709e61154021810719ca000c61181b9183602a41088205182250f460641b996b210ec06b84f300062edc66f8479016617142f08c7d0e6e12645ed817924b902a605980030876035c27981b91822052c5ac8bb701de00d422a8ce5184602a4026844321c506e60598b590876035c2798003176e03bc01a845519be3394611810708f2010cb3e90c117b60144022805528ea301460d87c9027e4a32001c0a90876035c22a84f319be2d6467280b30db61714369800301de03ac5eb8bb518fa5184b3e8bcf17820c5418b8bc50bae2efc1798b5109b215440f44003800606e40594737815210ec06b845509e6337c67285c50bc23eb45d884c9098e151c43a8c3c800702a421d80d709e6337c5ac85c518122fa40018bcf0f9a1782001cc0917d22d8405981450e6e10ec06b845509e6337c67284790086309ca3a80b10116000c00492ad17f24bc461580511762409c08b8c4a9857171458c8c7d17b92fe606b843b0b8a2fe463e8c2b18952fe65f9937f17f130ae2e28c7d299233aa604c7370876035c22a84f319be2d6467284790166010c5eb8c2728ea314c5fe804f29924dac67e92f118792fa602680b3028a00dc21d80d709e6337c5ac810708f21154021844316c24e3c3dc92ad0fb6002409180b105da2ee49238051177e4304a5e8bc496c310ec06b8b59020e11540218211041608145b08bc5287a2f025b0c43b01ae11542798cdf19ca11e405994752782090c35f8c7328c22f8a39bc43b01ae11542798cdf16b2339423c80b3183e2f4c67c8b61028a03bc674804d08861cdca3a80b127822fdc004824328c24ab435f8c728e6f10ec06b84f316b202cc5e980ef183e06e60a294bb01532d6421d80d709e6337c23c80b317d202a45e980ef16c233a40dc8737189d2d8621d80d716b22f4c2798cdf08f211542e285e118fa4dfc5d8849917ee33dc61c819324b906e6059843b01ae2d640548bd301de11542798cdf19ca33e45f48145006e11e422181b917ee51d43e490d10fba50ac97a947b0422324c61c8327196906e621d80d708aa2d6467280a919f22f4c5f480b30086013ca30936b19264d2c61c40a98876035c22a84f316b23394059819b008617142ce80a9009e31f4a30967d062a31cc0dc94c926d633f46758443192d06e621d80d708aa13cc5ac8ce501525184b3e831518e6171463e8c09016616745f481450b32041c5b086bd09d612d467e8c5117aa33ac077844303712d8605981450876035c22a8b5919ca34045ec8c5519de03bc5b040a981662fa45ac843b01ae13cc66f847918624dfc61580a9176a2f7c613c0ef0e6f5054906944e815310ec06b84f319be2d6422a8ce501661cdc5f48145020e11e402180eb184e01440ab80a9011204240fe811f255a1f7c3e5947517ae110c5e74c31816616745f485990876035c2798cdf0c862d64083847908aa18f45fc8cff17aa1af4a3a84eb0f92130c3ee8bb128f630ea615cbe90876035c22a8b5919ca041c059804326fe504c6138bb517fa2fcc5ee8443255e08441028beb287a2f92613cbe90b3210ec06b845509e6337c5ac810708f2309c615947524ba1f2424c87dd09d651ec35e8c3e98572d6c5dc4c27816603ac0a280370876)) (q (ReplayFast.packedGroup 6 0x45549a1912a833321a42a58a7315ce29fc2ba867d0dee295c36f86fb0eda238c37987b314ea29f47b89139232e28a453685a11ee659240b38a410332283a573d48314f2152c53986d10dde29ec5738a41233e164c2c88a6f14e22bfe37f85332cbe29d2573d48314f2152c53986ef14f61b7c33a86f314ea29f432a860115ce1a7a57bca6d0b262222573c8b7116a22443d9903d227229c4ad68a6c92ff1bcc53e454b8a9629fc3cb897e93cb520c53c497f8da2161c7fd92de8a97152c434c6ef14f514b630086710caa1bec29690708a97152c3d48a750de629f432a86fb0dee295c5078f9d14de19f4ade858111ce51348808391073228a4a818a4109b20edc0668a6d08c221a22a5c6f314fa29d437b8a570dbe29e4507854b1f3a29ba2a5c6010ce2195437d95bd0b0214b6473944d167644049a14315aa0e290206bc3c30b150176001840d0da6017406b8314871b007c094431580ba1f140738c3281af16d427c405da11a017402b8003081a17142e480d7296602cc029805517c203b462d922b08762e8c5d989e481af000c08980d6816700f42e485c715ed0176059897f062a0174078805718b6039c5e68bf080bb1d8c05980e900ae0174a3083ef17c101763b1843b062a0e34984805700ba018402f80030a5a0fbc6348c591766319c2028509084e517442e800f27d514b63b1805707de30a21c6c6d7071a14aa18ac97f01ce30cc22c897f016603c4074805701ce2f8462d8315096a13ac35e8c70862b1da402b843b28c22ecc6378c67009e30a422c80e70006103436b85c518da14b42868b9113a2152c860821b062a0574861497f816603c407480570006103432186370b8a1f144bf85b5261216a46148be118b6319c6358c6d0876518428684811766125c5bb497f8dae16d42d48be10ed214b240ac6430c6e125a3e2c003081a5d622e5c507021e0624879438d889a4e42059c0b306e7000c06bc40d271902ce02b8bbd01662ed40768bc307de1d8a059c057177a039c36b86db0da65364ab8815928d5015e03080e7000603bc07580d701662ed421d946117ae2f043b48bcf080a175c02b8bb906e62eec0878171071a109c953939a871b1da45e78003081a190c286850917aa2f4425a85a908b24f4a1b9c0030ed22f3c20294d929922edc5ea817d0a1a516c45f405781de02cc06b843b17ae03ac5da946117821da45e785d706e6013c9b5805686e7000c2e280410b96278a02bc0b301de035c0758bb528c22f0421d8bd70ed22f3c2eb804f00061b5c32286db0b8a2eec02b803f02a21f145e4838d14ee0dcc5e58295064a53542928bd5218605dc10d8b130b97172c5df47c5816603bc06b80eb176a51845e0843b17ae1da45e785d700065d445df85cb07a22eec2e2881480af03bc0598bbb01ae03ac5da9461178210ec5eb8769179e175c07380030b8a1f14ba88bbf0b96015c26d8815979605d45894057816603bc06b80eb176a51845e08bbf036a000c5db810d0ed22f3c20280570076022c40a8bcb02ea004c3fa8168902b000c21d8bd7177e172c5db86db0da60a54a6a832317aa2f1418b817705e62b9a3e2cbbb0c8a1b6c3698bc9071a1f145e5829529aa0c8c5ea8315062630540bb8a0c8f8b0dcc0ba8a0e8e6f20c41a640b38b92035c91580eb00061b5c2e286d3087602cc5fe8be30b961cdc3e28bf5102a0a3c5f7897f19620c9c5ef874317d605d438e8b1492ff2fbc5fa8bf30dae2f74295850902f62bfa40ac0eb01661f1439b8bf30006035c21d8bfd0b9248ac5f185cb17ca175c40a83f1180120565fa8bfd0dae1714369874317d61c745cf47c581d602cc39b8bf30006035c21d8bfd0b9248ac5f185cb007a039c2e2845912fe20545f285d713ca1f124bfc459000603ac059873717e6101406b843b17fa17249158be30b9600f403080e700a2055c044821517ca175c4bf8851082125fe0da805f27d5205602987c48e6f035c0739309089a1cdc2568055000610343699603007a1b5c29487c5a1821d8a3b4c4b10e6f17142e3949a89b70a5406e443b88b6339215dc59d034906e62028422836f205409640d7995a43ac059c04f0153000c20686430da61da42804003887602cc00180a9183a32b2054c0b30152051426d81a1037210ec06b80b309e6337c23c80a916b22f4c6138c4f008606dc61c805128264dac67b818117ed06de0dc873719f206dc5ac8bd3015202cc957817d08860aea39bc1b901ae1f3467d41b781ae000c0dc8ca316b20c1c0db936f19f106e6059843b01ae13cc5ac8cdf037202a40a2800308f217242ce82bb163207f439b8c27060e1f143e487dd024651ec176897f03b21f346399379064e30f2183c1fd041e0844105830719311cde06b80031786083c39b42bb96b202a421d80d709e6337c23c80b30576309c5ea937f179d0aee059843b01ae13cc5ac82bb0fce337c05484790b8a2fe45a1810b28f605e43ef939b0f96140ca3a8fad179d2d0e21d80d708aa2d0c6758bb118752d0e9bf8c352826312a58cc0b30372167421d80d709e62d6415d8cdf0152051401b8479009a106c3dc84430e6e309c3e287c90fba51ec4bf87cd18a633f4a098b1892ff33fc61f941318a91f16059843b01ae13cc66f8479015206e439b8c270b3a000c2e494752782090c3e287cd2e165d523e6c5c50f99) (q (ReplayFast.packedGroup 6 0x8b41d991e91082228c22f849692df00cc4c0804112ba3dc44d09707132525ae8388969a01e57f24b3cf831ea615e41da924092cb239c4afc8a12c99252e0ef936492931bdc1b5873e925319c4350492384720f1c95f4033973e00ca310c049271d182638486110e7913fe3739138806700cc5d7893680671884019865f22121b7c37b8609125223447a984ff13b23e7449149299ee21d5c1cb898892472e44121874b124619f42309021133a273c115895f2071248e5c8807700ea006c03c807b129253cc84889c08c132e4430491090dbe1b5436880330c42197c37d84ff00ee00fc00b8043077a3d841c8875711ae224427d89d9027214bc8f14657a042239c450857b22121b7c33e865b21320e44a9b82ad2cae24a2310cbaf1722182437d84ff007e006c021807b0c421a2488d897112d21b847ce896509f62d644ec852f12ce10cc810931513c646244b546219722182437d84ff0c4225b44b486011f3a278c4b289d92042259a310c03d008208bc4e582bd04e218e400b8015291118264f48609175e27fa304c0330cae13fc23c8b910dce182488d896f13b22754381803f00363e74b2289c70dee19f42bd971d1329182627f89d913aa2d640198b91003601e403d86251f3a271c2198461250645f44fa403389fe00fc0218033176e26ca019c4ff172218844d6876b00ee01d401f803d0066006c021807900f613ec26c89d90b6616a4263862513ce273c219894b1a7a5b4c7a38e011e663ce40a280ef0c125072310c4ff007e010c5db8b910df6188429785431246230c46893451362446c3ce8963136a3dc44e6898a924726a45c88f5320423e744d34621807e010c27d44ff972200fc021807900f62ec44df892f0df613fc4d589230bea18844f18bc5134e13ec03b807b13b5248e5d884ff137e24bc5c886fb00ee01d403c807b12924a244d785f913b913fe49789bf09fe17e42fa9289124526f60249146931b2f1480791ac89ff26f45c8892f0df626fc5d88bc913c602d45e28965175e27242b384ff2cea1bdc0e2898c979301d403d911b09d927b60e2967493bb278c84849bd937e24bc05a89bd17922774aaf8b910df601dc03a807900f627b25e4cb910df601dc03a807900f617e44f6c9e312922dfa4f1c6e3007e010c47288910e3e14bc27d49dba0b61562467d08b05c6416c0fc8717119d26fe4f489bf13b513fe37d803f00861b848d684ff11ad26fe4f18bb100f201ec4d68bcb179218844df8baf13d926fe5c886e1235a235c46888911ea640f45e289cf20b626fa5e5c07500f613b24f1c5f513d22f244f385fd13c52f264ed89e9176226b45e4961713d92f268d688d11ea601dc03a807900f625245c8909113c74a244f14bc58aea2dfa5d8cb910ed62ebc5d887ab177f13245df4bb1976217d405a8bc30cc6441a5e1c07500f613aa5e0c5fd13c52efe03a803d008601ec23593d2976301e403d8bbf0d122ec44bd8d00977f01ec03b8075007e010c27d85591e9a13aa5ddc56d1111281637082f705e628125dbc4fb0b5222225d8d5d11f692e465c8893c975f00fc02186f30a0102d603b803f008601ec05a84fa973f010c01f8b9e974714cc37f8722973f1bbc2804b9197220f147d48077007e010c03d95910ab213ea5cac6d50a01272e1ce89ca97232d64b5b4b77831a061470f4b619ae606246a74b5f9ce60bdc7434b59807e010c368850093e3394c90a8e189373164c06f49598cba33424a8c08d01d22eacb3f494b93e215ec4df481ba3e20e4c40d4949929602242b69535137225644a4894d88e23fe227fc891230213fa4a4c9490aea15ec4a889d91299278638c89d78dee49e24e5c2bd2a6d26e64a580890ada54d44dc8f79139616042bc89bc9397272c2bb89e09373252c044856d2a6a3e744dc89cb0afa27644eb49b98afe16044dc89d9807e010c2a184fa939b0b6c1ab96f693770ed416a83952c19252e2b69535009e01544a589bb16b227324ddc56d2a6a252c4ec8958929f014c02786470c7e0aaa4a5cb5f16c226ec4a7857b129526ee2bf858113752d8602a80510ada413a5afc055009e15b45acc4711f35276602a80510ada15f482789d8968703ec5a14b518896594a5a1c44d0962139a58cc07f01064e5405e4ae78cba5b724bfc21510d30f7419d454b82e204fc9cf44a589ea1b7218ac20d2ec5066618a8a7103323d3453743158a9629cc18a853310d10c565738a7f0a9629cc2b8831514f21bbc5a88a7a862b21a45738a7f0e06152c53985710dbe0c5453b8b1921210c5618a84a512fd0c562a58a7315ce29fc38185710dbe1b5446b88d111223d4c3b687710cfe0ebc18a44a5833229bc2a58a730dbe44e42648a6c8333152c539819914e21bbc53d853316b22d0c53c84a514ed2d662a58a7315ce29fc2ba86ef14f60664538853316a1129636f86ef14f62b9c53f819914e21c0c2a58a730a6615d45bf88e511221c7c2fa928914821b44341910b0bda077c20d84a5141d06664348199168629dc2a58a7315ce29fc2ba86df0da21bec5bf88e511221c7c2fa92891482283c7478a7916a35b5453a4b438a9629cc5738a7f0aea1b7c38086ef14f62dfc58cc8e511221c7c2fc8a748333152c5398ae714fe15d437b8a570dbe066453b86ef14f62dfc37988e711ca238c53a8a7d220222443d986550bf2) (ReplayFast.packedGroup 6 0x1bdc99343138dee0c4a4e6c6f72709272e0ad815d0e890b061e082c103de0a824e4c6f723e9271e37b915e938b08bca8b49c3a9623ef24e0c6e32a8126fe3a4956091271d2cb2546eb8dd6224a4dac3b72c1d209e3758826936718e49dc49b18df653e24d7c45b25a126b601d941c9357005422e8223219d26a60ac8fc1236a05ba4d3c6f70635268e12f94be9343268474d8ea7032e35da4d0c9a11e5e05fc6dd49a1830606046d4499d873229aa4cdcf852a9926563d98f6905aa447c3148374932700540b6863f08e241524c7cfd90949262e7258db902f23a924c2c93b120e46b4499498382e6355a11fd5ed104208fa4c0c547049d25f62cb888892f30ed4b7749778da214aa4bac04f00a225c60bf817b1ab125be00a823d294509a616d922284b3096413484c1097619224b6c27b04024a7218bc6f7062d25867e484c1293d257630990048143448c07180df09d6139405086892949255600a944692a741742ac494582e204ba42cc0eb163d108e3ea885901a200342114943880a10fc20842ff843a0bfc9c2862528361a0cb8849378302068a479c03501d21ec245cd46509f522660a1859b0f7d0d8e1b19244912b537405f82650135219638b87190da220a67d68439089e13e23bec70b22051d7616e919a8bb3020403f862285fb1764432849e85f70cec8ee833e849f1bbc27e41a788b23122070c0ef289d035e32686ff0a664c3a06ac6ff0a664d12065c6731142219c0d340c986a64f54099407b95b2159c55d4079872608ac16a81c50dd6196446c88d711a2440440e88291f063d7c12796db05f60bf41bd8447041a051c10b4077828605047874075a642498a035c143025d010e1bf81170689010611c82a2807f19a401ec26d04e606f40ec4033802a041c7d090c10e7d006e14192cd0016035200cc01500a243d200ac9cd0029005e03a8dbc802b250c0358077175e00cc01f8041128a005c01e90b100f6010c00a898512f225f4327801b13061bf47018a051da5005603d801900f200cc4a2806b007a42c40fd8075002901ee4a2806b007a42c4479807900f6187a03acf3105063ba2021c94500d600f48588017128623cc45c8043003627d42fb89e8803700f400d806a808726bc2fb89ac802b00f400a8075006624dc0708da7003201e4019894500d600f485881fb002a01d449b80e100ee00fc0208d831afa352413d82f705e6363c6ce83e31b2900f61e1806a802f01ac1e188f3002e279c0358945265e225456789431362006e01e80430efa18d4b1c401791e62ebc4fc89e70caa006400a8017126e006c4e2803313022514035807900f6254c2cc96e5086a187c4f980c913a61c4406b40c980ee1ba44a1801500ea00cc49b80e1007e00f402088c90842226469b8dfb1b5a3b2c3d982f701960324577875c92a723cc49b8bc2928b01d403d893711e601ac3cb84ea928701d403d88f3126e11e4273493d8dd257f249bd13500d524be1df96fe9237193cad1491382fe0644709477d8e0e1df2485c2f31ce123de38983c9220923cea41806b80d624f2126cef31a52093475a48b9912a2f02458c6f725c1225630085f913e501ae5d7806a80ef01dc03a807900f623f2035c06b126d195e16a924a8c670e5405ac3b312b901ae03a807b00d61a6431984eb22121bbc05a863380d601dc03a807900f6442436f86f70dde27647ce88fd1216244c48d892f0af614b2035c8b1139a264c3748033130219fc035863313be44e44688f530cae274c40fc7031341195e0198981007e010c9ec8acf128a2552319c8b10c6627644e94633806622c44c0806b0e961c0c7ce89c313ce195c230902112da3cd4473447f8732196c2de81c508fe3d7c31991b911b2207445c88a28c6711ec2408b4b0c6511fe1cc865b111a225444088a5103e235c129847f237122c647b88b1128623ca4a2c6fb2bc5250e4e6803f0086250c4c78f7111a23d4c4a286fb0e0627a49ec89ce928b578c4a9494380ee01d403c807b286608a433f806b0e9601dc03a807900f644ac81c88d92202250c23e8f5f11f9250e89588d9103a01ac114865b00ee01d403c807b04a6071447e48b988fa094a458c9cd0cca01ac32d894311ee25bc458837112c248e2458c03d008222c41c888b8916325bc47b867f128601ac32d917f0df61c0c38088b1133a27544e882e30b8a488a458c03f007a010402188b127b2268a47bc03311ed250e019894507660ed44a14945806600f40208945116225da4a2c3b712ea25124b1c7030ae24262035c033007a010403589cd12e255d44bc898b12c6266c1d98994933726b432a803312f200f402094e9132b22c44cd4975807a01044584971939a01ac4d8899312da279c32a85bd12e12576116972280d727340354947872e1b02035c06b134e197401989471302264c567867f12ba0e644ab944c928f25d47b888d11ea600cc4ca84d9128d26567b888d11ea600cc5df8947936625e437d95e3128d25d632e803300ee01d403c807b12ea26544c5867f177650cca2649a78dc21ba44ca406b80d625be37386e9131d01ae019803f008601ac4c0896f27b219fc386836111a2274cbb78f530e06277c4d0c5710ed901ae3a78033003201e43d2806b0cc625e4377895d265a266c0fd88ae93130ecc8f449718066260433f874b007a010c994866b1342)))) (q (q (ReplayFast.packedGroup 6 0x34ae6ac8e7102fe05ec6a64d1b9a5e24c469542218436088418846a58d4a35a40748d1a9e8f396c6bb81851c45252638689489b8305e40be8d8c988b04fc6224d41829604fc6e0491d828a2472683cf7f1e8e3502186c45306191a9e6b48e1303263a02352c0ef01d6341a313c6a70c4e1a9268fc64f0dc23f1a186c1010619112e02a844b011125b609f896c8c43347c07886209a0b03b40788d0497572eaca214f99821604c2310ce771c42347c103824924d618827c4d1770a013e1672781791b79345e0bc8d1692db05ec4b64f7f82f205fc6e14e3f82f205fc71f4f059c063c14727430d861a51e2498c04d12613d3e0c6809502d13d1e0bd8d469a8709ec13f8d42988b05e46224f33820213b2787c1472572048a785c3e72ead3c162ac85031dbf22fc76ed21b28f53b660ab85589dab00ec8b440c184be0302765cecb1daa083c1008edc9dab3b2c76a82051ddd3b2e1018211041a3b62763cedf04023bc275cc2f105ee3ae2760c1a121b2033a747d29312853a1e09e96d916b90bae1de8f61233a0e241754e738c022cda738ce091ca605e46af4d599ab2062c0ba81871a9d35664f8817302e235520dbc27d036d2dde5b08b7702e205dc6ac4b619ce22ddc5b04e719aba38140c98e589c975a4c0574dfb8412083475a424d849a2ec68998bb09beb114c2764def92060e5c49d430186023ee26dcc39704561974b8983749b5b17f430e4d9d8dee171438b92789b2b16ec6c7c15f020a25524a3c22b128d01e646c910100f247c26c1c78b1f4d358e32e9724981f013c607400b801602ba6a4c453254134de0de81d499eb009406e42a7813e029415349fd828e0bcc4fe4cf3a9524c02678c49128ca00a49bd4ceb8202114ca2841e988b607a2673c14d21ad139e08386bb08b6139a5e5c1bb0526014c22b8fd12c222f2c9754c53821650621a2d2c9266d010e7b1908b05c608e41e687130d260cf41a282a30556010c0aa80f918a645025bbc17316ed339604195f899c308640e04cdd9d8e3c2c1798df49137155c2aa8fc12c7d1e6e095883b02e205e46b146ed8f363dfc1d386ed0e1a226c66e86ed1fee18dc6704ce3810a04a46364ce189f214042ab941e99bf3fdc31c856299bb3dfc3cd92db26020e7ca454cd781f20222668c557259e04e2661c05100a60cea65bcf6b2d7932ce029821901111d96376876499634f645a8877c995f1c2430f4cad8102021c1684afd8e1642fa579cafd0af215d42b88af2994b383c0bc8d6485370a6c8918648994315e4b5e4c9f9d823c141798dee992f4a2c7e8835a992b11d423b803085bf0b7c0eb4be38b6a06bc0d684df17c5324610690e2991f0e44b1948d38b4e234c3ad4c898f421d921adc2db06b60c5a643c5f723e1321637188811122173c39081c3068e0c4a641d52511cd1d1e5db874698ff1a3c11c83c703f2422c4679511013e0aaa63dc085234531d6328965c98e71114208496992d25a32636d62b09f92d2633b8671169131a60868c8492db25b4a074c618216446212dc10104b6316604d947098af03dc9ed4995872a265262ac58f0861314ea25813898a329d41cb8ac29327043c0c28168929f08e484583c7129e264a626c39b224d312616d8312836f080494e87d3019e002400581b6988b03a4aaa89d298870ecc90b4c3f873e407a61dc14f27e130de109955898630ea48284c2b855e206a309c1f10c264d42239c45b09d910c68fb903f043207dc21887170d1a55742929619026e055c2398c0f0985309e1579522984b193c912968c984702640b74c2188a6139a175c2eb08e5307e4649029204130762fa90e886df077c457436d86de0db441e4c1b8e76100260cc7a70aa2473a60ad1ad212646c2608c7972af52cbe17892ba802b00545974c0f802a430a606c0152295302e00a946c981300547c44c07802a58a2602c0152bfd300600a925897fb0054a7f4bf9802a425a5fac0152a3d20f600a883c97e3005486f4bef802a43225f5c01529552fa600a90c097cb00547d04be3802a3e622a6c0150a992f7e00a92d8858700541614bdd802a42225edc01521792f4600a903088e700542394bcf802a40ca5e5c01520592f2600a8fc2978700547d84031802a00c2044c01501112ede00a8fa28c2f1bdc1e983dd07c20f645db8f8713a20c4436c82df05c246f439f8161043e185cb85866517860c340b74bc3802a01b407e953125b12ede0898bb717830eec0b74bbf8496421a5dbc3e107b20f741e9802701322edc3328bbf23b12ede013811304662edc5dfc72f2e161d125dbc015014a029c00e80270e8e044c973831327021b6c16e8649239641943428596846709cc11a823302dd2ec669982491d892ebe80390292c292e7eb66970e97231a4c34581fa96b3005422c90ac969743840c8817f1c452cfe0a0812c963f0b2cb094aef8cb254224d4c1131351254e0b089528a97043c2a5447f8e9211fa502c0ef2be527fe02690b4914f1d2445344a78b06129a4fcc6e3262920ae32c882a92df02944b7481b8456206a4fac153036127ce31f970c93d319f4b7c49e783fe49824f1c6e12d59209e1c9882693bf04f495e4975830625d24eec0fb27c106e621f81b889b703e426d48cf878e233a2c5c7110b15276e389948c93b30f1485449d58ce22cfa4e9c0e92cfd274637b91a0939f) (q (ReplayFast.packedGroup 6 0xf541f386990dae1b6c3d583a72e050e062a3869907da0f9c1ea95d30f561cb41d483a7073e310483a8381226e1a64ae987ab0e9e3d347178d6b251e5cd46c984e30a32145c28a8fd522f6039c23c8913250205bc0458d4110fa15ac6ac8dbf22fa2c8c66e8d7119ba341c696817f1af121f66878d4110fa21fc3e580b1162a36fc107942b22fa346c6918d1105e62c8a58acb151c7e342a620c5470d320f54ae987ab0e5a0e9c620907487030e040618fd51111310689b8501081a3d346208a1ea0eb3d3434c8f7309c54056600833e9ad74a3c80a4c41942619cc6208a18926f03ac49b4b9f8ce22e7a6a9cd531ad52dde0b38b76984f194c6134945827e2512832c64f2a9125fe1ae897ea0ab0f1c840504f83fe48da1c0c11b07013e6609e8f9895c31c4c5704cf382b22bea5c8c21f19e516ce0ff94cc834f16cc0d3446f84262e42215c46f0855272633a953a9133012444c403388b200ca33cc6fd13910bf633c82fc93771ba44dd452d8dca14b281dc20925a93bd6337936097f305b45fc4c058e2a3012765c37f07fd362e3f288be9aa339ec71381791b09244e6c589131aa205ec6b44cb7876a32da760c17d0302355a6accd59162939fe73f8ef4996f32dc1bb4e7faa5e39fa717cf4d26811a7634e8601158a51345614e019c0240ec78a4d9381f65cd2105cecb0415264e04a89929b0f03cc6c34d2d9c5e364c7608d2c9b0f08346e74d7b8dde1cfa6bcc2f31af535166a28d8705e635e2777d54f1ddd40ee1798ed0a073157c7ce948ea067165c818c4710ac540b692185cea02b1cd48f9500794f63e4c56b4fe7a4a64ef4a1a940708ce582a7e5d015203224a27c2c6350c760a8a6f8cab90c9e3e126f5c14b027e38ba6ebca21141e28247e58a228ebf37c46f582ef1bad1cb63af872d0f55325664a85629fbf3f7c3514fc38c9a194c5194f859576292455c8a730c66297a7bdcfd9067d3aae7e18a3285bf0b7c0ee4e0d9c1a396c71181891d4d3a2607d915c9c1b38340b881771c99397e08285b52e6938ae0c0817d1ab5370636a83409077388c75381931aed201e72f883b2535073640381cc9a0b08241018eaa8d4f370435346a59a0a1a926e0cdc12a5238aa71ac145029637b2706ce1102fa39ba695cd2b1c69378634c84e29b935c147484be197c2372241dc5870b2620ea6e9cf851d5120ee41d8e889afb03ac0778d0c95d309246be426384c60fea41dcfe71076397c1e1873b28262b8e85896fd200d0ba6174803084c7098c1ff438181320e040b74adb95d22b6c1cb8ae297c338346f082ef1ba526667bd8998936f26dc5f04d0581e63412814c24d141120ee7b9883aa04f42c4803501f8cd609ca807c13f029638c20dbc0ed036d40161b083c3200d0a5614a8fc889eb401472d8e23030e3a6a181c4f50605401e8f082faa00b4014736817b1c2140160ba916c8ab301cc0378558897712ecb974f4782e636a241dc58710761a641548ff89b9b3d1c6e68d6702f238427fdd1e111513fe622c84ec9eff41ec0b44dcd82e605c46ad49839efe398a41dc3c31ff11e6e6e6879b130620ea7fcce5f0e0e1dfc31f85629fcf397c8864fe38c02287a7e3c129283e009405e88149ae338740c88d709ca339fc0c38e509f8717dc51a41b7828206da777d0ff0ac9003609f800c9d7b544c1d64d75a28235d216fcfcf05be0c42756d2ed22f60cf2730cbeb1f9d38366e482f705e23ab26e6c79b1c192e460dd8b909a573f0c0be81711cc1082e6958ebd1d5a082c7774cd7810e4a8a181c4a506063732111c22319ad397e7e3972d1cbd3f8652f8ab9072a29ca7e9cad514f60e545334fc78b26397a775c46729f5397e3c88e5e9d67009c0ec4eafa9fa2224b1f4e999cea0cea744c6991c293a0e12b82650c9139f631b864504e539de0ae8fe124ea129272fc6990f2e3852714c6392355388631a95c89c2b0aa4b9a4dbf8d3238526a0cd411b7d38569d293749bc7113c21c4dcd82ba453a6e5c1bd03b5073e32686e3039e4d125c2c671170937267578eeb05e6378a570c3c9242509ae135947295bb2b741ca8ae09b8f0bc47874b5f96be371c6e582ef1b992e9ea5c8fe728292e860a392ac921737244858e7c966b0bcc7874b338c9e4d747034495974e12545d04b2396660abc519860116452cce59986011669085e0a282169c0f1ba4b874dcf829650fa6dfce151b7e05046e54db79b6e05d40b88e289b6f397c0bd8e069aeb4f8c2b14d599c7e36da695cebd1d65343e01b8039006a343a310ce771d123a0c6e782f30c412c566ba8d2b1c412c4e6ac8b150bfa2c4a695c1911d3127c669589f09ab31804b6142fb8e260bea6a6c1811a9927c64f88d591aba06447024fc39c0e05dc7154fbd82e205ec0be8e6a9a8305146a04fb1827e43540d04a0582fa281275ec20f040e08347658ebc9d8302340bc8fe31d821ff4157937c91e7011c479400d80761ef43e48481284e00348b448f3811a00d43de88f30f920abc0574eb39d663b2e18d8eca9d6708241088eb291e723cc3e792569f5b4acc4174e7580a608540444b5f96be0bc41798e749f47364473181851c593e869018e629f373a146c881791c593dfe74281711c5939c60bc8b5a96972d2c6d48e9b02f23902705ce0b02f639a270ac147028a04f470a4cd7809e335a697c1b52441) (ReplayFast.packedGroup 6 0x33742b68b711fa657b447388a10b2e12cc35a84ad0c9e593494b85f50bda36fa1edd32905d60d841b382eb07b61eac6cd83fd29925ca415e8b4b278a38ac79543db87b6366c2598597095a0d841ed8d9b0ada059c57a83c1075e0d5c18e832119ba3f4c0cc923b1fc60e54531864f14d617f44b2499d8da2521a1b1d0510de638ec27c42eb98f60d8c1fb810706ce41d44ce8d4902da05ac1c4803129fa102c2cb92a12672199c36886d505d655a41684d49aa62352263dc3bb18f5352682886f326f613e263dc36720ea1574a9883c106ce41d41b184b3133a3d143338c7b1e09267693383628be3093c70e81131a92123caef449595b2267451e4473849e3874089937b091e270a1b1c49507ee0d9c2f883fb0f560d8c7b1810708e63b942478e1c8e5719c464196bc86c7041ca5782d12ac608541b1449587820eec2f883670e56366c200856d0966165c08382d1195a3394256821b18921252395c7ab0e1a418c395928112b61eac386872b250254c425989c325623872831d0630f5541d6235847109c53d164e194b11e89418eab192228be30d9c2f883fb0f560fdc164932908e619ac772c70d1dca2224259c4b30b2d3b96a9894b12bbe045c80a44738e1a31ec23995632a5939d661182328833044c09486ef1c3a338c041807d0832498c0178ddd83b209b266eca6515a20e5453c45f186ce17c43358cdd0f560f7c6ee811304664dc470e4ddd86ce17c466e824f0f5533763358d9b0802165c25989c3020e0b1c262811702260594a14496592ca5af2598c10124c517c6598836718f638749018d4926e210042f8826c96630d9c63d87ab08023524a4c4773810259ca049c1f9067502460498091114517c638689d71bba1cac10f9276892b0fec1d78107055a2f945ee8e7505861d142f88af519ba125459846279e821fea24acb490ee6239c45086270d46193c24a4cdd958e2b3c66e8ee50b42453274fc35f080136c66d8817f1d3d1dce5a487729ecb32b49504f43876e3cf67b180b897a3418c7c043679e860d9c5e88f3d0b2e134c26783bb1ec940fe9e29007876a0edc5204fe395b2294c53e8a2114d21bec7c5c2d51fad3e1e8de86d91f0d39861ab8e608817114c226840a9ecb0d7c41646b595b2288453e83b50d693d16b36864898c71974631409b8c92026cb75435f86be0d74044436786ce3d0e4448f378992165a6ebc3970732295a35acdd714fa2b5451d8d5714d10d9e79b8367058a1af46cd8e2f0d5e1adc2ad94b106d2090401595de86cf38bc79b8f3d06ce1a242cb84cf09a654c48d381132bbe1ad4200965b1f713cf6a7e855d08e23924782d37b29310d9e79e86f709f213f422981270b2e156c34384d306ce3c1279ec5970ab61a1c26795311e0a3ee48d34f0588020fdc35a8d471e0a52c4b364f379e6e199416585971e79096e332825a9e7f0d5c7dc4f3d8aba096e31f825b250d3cde33286871c5e54c4aef811309f613249bd4f058b2e1a1c4e14ee7975211ca760c2d5196d38eea45937a95eb2bd47904d9b9b3638ea70ec6ef09f137ae7b487b31b7101de6f580771c393a6626e84d70111392604296649c8b08c40184e3b9d4a3cf42cf8f429c5f40cc2af425b84b638a2715cf290b423a6a6eed5630e1a1bc487d4da38226577a6cdcd9b1b4536d637390989b473a9c2d08f3e9b37166c2ce8ea095eb3c7c2d08e9095bf2b7c57a95c1161d364e55c8a8514be29cc55d8a490cb618ca6bcca19143e17e450d4d6b9aae29e26a6cd730322387a6a3c6ad1a990d9e1b380888cc319847b24d439a86377413e8d469ab31ab43244d578af20ed497e8f6b2415028607d80a09a9b1ad43244d1b9c8a393c2eb8e26965b2e745ab8d1b1659350632e8d10964f2db459395c116cd34b63b888e31ed21ecc6968d41132a36e45904d4196aa4bf45954d2dac022db2691cb0f15ca2bb456f8d1b8dc2197416a8d1184561eda687cd0f02f605e46d14d0f9c7605fc6ab44c38d0e130a685c459294d341e0018447087e33b267fd0ab292d07de0fb803099bb3cdc7a28ee6995305bc4f84ca59ed6310a631c655146531068808f5e96ef43fc14647d1a8ea1f444e94b6181d6152a5a7c1751e5d15266cd8ec11c9205e46da419d8a92067422c8b4f07a20f8c0838e98969f067422c85190d3222249504b238daa0cf2589d01b1c0d06360c68d6c93df27bc13d827f1b0925167c589d290ff21fc4a281870316356a4a2cd670322384243fcda91c8206147364875880a10fc213483b90aa109a2dccb7716c232940be8d4c884722fc21187ea825f1fec3fe87e521a250840974545827e06821c0c10f128906762a28003081a0e0434c84590a8e0674631881529591456001840d253e2054271419d969e000c2e28699195233ec63895e9041e015c43a8b13092a16740ce856719fe26b428a8cee8ad716e441d45458d32151c2b585448d3b284c5508579152915162a285190d3238ba2a2c5450a9243f22dcce2b2d1d151634c8e2f0a8e0e0434c856d0a2e145443e9075060621fc0b385490a8a0e041c885b91ba63e6c5a5869b1b7e0dfcab9917d0d3a401c528487f873e4b6c379953126f6140243ec4b51b251cb6a3d87d90fca3e622dcca191fc63c122b5c61b23e64a3c10c903e87030e0436b863d0a8e0f9c1ea856b0f0a14642dc456b86e6))) (q (ReplayFast.packedGroup 6 0x1c740644c598202316257ed33d15f937a638e944484ff09ec13f4dd58da214a22f0d2890bc113ae07d84ea817b009c05e453f8e3a14fa684cd090bce1762275c4b109d5360675c8dd505de37a213fc27f1b013c7610f81d49e0b177c34b4ed78bee2cca275c44d09d51df69ec85e10ef9362676b8d889dd705648a7403d8cd600f2772c6892b19094e0e2865904a53a7e0b385649d2b14cc8b34e93977657b2746c3b319fe5962741c891251217d481e496b8df61b844b54e6b8de65a0a734c64d20593956017843683ef1c5cab69417085a07da71ec5fd0d3d38ee38b90549c7352bc3a24e338f423e3a714c1c3039f18040e74b8d845a0ecc92746158e1218545c64e1f8dc21c7a70dc1df251525262fa89489c1f1becac5495d81122f6c4ae4e0b92be2362702c70d240e263c8a44df58f4e1c241b5938088df11bc18b4df18f22473a3a0cef514ed1b6636c87409b871bcc27c4dc18c0247c26d8c1c32e0d369678f8e370a0e3c8a065c65101950bf621082fc9b4307e4aeb4d998bfa347a6c9c6711665231637088c5241d35c6979833a994b57c451948c1876632944604d6f988635967b58d489ac315545ee4b8d83e2505a398cb8d0e623a5a696cb391ca606547024d238e261e541e193fd16413476101820d1db5345e6be80e91aed343e16596049a1311449fc8cb297a3087419d4bc9843a0752590c08500fa13aa0c3cb211caa3a4c0c38e1a977f38a47108f9723a623525d5c22f26d12e761068bbe96232c445ce8e92969f2d3c7534b9d962239540c58d6e971f448c35b86af29412b765e4947695b72b7456d4b8d8e62387a5c0cda51cd6061471e4b6f89f6114c8d34b6da2ee3f349e84b6b8e1a37043a04b5788ae32ca5a9c1430292370a5a3cdb11e4d00a64ee802928d12cae59581752e352cae735817f1ac91cc65958730968b0b1493947319f7a383c0c18e088e531cc439486dc967306240c78e18965b396c6bb818b1d352cae0ba81711c792c9e4c991af28192c8671c8e0a96232c4473481731b412c460ba817f1ac12bc6797817b1c992b7656e839307322bc212dc08d175501de3e2825b00ee5952587d1a50061096e12d807717a12bd668e8d171a112b7e6d28e3d02f23a5a12dc25b00ee157a1b1c0991171096e03b825b20ea1572175c7a52379096e0b3807705d6096c57a855d08e22b9444494fd15be0d8c55b4af58dee2bce27e811312b52b965798b8f162215f45c04adfa6f638721b1cb21165a2c8456f8b6b164d096e12d855c80ef01dc8fd83628ea7239444888e7220258ba35ec601138d0d8e1b1807689671b8c30086712bda2cec473834711424bdc1fb407780ee40ca061d0d9247901de2b682eb00ee030c2598f63077649cc1fb835715722aec50b8a31149253bc52f40c380ee0bac25980c324065ca47b183bb07ee0fec35e8ce481870bac061807709660eec3138a1680ef532406182eb00ed189e6878d711d2901de0b3856d265201dcb9481170ab6165c192816f0ea6029455d8aa314e6285c524906b0e063f5c59582d31f9d01de9948597093201dc31383571fc11d4ea7a87528c4f3c74746814d0c4d01de994849900ee189c7f082db13ae3f3c386811302de029483587ab1316285a313ce8d1c663664a9080eb0c4e06a23a9c2bd078211ca061c0c32065096e165825a898b0d5c0e88c4881871314061856d05d60b8c9118753156d25e61ab95dd18911d4e1718f6315722aec5188a1701722ac4a7791e714be1cae33c85f19b3a2aca262c2eb018612ce0b38ab9157628c45398a1712f22ac2239c3f715ea0ff220cc48f2d31030e99484190dee030c27e84f9024e11cc2298bdc88e7044c1368e2106160fdc4e1866b1c75106699480c305d6106416582bd055a059c2b68597161e49cc24c8d9308f219ac25985f10e56577c3d58d331b3e045c6e4925c883338842cb953108323bac26484170996131474f84730f551066a98826d0ea62b94042807d1d3e469c20c87aa95cb2d5ca4c4753aa621994119937b022613ea395cae50ea62d4c39583b7076a2ce2395c72b16892c3e5a38b0e96af4dec6fa802f00fe07625a3cb8d16da2d545ce8b470e063e2a5a9cb6f072a2d5a061cb531a4637c406186f7234a34b2691d3291a45398632a86e72d95348e6918b529be30264611953102263982691c6f7013213f4092816e96a72d4c6f88d228ff31c343fc4df1a90a01f40619499082a34b64b78f809a472d4c175948500fa3f0490180c3258e059c1278d22965b2cb45b74d23956e2c842cb84c90f5637246914b6b876a34b25a9d3290132308c5a6c11311712cae6f88ab496432c84595839921d92c865aa8b4d072e2c82595cb2b07262db2576c25f07ed2b965768b0f072a2b925a2cb6b16a653a45a24d2d8df634b23dbc6e905aa1eda1a1c107068538ae108942a912b28e42998a2e8687225474191910685387e72c81871c3d131626483f707fa13143d54d4987664022656cf510ac531ee53e8a69072628ea5dbca7915a20e5c51b46b5876a25921edd49301790d9e0928c9485d70bac1b390750ac50bae1ed82eb06ae3ee482943db85d60d841ed44c5899613145db43db85d60d9c1ed86b50f560eec7b18fc507fa32b41af46b585d60d9c35a8d9b15eb0d843d546b587b60d9c17583611e7e0d5c3d58af502ce) (q (ReplayFast.packedGroup 6 0x6340c5818f0306065c6ae418b831a2cac72c818b1ae506362a48559031a394a2acc1770302357a2a4cb2b1d2d14e63468c368a2b000c89244cb8006489a262c003269d10ee2c0857f15250f6e338867d15350e0636a86d886e70ebc596435199863ae2184c3950f6d0c1e33f8b8c857319fc746426b8f2e348a12dc4c916d9082e0bb8b38815702ac68b41d781d2096a0e6c14106a1069e079896c81670e9426240a98b5221f202ec5071131015e7c289c4808f1e4480240458cba251a00ac20913f900361048c6880071f140018161099643f2001c0b30b8a0034029805512f6000c5d989268007003405985c50006247c49985f9124d000e006805100ba02cc4bd805500a6000c2068c3d19da04fc00a8479102a20944d64015801a02cc26587c50ab2140c00a897b00da007400180bf17ae12044834015816625ec02a8d0700a201740298045000600ec61c8c9319d233e409f8205080a175c41d87b0801b000c206800d01522052006c015001a0dcc0019393008e2ef42408514808f02cc3e284cb002a00341b993930006111c01d8057039a167428a848117b22f540d3937f1a16359c1838047176a2ee409f817920f10736265843a801b00543e284cb06e60734637805701662c2c001939317ae12044828a850b3a340467e81a726fe14646538d07187a0c2400641cd81661f141b984cb16160f6c7a695f4802b1f1426580b3000600ec2068c6b00ae0dcc0ae820b19f2111c0e68479102a1164585810124da140c0448c4f03fa005461c8049027e45141c040158a06000c28c8b17002a33dc6748097280212745fb41cd8f8a0dcc0ae820b19f231ac265845904d607340eb426b834e33ea0ebcbd300061f141b9815d041633e42238c6b00ae132c01d85c919460c1c13593af196a052c0eb807f04263fe464986990096421c5ce82431932331a0ebc3730c6e17242e381d903ae04941878bde839b015c001840d02022cc49aa943529ba0224627849917ee090c0fe8f8b03a605cc91e82ed2e920734640426b80061034ba4826a841731ac02b80b3000600ec2e28b250c360f6c22e853919461a64a0d8cb303fa087c65a8c930296012c2a49087057218f45948279041613249d54549800610fc674937f0ed22c5c2a48bf7036e30e231ecc930096328c001803b210e0ae41218b292432082a29cc0b3104514569d980b31519132e3e285a92cd110ee0598b9687b702cc29c438d820e11645f4435594ee28d41cb8aca854b0e5c4ac40b3816632743e2426b8c8a18dc1388b291465082e6518c9304fa2fda059c361219a02ca0b1c06f071902ce05983610db609ac0b183130d7e1f141b9815d1ac1058e1b9933d01660d843b140b384d61f14001840d0c7a191436d85c50b8e0f6c40a84590202058c1058fcf062605741aa8547024a5a8c05990cd0112084c152843b136e2ecc526443b87b6000c206881502021f1413586db02c6082c7e7815d08b20d54866808903fa04940598547296610ec2e285c72d46011c683803b00ae41e41928c2886ab1f34200420b82c6000c20683db102a11e43e285c50b8e0d5439a820b06e64e8c99e854700ba30a44d696a3189630d42a58c6682c70dac3e2816307b6000c2068815020209ac31b86d70c8a2e641378fc706e50f6e13587c50db60d5439c87a709960dcc13585c907b6076c0ec8f8b1cf90f6e3e2835506e609ac39c83da89970c4c3d284590c8a18dc2e494031e6601fcba5443b827226621edd08d02ba1b6c819435586aa1b5c36990ca86ab09ac60d87c484d709ac1f5826b06e61b5c369843b18b61cfa135c3550f4a1f141b9864304d6116428a8003081a2054265863d211a0f6c1d293a28c871f142a3826b08b20dcc32185c50b8e5a8c31e92d30a2a0d5436b86db185a3c2a1aac6d70da631dc3e285470e760dcc1aa84790b8a171cb518ccd108a33bc63880030076015ca0e814b19710d561b98ccd0f8a057439d826b0b8a171c2a396a300063b9c34c8619181e011c677843f1fb6280442287c50e36190c2e386d3211a157444d941305da30a41aa4fdba7624e4a64cc30f03b531de39f837318b70274846412d821e05c40964bf380e601b42724a0180ae316c0788bbc908b3f6c422820718ed011e026804717e50d56001803b0f7620dc1aa8c991402421a819c3131f813f6e4228c9884d715443d386d70da6434a04dc26b01352dee7ed8c4906761c5c5bd501586ae312262ec44929a130b62c7832492f701cc038897a985330b462e8141185130b609f814b18590c5e16d8fdb062e0cea359d1e104811aae35586b29d8f05040a58e22862f1c5caac83169b47190431d8da29acf146480a4d1d9a3a3b1a596cb2d02fe05d46b3502d9b8a05e46a54e5182060b42709d0470b2d36de6db8e511c25405622c8ed89f6704147d941fb867647e40fd5009a5e64c127f1c4711c913f5e01381d49f8b1f6c6304eb7841a081c75b4f978a06165a7c5c07f01064e5a7bdc11318453d460ce88069e8b040c5e64f3f81fa57da759c26d17563acc06e4d899b120bea793c139005604649914d8981063dea13fc27f1b113bb637d93030e453b4e10482111da53ae638c90149afb35f468b8d20937b080c0a089bc936f26dc62d42878cfe0a1a758c9ef1dee3b6c1418d909bcb379477682f31d6125ce2f389728193) (ReplayFast.packedGroup 6 0x2225edc3e51edd2dae1b0870d0f464e0258fcbe30aa21e8c1b0805100a62daa573c6930efd17460c885d12821154e2a9854f17b527de4fb915b17b526964d28bd894ab1c6419e4a5187363e02527c4a110ce5b12526c3930cad292e1e08a008fef08b41d88fa50fee44ea524c70b0db925e6192897883ef55b402a81f688df276c38983c3214e575c16d8357064a11ba523c6fb0d7a265a522c3a5148747b45dc89da948315e41da839512ce265446888e31ed928fe0e190148147465405180e4944b424456348cd8e16251a456c3b1076e29fa3a8c2c507823d2c95f81f904762774150466d8d22429a2a6c78b214e18d47fb40b9852e29542a68a49148219b41c880b9149e1d4451283970726294c51f86ed14a21bec4f088ad20291d463368a410ea228fc1ca926714a51d4605c8a4f052e29542a68a491efa1d444668a510dda294c4b489e1148d233605c8a4f052e29542a68a490df6273c4f088ad8386292c5238533039d1d4637b829714aa02e452786710cda0e442a68a492b26294c2b38a431112292c2b689e105b636741348a4d0ed219e452840b98cda2904b4d8a53072e28943328395147e0e4414b8a550a9a292405c8f7d141640fc2bc91ed13c2292c52386550e0647242b38a4311123dcc61c8c4a8cdb19b414b8a550a9a29245208967141519b644688c311a21d44529829714aa1bb452886fb0de65a6c527962f14950a5e14b87131efa22b4529866d119a1e443ca83c314a2293c952958f0c9e293452286fd0bfa5434aa448cd852e15345248593148a164452387910f2a294452780d7149519b614b854d149219b452385330f222942336c8ad14a60a5c52089e10b2228fc1ca87910f2a0f0c5288a4f1e924a943368a4d0bfa2cca456c78b052f520c527854d14921c4c8528a451efa0a5c52388070786473c8588a511d2a293214bc2970b224d022a6d6a7141615345238a550afe29041da931d1efa22b452796a5173e239c1cb83952202289451f86f7139e070c52595010bea18048748a50915b282c5208a55076a15345238703263a23e43d488ad02ce553c522867d2c2a239c44e88cd183229444dd8a3f06ae0e9443e8a4b035a2c7a466c54d148e282c520867d0e064c747be8ae7144922b69a487a9141629041da854d148e1c0c98e88f90cfa585447388e3113a3da43d988ad144a306452888cd13760e4451f91ed06ae21f45258159163f5bc458f8a4c8a9b282c98e80b914823df49908a430cb6278451f82d5072a304452a903f0a9a293c5cf91730b02059caa78a448a9b304452a931d1482278451f83952642290c32d8583141623e47ce855d148a15342c0867d289a294265ac35716f5329e3d2836b10f91f5e3eb89d2994719743ab4c998b8a2abc37f8ad699271c24aa84c819ee243dc6e04c7b846a391263bc6bf18f51dce26e8772891f123c24486488ab3050c085927c8a9315642a44b4f969e39ba633c3fb06ca1002398cc671c19082e7978e9b02fa39020c6c731031a082a138cc37068102de60081bf016e09c2638c0ef19cd28065009123217131be71c84008147028c3244c6b8ca2197c51b4c69ab1222ca633d15d0ad50bf638282fc98b754c4ae1487d859644b221ac4d109be1c642928529086a04d443e429fa2520a7c14d4c5981f64502358cecb0801000e00186b08d57000c3554c4f80063162625c0031c2530f600190089873000c6d14c35800655da616c0031dd530a60019042931f000c4c74c1b80063812394c0030e512e3e0018b8e8833000c20c4c0f80065ae21a1c003068530260018d4697ef000c83549d78006275a181c0030605026e001809a97d3000caef4bdf800635625ecc003288112ee00184ba97af000c73b4bd5800656025e9c0031f750a6e001829a868b000c1a24bcb80062f2a5dec00319a10966001825892c3000c4b0448d800612325dcc00325852ed6001919c9767000cb574b9d80065842050c00301410bfe00182fe9733000c937499b8006266a252c0030949278600189e0818b000c0624b97800650c25c6c00324452dde00194a096db000c6044b418006418259cc00326252cb600194b09657000c7db4b29800655f2592c003293d2c5e00192c49623000caa34b0580063ed2500c00329e927f6001901693a3000ca6b49c5800644ba4e1c003263d12ae00184aa851b000c14649b78006507a4d6c00325010c76001831c86d3000c1b4499f800647f24ccc003260925ee00192c692db000c94a48b1800622c2393c0030e4d2566001928491ab000c46a49478006267a482c0031fd1226e0018fd49133000c4e146498006192236ec0030db9222e327964c90fb184c5f8484580064cea41dcc7f0171209658888a9030d208e09b8528902b077c38c91048f9b23447a988d9113a4be43e2d041118e0ebc70d47b78782575a3bdc0030ef51da63b690910e062a9a36dc0030db51d8e16d950684d3000c1344739906a09da36dd2dd244d1b661cd89d08daf15fc8108a128c3b19dc2fc861c8da7197432d8a2a8d7f375c5148395144d1916538839514b9190eada90408ab31dc48f3920b0ab115262a487708c7b0b14b9b4637911656722e3c6fd0b8d17267e4800301f22dda2e3c66f2bdd082e398820b1a5a3ef470445c58df65b3a2acc7031681152637d8703160906360c18d2c8317)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c49b4169800a3bf42d48f0102ce10dc742808100ba38b42cc84af1b22025449b849d0ff63bec3f89271021205a2257c5a9089703ec7774437800a3bf42a180051dfa16ac02e8e2d03ff33542af400580ba38b40028bb91bcd078e02e8bb91c59048e22d8cb2800b14bc77f805d1c5a1664002815502463a142dd808103fe34049e693f5021a10da091c0050a5e017471680510b3216bc7808d951e061124091850327ce14ec731887710e20c8c40b87db064e3bdc76d8205023e003c0f192cd04f23a246c841239e061124082805d1c5a166466a8e6327ce141477d844d02aa4cdc016832b15b9001629780050b5e53f4444811d16dd00162258ef1006e14bc02e8e2d0b323a142dd8081259607fc6808123000a12bca3183498ffe0d24439444b8a5e16643ed87fd08963a142dd81ff095d112e778844b1a5216643f1887929823c0c3ef880900ba38b40a980fd0ab2116c5f78cb303fa087c76d8eb500960bcc9e4922d1df2090c24894e08ab33bc42258d2900ba38b42cc87e310f2211c3ec87f100c214ec2818cd51cc6043477f85990b5e3c042b48479286a3d3c6c8444b8b321f8c43c94c10fb61ff43f088370896018407780e90a763a146c885030b5e00a478085051df5112e781805d1c5a1664257844b1d0912be04081a28897116c5f7821f04ee3ad221bc5031f410c76108893080bb017418e4087810e07f421984031da9070624c940c80bb16642d785b51e023bf477f81430a0e017477c84450b12172c6f38e630e5243cc008945508f21204a298d2880bb16bc78085b51dfa141c2cc8955080e01746f393d70b12398c2248f03256212bc5968559032627746c8405d92aa101c2d7812b00ba31f4a34871520e501762d78f010b6a3bf428381431b2201749838e6280bb25540828159089607f4203805508a63bfc2da8efd0b5e3c04089967b130634a401a80e900ba112478192b115f22d5c2578b2d00622fac4e881c10bc6191c851843693071244a2949558b5e3c042da8efd0a0e050c2cc8efb088216246f3872920723644879853b093a0044503886e8e53064c0c48d911cc60e8ca4780db13511626283810b27c90c7674287290b520c7477e8ef90b12255218ec7291d0a16642d48efd088a0c746c880eb05fe4fa4731431d8e5216a477e8e850b32532425a8e63063a034c69485030a124eac77d94db089a1a3c25c943512da501a394ce85010216ec17f8e63021e3a1477f85a91e021ca46948a05011e3dfa394c5a9205e16647428e6327d23a1407594351b2116262c485030b3216bc742872900c2340471694490a391ca62d78e8513061ca469449838b5e3a14040859918e11ca6040859924a61ca24aaceff0b420bfc73187731df6110428480d28a3b0bfc731431d9dfe053404085a101de068c3fe831d1df21f6c3fd87e5298e379c28e8e2d021e51249fd85031df61dce25691768a3b020468083250a06339a1bbceff0b42020450b431d888a50b217fc2ff0ee60ddc0408a0d0dee0c740408a0d12aa02746f3851d28124874716495583360ff228ec6f70a06305c716851d05b61b723b9c7731c5a3bfc77e85a1029a0ddc17f8081033623c450b85bb2992364407581a30ffa200486887db13be379c0ad809d111e3ad49088f0312aa0404694824d27751dce1bb82ff0102283437b8b988e5336440758ce686ef0bfc77f808105da3ee46f3814506ee3bf42d081a50ffa1ffc3ed90db28f638b402881552e52140c4c084fb0a7611242208f031df6280c3b98b5086ef0ddc290c0ef01d63344694437786ee140c17f82ed1f72379c0a2808103421fec3f288bf1c5a3bfca098f010b3a02042a18a1686ef502471682ff05da3ee46f3808116ba3b746f342ff83361ac40cd80812b9a0bfc2008391075e059c50792a905aa0ddc85588dd0a4228848958a188a430bb47c781db14323fd450442ffab9a02040cd86b108020ebc1e083c3141a283c5058a23074a0e9c33f8a09008a2882040c19b0102260c7cd8e2d02fa532478042599de60bb417b8ddd17923ad2040c0811e0206040bb81831b22398c77b81170646027c0cd86b102dd02066778efd1a0e33bc77e8c950a06147c77d8bb91bce00dc0ff8441009a33b404087be83ff03bc0758d2927063642040cc9519ee398c67c80811de234746fd89a7026a2662040cc950a42147c0cd8b9906460c9c18f86f71dee3b6c0bf81ff040a364475a8f030e520bfc1fe83a1010209648a04cf799de3bf464a851f1df61104026850319da05cc0ba8d911dee0c8c67d8d0b1bce145427b8eff1df2168401d87bf01de33dc04b8d289a173bf4220804d1a16067c10b4d0b9dfa11049f34cfb8666347264accf900a204e403e8cfb096a532406f8027192933ee6778efd1a020c9467c813902aa379c2918d9101d605fc77b83331a3a33ec683c5a11dfd340622284411df23bec67ec40724c933ee01b8ced21c533e608b8e6302e6364425a81171cc605cc6c8802519f133be677941327e6398c01281731b2212d467cc0fb01bd33de07384b501bd33be6778ef71e0205dc73181811b220f047444cef82ea060c73194131e0133b60a6814b027e051477e8ef11c5a33a65cb8de699a325ec6c84ccd820212440624cc793be31841768ef31f5e099c7eb4bc3844a2f0a65cc229055e27225f1c1af035a) (ReplayFast.packedGroup 6 0x14c02780510786276c661801711fa0fc41f3839504fe53a2354c3bf05c61c4c86e4047961a014403880468bd7197405a80b88bcb43e43ad45e3a52e13ec5a8852485d3046c174816e8ba31bec99589968ac33a6c73681771e5d14862338520846319ac11886488a4319ac324451d8d0a2c12287c67f2e29142e03b967b049d121e3398e5688db160433e80cd149d0a0632d867d0e92159c2ba913911b2234446d886110ce3d4c3da84871cae41648cc876d12a20a0436395ce885f15e484840e5893203944da4405934e1b721e7c84111ce49021bbc5271baa587427c435b866e0dda18ec14b01e6324218bce8b1cca05dc78a430588da009463d8bde8607083410886a085eb1e8488942eb9d363d1c736426d8726288c50782b90171099e50e8d6b146d09662b1847508ee1bcc7ac8f73264a2fcc5b6423d8e321b720c8c6ed0321078e61a8be88323499c379823d0aba595431f81e32b2a2ad47a8904d0321078e5188a17047a15742388a952caa2adc55d858116fe238c7b481e3047a0e9cb2a423d847a5a6c55a423d8ada1bcc55b854d15761becaf688e711ca4404448962f1561078e1cf8a5f2bc229ca0e6c3bb14a20d5c8da839b0db208f45dc8cb4834f151c40341918de605a6579855e82c747641ad830305d5030e38c909b03f23d2c34781f5047610bc6028c01026e481205fc30513a102ae36884f880433a3c08f4003804235dc037801f015604a46a589010006367c17b81688007000c6cb80531b0a01446ad83cf07c636a40d380048157000c1ab8d968043000c6cb805307de0f6400282a113de23e2001c0531b0a01446ad81410406000c01080ab1a965b647cc40ab8156000c0288d5b028201546d7806d003a02fc061847902c61fb442881310022103ca328daa82c7008402980511b0a080c6ad814127dd02ae010805300a236141018d5b068e01546d785231a1a00d406180ab02c603c4434800482c705049f840ab806a008402980511b0a080c6ad81410a4602ac9f840c3887e11046d584f31b650086037801f004201c417680c31afe07540b182671b3e0bc42f5416380e20bb401080c31afe0754001805300a236141018d5b028201546d78d0d006a058c6a58f9905e21fac6cf825d000a03c449893851b79030e17680c282c70bb40b1400380a2356c02a8daf0a1a36ec2848db30a0601bc2d48b010e36000a061c06f003e2642001c0511ab601546d785091b660d1c029870d06820b8c48186d50e7e0b6c169833b075e14346dd850b0a1e05046c2806d003a00845ff8c030b52030c44b8ff90006089c4c38d7f036a06444078d2f04f20904121903b05ea0bbc45e4191840605044178352818701546d780511ab614246d9806f0a0614346dd85a916021c6c0298d8508f2030c6cb8141040606446d5843f080a103c428883706a506460378b010e36014c6c280511ab613cc6a5947b0fc220dc0e682ed05e605a64c38d7e8187140c2848db30e762c02040d3710d0e4d52002c0811d0a078c716800502d2030c7d18e6303123c0482e82fe8187020474281e31c5a05a40c88f01032636443948de70216065477b83d91de20e8c14e8d1d07a6030c95d4191832253246c8419181023a1413680811d0a078c716816903223eac77881411dee0f4c77f831704b23bec08e811f0fbe0c7404c8c8d11710c763e5803701023a140f18e2d028234a404680e928ea392ca13831d08f2090c1268ef917223c0a18bc0811d0a078c18b8e2c84b3020474281e31c5a096418bc10b04d909660408e85000a096469480fd19e6026461988b884b302047428c571b220964136c2471bcd09660408e8503c638b409e8005023e1f7c3e58105089a12b4a5a947482d300140408e8502d2579c6f3416981023a1400291a90a3a3bf40f18e2d02d23bcc18b8d29142e09b429082f11de257dc7d580e701ee364404685d11db606ec12c4521823a283460b8f870a66287a18bc1691de60204742800503c638b479f8ef102162cfc7e287e682d3020474281e31c5a042c00291a907ca3bc459f87ed0fce20dc3ed82771d6a05a403e8cc701023a1400283e507a6078c28e8efd1c5a042c7788de91e062cfc3f6883704ee3ad40b4905d235234a418b8d91014212d4290431781023a140f18e2d02163bc477b8b3f0fd61f5408e8005011a03a42e8944313a63b6c24c827903762c8461b86a90bca0c5c8e0452189623c042938507142905a604081691d0914760408e8502c205a2040c0810a390dde19784a4810314840408005142e0ddc77e845906ee3bf42f1816709e63be477f85611b22025400287f1064a38b4593899309321fd43e58f73284e4d5469447f19dfe167478083771dfa15846c8809519da020428185190fe638b22b0c3771dfa059c002845922460bfc2b045e39bce02045d34377800a0dda136c26d2051177e2ef84bd2531172eb74834c8b1304fc91f455988a225cc2f38e54895f013401d843f28c510de67593710d0e333217fc4b50141078e0a98169800a43f2061c2f11de501761368e2117550016002805d1dfa05240f18de680bb00140618e8502963bc402e8e2d028a33a2061c5ab0abe001402e8e2d1772379c0a48efd0a8601747168cd505fe3a12002c4371d0a14740028efd0b3210dc74280810b523c040b480c31b22059c25740c381d6)) (q (ReplayFast.packedGroup 6 0x3e74509855d08be1a641748a230bee4a0c3c78a150dee129a414c55111123e746108e1c8f1f0ba45118f9d1426307c50a854309fa2ee41bb473d8ada0ba450c873d143a1e3c50b84ff2256284441488d30d0623b46ce8a0c91db0e541cc8a0f13fa2822469ca1f1432195437382e91446286c380909111ce239488088911af2455438f95010b9a14bc177840d141a1bdc27c48298f4a476c79b478f98320ba450c873d143a19542de856d14461d2c50f912b0722136450885850b06284c50a8b7f0cfa118447388a3113a089cb788a1b0d061e345048399072e3cd450696d7141d1e363328c4f2b711d4e9948a088e7b15b48958607143e1bbc39e8a0d072a131450740239ee605b401180028e7b15b43038269143d181e1748a230df614b4af68a0d06871bdc3a942e984b60e442a68a2105d24ca45218a0907322832174c54d1442096c1c88a0f072a290c506425b8e260f0cac78a130a9a28841748a0904b61e543c88a1d143e1b8465188d9114254fc50c42e9a652096c2a68a21141e1e543c88a1d143e193c370875711b2234444e88a11f060ba405c87130786291450695b102ce0d0c9fe92a5142659dc50d43438ada3dcc12d8795143a19d42a68a210f22287c370864f0eae23644508797142e23b44778a110ace593c59985e511a60acc15886072c690ba612d8791143e1e5450e83c5045e0af44ec81df2aae4afc50d425ba536164c12d94831439096eabd8a1504b617d450982e9116e4034464932f14350ba6509854d1442096c2fa906484b74a6c2b6854d144220a412d8a112af628541748a1f0dde1e3c39e8a170a5e45d43738a1885d315b42a68a210dc20ba212dd29b04b6164450a425b90524a6c281825b143e1bbc39e8807128e3dcc50e811b0d0a1e34331889884b7140c50c8a132d42285c235853301ae27e450e8a1b0d0a59c426b95730686096a414ca130da21c1c388870f142a286c2108d7910523cea174c5872cf2285a001c00305d1142e001850a860b000c18240c38006030a475c00313ed154e0018552917b000c5f148b9800631ea05bc003016d10d600184348e8f000c3a3438d80060e3243bc0031b1d0d9e001836690e7000c4ae486980062c3a03bc00300ed20f60018e9886bf000c1af48378006280a1b6c00306d92026001896e8feb000c5ac47f38006515a3f8c003135500ce00180328fdb000c66c47eb800630323f0c00316d91f560018c068eb7000c6004749800626ca39fc00317f91cee0018bf88e53000c41e46c780062fc2354c003280918c60018be48c47000c83e42c380060b0a276c00317b912ce0018bce8063000c018408980060222155c79526ad09fe3298cb881cb321445b4073a6ba445a038c3bb07ed01be2528fce80db05f46b640538ce23f7a028c5712d1a2892027c64d2a71011e6418996803f14cc794401d875e3d5a00bc3b52d21000e00b83af000624ec037806d003e0074027805100e201cc2a686ed128224cc37d88f100a6011c1d383a9073e23f447a890302de4bf41e085b9215602e42b688eb23dd011e001893b2c66011a029c0031276011c00b83d32c65011e037806d0362005c1dd801711e2007c00e804f00a205bc6e683d5000632b449d4017808e005c00f801d009e014465488f0808f01b4039806f00e2005c001893b0a9a330c1ab88fd1282240c029804f07de0f941f982a10172247c1d994d31f1e23d200bc00323f624ea001c27f11e2007c00e8017008e2f0402780510b720f840018e4d030a39ba023c0170776011c036801f003a01cc0b780e51ee613b2072c01f003a05bc478804f00a216bc2d68dcc802f09fc4788017128201bc036801f003a013c02880e5120605bc1da887f13e22e042d881b084ff23c400b89410afe160448b8f4d121d0396478804f00a2039413f8adf12ea353213fc0e511e201bc036804f00a201c40398cc326520d5c1f283f311ea50ccabc40e591e201bc036804f01ca06c42d880030b0a243c06688f904722f6c66140e591e2005c023874f009e01445a580e50ff21eaa072c8f1009e014400b8941008e24b45a586710c9e1e9c499944d072212cc48f4055800a0a844f780b8808f005c4a080551232011c037806d003e0074027805111e206c42bc85b902de27ec05c83b707762b7a02ac04f008e1344487805111e201542dc801f003a05bc00b894111e2011c029804f222a02e41dd80e480ab015402384d1121e005c4a088f10b0201443d4827f124e3ce42da84210a4e245a023c04700de01b40d885af008f23c402a80530556011c49342ab802e250415589190ada1d3c02780512122238c3d986231b9a18c426487a5130918c67b98bf28c470aac48c856d002e250484888e30f66239c4338ff30cee007c00e804f02de156c311890f17e62ecc05c80cd076e11b400184a30c621ae46048289070e175c6d346238e9e013c02884c9120e26142b387a513150aae2b680171282007c00e804f055605bc2688583121e245c381827f124e188c8f789fb11f1188e3118b6b1265188e473889d2de2247a155c04f00a21ea46e6427f80aa014c023c6832475005e00b94831259005e0238933161a249c337874f00a6013c00b88f9078a276434982a1055623d415682391bde366200bc071161a1a6403980470c4624cc3548903124e17f4327806f00da) (q (ReplayFast.packedGroup 6 0x176e2b8903d245e42422e7c9672dd9133e1d784ce8a0b2a3c2a68a90893704fc878813288ff190431d80fb11a909661b0870d1af60b8c39391ce83eb055c3fa40cb85d2288c12c8a210196236445087531412197423f8a1d0ce207d405c82af0d4507d60fa85f50a0907d624d8a1b08fe287412c8a210ea6282406588d91142309c05c928905d2288c12c8a2101962364450847f143a1d4c504865d12520ab461380b90ce2130c297849b1436235c448871703f231fc1e082a12bae07d40619407141a0eb478e8a150dd22ec438187350e3e287a261c49b14360ba4511847f143a19c412c8a210ea6282406588d91142440426187090b9e17d46138a19017247c450691b5141e01141d78da08b9f130c12c8a2108fe28743a98a090a0a02e43788a0d29da2862282c49b0ea1130e12c8a2105d2288c23f8a1d019623447a98a1f2bda15b42618a151ef21b5a261c2e9144611fc50e82591442032c4688f53143e265c1d795ed0936286c33887531412197446c88a10986133e06180b88987126c50d856d04b2288423f8a1d0ea6282406588d911420abc61385f523ee284cb2b88891421126e1748a2308fe2874338825914421d4c504865d01962364450849b1c7a287a24dc49b0a8e126c38582e914460964510847f143a032c4688f5320820ebc3a98a0911b244042618a0f189a28346438a1889870ba451182591442032c4688f5308fe2874848856d0b7e19c43a98a090cba2364115963108be1f345068e9f0611126e1748a2304b2288406588d11ea6424450a85710bb61b5a23fc2e9144611fc50d82591442032c4688f532082141412c8a21019623441748a23099e02e433f847f14361c047a988d9113a4f14848849b0bba077c4578d78893715b412c8a21019623441748a23099e02e433f875314121974114874b08fe286c2df88a508be106c24d8a1309863a242b245058a0a096451080cb11a20ba4511847f11be286a282c2e9144611fc50d82591442032c46c889d118e077c26788bb0e0223447a988d711220ebc9e282e3115e287c3708e1f21221c84282834714aa285223fc4cf0172096451087531412197406588d11ea6236488082e9144611fc2fa8611143e28643708e0f23e2173c9e28db1141911fe1748a230ea6282426780b904b228846b18a0f26a21a0c114867f019623447a988d9103a28647e89707141a0e6423f909514220ab426c96710992285c3d28a13178a287a267c4cf14364a243a384cf14361d4c50482591442032c4688f5311ae224446c910105d2288c2fa8611143e286437086fb241647c41d7876314191d1e2678a1b0ea6282412c8a210196236488082e914461d1c509867d0aea15ec50b8a152642284494485f5143216f48f895f1141a1d745074747899e286c1748a2318aa28542b885db9f3a285a267c2e91446096451080cb11a23d4c3c68a17212215c450a857514263d640b384710ea6282432e84cf1812089c11c8a0f0612278450644cf85d21e3412c8a211446032c4688f53142e42442b88a150aea284c26784d30d1241041d782c51eb20a9c2b686770e8e287c3c782392cc2316c2fa85db0fc11e3e1748a2304b2288406588d11ea641041d782c511b2227483481df2b7628623c6c2c50b7e096451087531412032c4688f5311b20ba451184d914224244820856d075e13445098893044e42dc891855c8ea7096451080cb11a23d4c1748a230ea6286c380867720261e3405c878f143a0ebc50047538f1a1d4a3c7c78d0172096451080cb11a23d4c1748a230f1e4104ad48a1a8f1f286412c8a210196236445082e9144619c43c680b9045e193c1d7909b143617dc705478da652283c12c8a21019623447c18f5305d2288c4c483b3141a562c38189e114291d4ead480b884db19fcb64425985d2288c3c68a1704da284c12c80b90c0e28343768a1f178a239c88088a124ce28241148a190b7a3d7ca9f8893081a2874b988a108c7b0e4c460426d84da499c504426d8c0e283431e8a0f05aa0ba412c894d04d918f61748a23129a096405c867f0dda287c37d876d11ce440431e8a1b0d1a181c50c8a0d26524ccc38b8a091b9607148f88dc10bea28742f6879f095a3b4231ec60714321bb450f8a0d2b3a1d4a12cc78d142e0ba451182590ada15d47bc8a1284b3499c504878d142e0ba451186ed143e18f4509867d178a239c4508259143a194c34f85f50bfa1d469448a1a84b3181c5069085141e0b549338a0904560e4c1748a230f1a285c3768a1f0c7a284c5e288e31ed20dec0b388e511221b94b0b85f5207a096450a463d85d20f043c68a230f1e585c3cf85f509a61d44267835f143618f484881b102a6239c4a5833a8f1f0ba43768a23143e1bec3038a0d24ce282450e907111ce44046e08a18885b3d2ca83842d0eb51e36376878d0f3a28723c6ca1f14320ba451186710c0e28343728e3314121cf630081c51cd1181eb938a170dda287c8ef8a1d05d2288c4f08a150ae214ccb6a8a188197032c50b8607142213fc50c46078e7a2222065c0cb143a1cf4444855d0c0e2844323863f143e3d541c8878d14120e641cb8a0d14a2283a303c7a9163e3e7a065c2e914461a6439e8a1911123e742af855d29fa2844509863f014e000c3c78a1b11a628542bd90210c0e239c50f87090195234e8cd84a68f1f) (ReplayFast.packedGroup 6 0x188c2a68a9e892f188c54f8671092d188e3228a9d0f8a2a548d6856711b61ed447a856d2c42188a47ac645153a1f1454a85671dea2a6447a96b5154123d63228a9d0f8a2a548d688d111df3d4caf688c78af2032a3e2c645153a1f142b68587154257b447388a11116180454b47c58c8a2a748db8aa10df619443e28a6f118e02e4442964d116e22d43d994811eaa296c1c882db190a2a5a463c645153a0ecc9778a96910b17d42fe928915311f163228a9d236e2a8437d837107764ca4516888501723d8cb7187c507222c4c52d48858ce21944414c2af0d4622cc7a995e301951f1655086710c8a2a74328888b0d4617f41568a9925821574259855e8c8b1d1432286990aa21e9c2dd81af1051191632287b78b0e1d1623c8de08c8b188c2b68aa12d16239c450888b0dde30747cb46238ada24344848a930b06164454a8aa1019622147a996bd2122479c1da8a99017231fc53746178dda2a7224bc54d1541121e0c88ab8885b4a2456542e9a5122a2214bc66f262109fe68c8d0d02f23482055c7a706d61544bb78df51f0e1d1497380ab024e2ea410f862284772a442b78aa0846f08dc554809b29062aba11bc23704fe02e211bc2371546026cb588aae846f08dc556823b01362abc538827f052e5cac54982e90d262aac370856715062cac5178aa5072e328c80d953e85d32aac37095fd11b22284a9f8aa484ff09fc549809b226a2aba11dc237155a026c557880714e208ec05c91bf14ba246c174423b9f522aba11bc487013708dc554969b046e2aa4556823b0cc610b4165809b0f4a2dac264909f15462a4c553867d0aea1c043b688e30f66125c322912b1549125e3d282cb074a0dac65383f90c2e3dca04dc42d046e2aa411d8663155a29c455586e1167202e41d98e0f11ce238c880899514ba0e9416d89cf154a070c2de86550cf2174cb1b8aa7081a117c341809b092d10b65178a71155a08dc554823b09b210b45514769994618ce468847b92ce032a216c397154a173c065423b955a08dc5548a7115062a942de86e708f602e43198a2f072e328c46c88d1113a3d4c16283c104761e941b0884307f22a9c1d689490f8908ee1e082c504560e5c65188d911262a4c46b8891155617144788677154e4afc11d842c8c6708dc5548a8308f602e415f86650d120f04b0f90b92a2a07bc0f99435074a0764463447b954a1b9c32d8237155229c41d98d630c6628bc52e8665059611ec55587a5194e427c58f8aa7208a2a8a23dc65b14e218cc52e8d63145e0ecc55286e71c1e273c47388e303864404b2087b30ba611ec898468f876a032a11bc68f03f22a8c52e8a71046e02e43b48aad191e195c37685c48ed31a3c11b80b914e2193c32280b4846f08dc3db8aaa846f19c437d88ef14e207e43b48aa311ea297437283c101960ed44dd823713622ab451783470f420ea4a4a48f591de1a3e53886710d1e03945568a2f11e3237c06548ef91de4ca451748efa36a29744778aad0ce20e643b48b3291df07e4b908aa28e7b1b9439e44878a9a2aba13fc0cb019a29c41d8849911de2ab42a686ed155e2aac64c868f0876265c52e88e70c7a219c517848704fd23be53880cb0d0223bc557891b11622972477c3b1008a246c51780e514b91da62fa85fd25122a9a072c7b715561dac64c83a505b62a9432687690c0203923dbc1f918322a8a3b4c68f155a2aac300888a8d1f07e4b93819084ff30c454141f983f22a0c3db8a2f24ce1da20fcc76911de239c065876b0d1e07e405c83b71fe630c438b8a2f04fe48043468a928f6f1da447788e71142032c338876b2c9e0abc05c81f90d1d1da60658671155a1da451787b711c61ecc7b88a5d11be29c4476c39b06ae0eec4bc86d891bf0ed402247b7819615e433888de8ed32ab44768a8301961dac2cc897d162e02e4b6883b711c61ecc55292ef22562aac99482690c891a3e33885790ed2239c4508aa70dda2aac2fe92ff1506199c82892671eba0e7c5178a5d0f9a29c20fccaaf0d1e23bc47388a1019615e43388c7f25123d2c38b81f914e217d422892ff15063f344b68a2f0f9a1edc52e48ef819615e4af686ed155523b606585790ce2244448a88851ea6237e3b496bd23ce0ed405c8c7f14e122162b3896b0ca219c444288b30b46169c351869f08920534079820f2411234e1bb933d0bc5231e15f822f2b8922ee94487172a16024c82d95432d662f62457c6ed14cd22963008d1e8027004c9df4873a2d60cf23f0c60101ca4bfa3e6d5e1076a33fa3c6d53523c21ddc3c68d8314f91e363c6959b14e11e3e16d8a488f1b1e347d48a7a8f1b47843ca96b1078a1e3c3c68a7314f214cc2b3859320964a9453b478dad621e323c7d6b10ade29ca3c6c78d16cd15be37085330add1e368d688db0f6a1b842b385330f1a15be2b791748f1b2bac2b985a28b2b165421847638a864c842c18f9d06ee1d765dc85e28ea735941364751a5b616b444447478cd23f9c5df467b8d2a0f0415e95148ba30ed465044a384262f421acc35903a63122159c3572bae0cec38c832483c31c041d9958b11ce228444e864f0c661b842fe85c72aae549c2e889b103c20acc2208c3a8843033433d857f0842128a03fc4df10e601fc363446f8f2e304423747278c021b8c33890150de3070c73446d78f4a09622eec7a704b1)))) (q (q (ReplayFast.packedGroup 6 0x16493444138b8616fc2788b99195608440f38c8b06620ce436e41bd80b6304c02c85bd102220643ed8805109a217c0318cbd09e22e64655801518f2019466580f719aa04ee9348c4681ef17042df85030a3632fc221842680cb11543f893852376087c01781bd0fe6407c980406382ae17042de84110826250c21e844708f232fc66585b5020a52b428d87eb2521016e02d8b971956055c101806280b74cf40ab85c30b7e016c40781e700c7322c19c898e80b72e5c1768cab2452016602c8c5f028a05340a5813f182633046558b97185d016603185c30b7e16f402c8cc10292050c0a78c13185e32ac1938c8b03ce2044402933d05da0c2c07b405980b6016403185c30b8216fc0328c2f027a05046098cab0276322c0f38811100a1094623810f0f5e11b604a808f17da25ec5e344258b8616f4b3d888f084904ee0328c2f028232ac09e8c1302760ca44c7442585da03de0e58c7880cb016c02c80630b8617042df80f717da019408481170222311c6098095028e1ebc6558811064e0f360f38c8a80cb0194031813b0b8617042df933724e23f742818cbf084e217440b81e708d903de0328063027617042df80f7084a4cdc9388fdd0a0632fc213885d102e0f34236cc8b064e0cc465584a5028e304a212c06500c604ec2e185c10b7e00b4012813719ea044406f8279182612640a38cab064e0cac64581e51032217c2128cbf089e2f0c56e43cd8b8616fc0f343b9805a4f7a0c8c3b9116206421dccabb032227841dc870315450ee61dc8ab51576064424389e11546285cb5288e30f662ac489583910322121c1dc8ab50c9e0b6c55886bd04d22ada0c8ca17008629cc0c886bf0171064652f848707722ad402181911fc2138c70388d911422274236862d079a28c4117864f078a3ea44ec8ab703be555c84d8ab289c711b431683cd1462121c52f804314e62aecad48ab30e0226ec50b446d890e010c0c88fe114e60ee455a864f08da2aec338852d0d8111b60218a7314be0b540c88fe1090e0ee455a864f0612381c4688f8309c60dd21e6c04314e6297c24383b9156a193c11585f115761b5c05c83090e260f3423646d78196010c53986bf94be121c1dc891b156917c60218a73090e0ee455a867111be285a296c3b5142d138e38983af08db059c1dc8ab52b1e3dcc0238a8480870ee455a8487265228c402180b9039a297ca768ab0885b1e4412c4043a65228c424383b9156a193c11c83c700862aec33891b514be3dc446c91011142426c5598c871561010e7b18391265228c41dc8ab5090e54d40218e3b03be2acc2168ab70dc2555c9af8ca2885b1a4c82443b98772520c55d43b9942e121c1dc8a73085a2adc23683b701724ca40e68c7f1462297c5598f7111b24404ace8ab088db2adc1dc8a73142e11b452f84e32d22482c8208a950afe2acc62a8aa289c7121c47187b31ee25242236c3b9039a29ca216c3b90dae29ca1dcca17090e0ed41dc8ab70dc21bec216846d208217c2236c3b9142e0ed42438ab70dc21bec21682db11c63da43d98db914620e943958ab0885b0dc40c8848714be3f84a7b43b98f4a1c6c50b83b5090e0ee4551857f0e061dc44718f690f6626546dc8a5f14620e94b44855718350ee68ed8ab686ab19c43398b8885bb1c5c48240e59122220437b962e808f185c31180e515b21d1456a86fb008e118432880cb08da56f405c88e712be17d42fe842c81cb0b7430b86990c461d1402386730ca203941aa8a390f820ee453386e905022adc2538c9921324ca47e943b985ba03943a2804713c22aac5cd8d9d15910d563a280e505ba011c1aa86f705b61b7437c87c10ce619443b6805311ce238c15787b3017246d453d83972be21b0cb87435581ca0b7434c8745008e11e45338f7111a23d4c8108aab094e138a072c2dd008e1184072835507720e4445386be86ab039416e8617008e14b46ce83548a5b011c3e08b7e86ab118447388e311421ecc4458f550bfa0e44453835481cb0b7437d8745008e19442968715072227846ce82db01ca40845cd86bd15791c5637b86730ca23d54a2682db11b215ec36e88a101ca1c546df888a8a5b011c16e86e104860a0434c852d14be129c52e902111ce228445ad53f14c114b61dc8391008e0b7430b84610f8214b4a0588a79ec6032c3dbc46d01710ee616e80470ce619443db944c85bb188c3a28ad72ca2188c3a28ad70c2e011c23086730ca2552445b88b50f663d541c888f9147a12541dc91b505ba032c05c9505019a0abc4538bfb295e2f9a47cc65107222b5c9948b7513c20b6c64c8c85158922162a185ba8f8b16042be8aae8e8b30643a247c1808e1ede2c080ca8c471edc311473d982a032a322c91b019518ae1e195d28c4711e434c91b709c5185e30b96330e89185e1c886ed008e1184339854d073e0ea41d386170c4628a452b873d14e9188e23086730ca2188c06586730b020ed4977862b194a0f3a311c74d147a29ac562822b0b7a1f046e0461794f628e45338ad715821d3411595a7108257840654497ac4613e2023c623153e185c3118a9f008e499c51640478c8a1f145378aa1092e194402388850171011e1d982af008d221632287c514de2a84328888511eb59344598f5310531a3c4cb47c58c8a2a8437d84970c462a7c3289329145a0e7c4148f3c8c8b) (q (ReplayFast.packedGroup 6 0x5407b8c2e8213018c65e803519e22f1a07bc5070a1233243b98cbe812b0054617804900b2170c08780370b82004c04a8bed023e1f6442a808b0b7e4f5c66495a128ce02fe24c8429197d01962e185c116e5018e2e085bd00c601946398cc080cb018c2e085bd0822116407b8c5f02c2041404481fd017e304c223843f00ca332c65f881110ee2be44028cab05e631e207bc0f7019f00540678c2e81ef02fc609801516b630ba05fc0630b8216f405f8ccb088e104205fc0630b8216f4208845d02ba170c2de806700c210fc65f8631193602fc62f8065020a20440448af9100a31e40e581c905da090c1248b19178d02fe00a8c2f017e033e0b8817902fa311c5f694c9199102fe22e8059017e2fb407d84b10212203c3fd81a9199e16640f440bf82ba18c464d845d002a30bc05f87ed196632ac0db8c8a817f170c2df8101178e02fc645827d0fae079205fc101178e005461780590bce02fc26985d90e6a333a05fc5e72996378c017850312e609e44a2813280c700ec00a8c2f10a2212c40b87cf00c6317c05f843d00ce1114223843f1982332c65f80cf193603dc609810901f604045f68bc702f2274ca21827904fa126464594cb005e25ca07bc7e5002a30bc02485c30b82042c07b87ad02f2022c4ee8bec8213170c2df815d19660f32067c0bf088e332c2228cc110a61f8c00a8c2f00b218c40ae927f182502fe0318c5f10961f94428880b10a600ec00a8c2f019e02fc0738109024502fe0888c130076214c05f8cc1002a30bc024805900d204ec64d820d0402081c6558c8b18f2269c1948bd682770054617804900b2214c01d806903fa02fc6608111182604b60ae87f48247162462341118076214c0318c5f019e212c3f280f7802a2d7461740cf802a30bc024805902e205e40bd8c4717da32ec1b28c9b01e601a4106820119560c8464540bf80c6317c42987e3002a30bc05f8c1302164b2a05fc5bf002a30bc4258855022232fc01d885300c6317c05f8c470fca1f3c428887b1016012402c80f700fa056c65581bd1996042403482090406083463c8c8b193606ec2f38973051e09e41488cbb17da05ec59f8009019d044628488748213170c2de805f01e603bc64d8bc7290a268c12181c918f103de425806318be02fc623852f081a526205fc7e5002a30bc02c812c80c7214440b806300cb16fc2228447087e33046658cbf02c204140918af91916413c63c406390a61f8c00a8c2f00c651ec6094063909600ec00a8c2f0092170c2e080630212044c3d6846d188d018e01d815910a604a40328cc100c602fa032c03b02b2214c0948065199202fc2d88cce80cb21344388015185e016428380650a7502fe00a8c2f009201645e68f4501ce326c034820d040e32ac1858c7880cb1664af3405b82ee032a00cc09709b5005600a8c8b017e055400c82050402332c3188c9a803302fc02d821d0b8616fc00a8c8b03ce203c3fd81111826019465e83231976114c5f7801918be040407d8bc717da05fcab5405b8b8616fc00a8c8b03ce20444028065197a02fc0aa805b198216f463c85b3048603dc2248ccb0c62089464d830d04922f1a07bc5c30b7e005464581e7102220142de8c790b6602fc08888191106205c609803700ca32f40aa804b00b21eec07388371996182c15b80f68223019465e80bf06560c7c4e84065817e0c8c65d8155002a322c02d8cc10b8617042df85bd088a01946098111057608141008ccb19361044428884b102e21540f5828317da088c2288cbf084e140c09c406580b6330422280bf064632ec00a8c8b00b2170c2df806510a2214c40b87e303ce07ac10082790506326c5f680f922ba04ea05fc0151916016c66085c30b7e32ac10181e71022213405f8277197902fe65580151916080c2e185bf03ce204402d8cc11032220c0de8ccb017e304c8f5880505e631e49c2802f260200ac013821f037e46ec7b9816f171a27f4a73868327ed0bce2e185bd05e6072a05fc05b198232ac2e185bf002a322c10181e71032220c0de8ccb0222054415d8cbd0252115c62480bf043e1c34a2c42bb8b8616fc00a8c8b03ce2044426805b198209de2e085bd18e500561988339080a0c9c00a8151022231240944015864e32ac02d8cc1182647ac00a8831113e06f4665964304ee31e20dec5bf0b7a1c7410884490c1900566098cab0b7a1f6c4028015063631e2032c5c10b7a1042031c5b7199d016e02d8c130b8616fc0318c5f00ca13c45cc8515198a32ac8f58cbb084a3c3c1798c79037a079c2098c8b2c86332a0dec811101e1f6c3fd9415188e504c6648183057501960318c5f00b6304c2e185bf0b7a32f40328327191606f42434065997a01940318c5f00b6304c2e185bf0b7a32ac21284551916121e0f388110fb62134a0a8943188e32fc28d940888ab0c6c59a8c78884b080c1048c8b18f20cc419c8404837b080407bcc9b07e2333a032c05b00c9018e02d806300cb1bdc5cc91ea80c7016c60980590b8616f407b8ccb0fe2326c0de885300c632f42788065173231e475b8cab05e6072c41a8fbe837b03dc665805b182616f43f1880d084a311c0de8cbd09e201945cc8c79002a32aa0dec11724e232fc66a85030b8216fc031843f27fd03de0de805b1826104c65e80631096214c3f1842510aa311c07b8cd4884b) (ReplayFast.packedGroup 6 0x12746cf8c59089500de0168015001a16ec00a8e91001a3c8ca04805b1ccd00b60168499001a3c8c01b8577019500de00a800d1e46285c5728ffb2b0900b600a8e91001a3c8c0168f1f0b3e285cac2818302ee3c5c733832318cd00b624c800d1e46146c78d849d1b3e1164050402b81e603bc0758ef31a66367ca1a93ab0916124c14640298b3a3c8200ac037005a00ac0a9800d0052399c5dc916b002a34cc78f8df3029213ec2f1841508f21ca42638525293607f4a4785d503e2367c77094750f921f74409811f001e079a014c00d005a3c842cc802b1e3e00a408e94c70fc6178c4238062805b00ac78f8cd51cce4cdc192802d1be600dc2cc8f21298e1f8c4238b6f00c711e42b4404d84023b8201bc15321f900ae00681ff001a3d34444942480532ee46f9400d801a054c2d790fc802b03f403a8afa801b3a4400a800d019e3c7a006c0bf1d22025ca098e6700525bec0738df327e63c6c0158025009a00dc78480cb02ea003478b8ec50666145426d89cd1a3a3c942218216806f504c7338e91018a032a014ce912826399c6cf81730195005605f8e91006e3c6c00a97290646399c78b802901ce367c0318145172e37ca031c8590506018a014ce91017e0054b948e67018a130a00ac0371e3602fc01480371e36037c78f80151d2202fc04b8523064a034a06fce911e12052c01b8f1b017e025c0ab94131cce037c0d187fb0f9e039c6cf923d093250ec016813881cf113c9ef802d27e5037ea098e67089e02fc748817327e60ee46cf40379d22013406f94131cce039c6f9803701ea3c2407b817302ea4fcc6cf8f170056009408c83370dba136c002831d062a110c89089cd1e4903de06f94131cce039c6f9810d1d22025c9e640f581be504c73380e71be604347488097018a4f32073c0bf0649037e05f83251e3e1104748814d009a02fc04b8df301a65ca473380c503461ff43ed94c6818b05d406240d39be6034c78f40599e12082402c40d39d2200dc0a690e31e123a440a681ab0692247202cc0591d89033e2d08f20818b0c8c78b40bf9d22025c28185190a3e3c6c0268f1f08822ee46f980371d223c7c0a68f210b4243943df409781de03ac69993831b3d005600a9264812b050c2848f191e4a110c01a8049012a3bcc05f8943109e212c429885510ea06e42ea85d70bfe1264770809700d102fe0248f251e3214240a180951de614bc2218035017e2154437853d2b2e18143d880ef07de3a4205fc0951de6110c01a8875037217542eb85f90bf612647709209012f4f2c0748d9e812b110c01a80f1041e1ee43d89209109a21544a185f910e9022e6f9859927c9020690c8243012e03d4060825704ca3b1425593ab09ce09e415f82911e4a30845a18ee11e323c6c0da94cf24be4ad2032c0f301d63bcc6cf9435280e19ac245825709560a349d540599e12080c10682111dc23bcc02c8f2480c70c9c7704059ac862f2c17081251f9d005622084451e36101c78c401380c632f40698c1300ca330407b8081019e317c0098bc713060254623401380ca33040698c130102033c62f810501ee0054617810b0212012402c85c30b8216fca3d80130fb2022c046885517da277405f80de8103005461780d31826042c0328cc101ee01ac3f38015185e034c60987db28f501960318cbd08a601945f680e70142034c609812318be02045e380ef0222031465f8015185e01642cc85a9034633243fd850d1b15048e073806517da018c65e84530b6a0282088c0e700ca2fb40318cbd08a6033c05085b518bd039e0328bed01f6031465f8081178e005461780d31826042c0848063197a114c02485c30b8216fc24c84b519921434214885710ba217c3d788170fde023c45f8c53188e065462f8e891976058413c829d011259bc64540658b82170c00a8c2f01a6304c0858109009202045e3808d0f5e1f9c5ae8015185e04240698c13021602045e380c5197e019466485a9019e319462f406581d2127403240c581022f1c00a8c2f01a6304c085810900c632f402485c30b82101ca118cc9018a50ec28180e717da02340c990c681cf039c0318cbd080e02045e3942319920314a1d8503198a005461780fb249a11e4088818918b2311a073c081178e018c65e84072846332406280e701de03c4074924d18be326c5f684891cbe4f3c1b4411181a6304c00a8c2f00b222fc09787e7140a434462f944f291e311a032c04900c9031600a8c2f01a6304c0858109009212642588bed01d20196046819300c902060318cbd08a612440808081018a018c65e8cc5020212440698c13002a30bc2da85a918be332428692f1197e03ac92684b117d903160698c13002a30bc06285b518be033c76f40c58202018c65e849108a6020679980810189034e0318cbd09e6330407b8015185e33140888bc701a6317c06785a101de126a069c063197a33140888bc701a6311c07b845300b2170c2df85bd020a0564b3d824701120bb466481fd0b36048c63c81cb1006203440788790a7611246658b57209e322a091c1fd01ee042400a8c2f0092016410f821d0436332c6558c9b01e214fa069c0f70212018c65e8453002a30bc02485c30b82043c069808f18be1ebc3f3806b031206146648bed0b5e0bfa088c06319e232f207bc50301ed034e2d0944900c2034a07bc063197a))) (q (ReplayFast.packedGroup 6 0x265c33a8a6927e2239c32788a1060501862c590b11e4e409a02fc03b035a0fa41f783dd07ea1c5c3898c37067645ac7bb805b819602e4456800d1e1a3b8c7368df704060bc4ad2404d87d20fbc8f581ad07de01341ee82c707d200ec37b80b3056630f45bd404d809a0fa480a83dd00b33f44159404d87d20fbc188822105bd00ee0d682c309aa00ec16281ad0586153c37b8103099a308427c403b87d258cc15e83e900763d8c63b403b87d20fd40094037a02a0d5c57640338a860dda016c2911f9100ae25b829b08fe12aa010cfd92635006e25593aa80270054006805b1d21003600a802b0026006c6cf80e91a6600342d7843709f5003600a801b00c200ac78f800d1c6e004c6f9810b027a3c8c6d2957900d61fbc43c8f210b3614ea00dc97b002a34cc0788ef300c200ac78f8013001a38dc6f9810b0036369404583ef1e123c8c02f813d20ba2e3c050912307ba13aca5684b71e2e1e0c2938b77032a03245848b030cce3a1c6c98b06803712d42d7905d0141005600a802b1e3e00cc00d800d1c6e004c6f980211b922d6a010c0150b3200dc0108f1b089a00ac78f800d1c6e004c6f9810b027a01240828fb309ca198c23c802d0a0614c48bb843329b612e478c84030d06021c76a840f0c920224429815f0fc63c24090820d04220bb48908ef31e4a09548dd402d80423c6c2268037002a166408284e508f2006c6cf802b001a38dc0098df3021604f476f811f030a1f7c73387cb28ea0d8c6994021806e006c00a859900563c7c0068e37002637cc085813d0092110428492ad007604140168f1900563c7c0068e370a1211040098df3021604f487792b7004211e430295f51e4900ee0098df3001a38dc6e48ede806f006c006802b1e3e38dc01d8f1b0a1212646cf80131be600dc2118dc9020a042c09e8049255a00b478c81b92556215a01dc01500563c7c2568032806f006c00a802b1e3e004c6f9800d1c6e14c42208f1b1dbe12b4abc401b80563c7c00a801b00673c8c2cd8f20805b114c019401b802a00b400d8f1a806707f402c815f0111006e0158f1f001a38dc2cc84b524a60bfc6998453003500b600a8599089a0bfa00ac03700563c7c0068e37002637cc085813d0092140c6d285091e36047c3ef8015279200b200ac00d1c6e004c6f9810b027a047c3f1887900563c7c2848f1b1b4a140c03385410e36005474880331e12565c106820308a23bcc77084b90ab2342414586aa806721dc792820f07de3bca00ac00d1c6e004c6f9810b279a066c0158f1f001a38dc2848f1b1b4a37240b8817b097e399c78b801522a100ae0068e37002637cc09e80290b3200ec748802b286e00ec748800d1c6e05c40198e66807716d4014c02918ca3a42014c0291cce003471b805b0a9500de0068e3700261cb46f9402998ca00a428180131be6003471b8edf00673a440068e371b9205f4a648f22805300a401982a925b640d47fc40338eca00a601494c9001a32346e480131be600345ad8e3680533c8c0068e371e4200a478d850d03222ab42b38889150500a679080130052018c748402988b20584948810501121bbc7c4861524f5006e22d80948027004c0ac90fd0036004c2da84c28037004c123810502b20034abc90390361005614a829d009a0012009c01b002a00a478f815d09e63c640808013088e10fc79289af1e35004e0148f1f02ba006c748810108b202240fe84f31e3200ec00a8097001a38dc09f80490f7a01a43e98853002611e4a37840f1e36100ca11401380523c7c7488459002a025c00d8013001a38dca1a8b3126aa367c0e08e66805300a474880131e42168450b4029803600344bd8dc880373a440098f210036004c00a800d09e63c6422c802905fe3722014ce911e4234cc240800d1c6e00a4733810f011e495407040299d2203bc0068e37027e53246cf8fe528e9004e00a80291a6616a47908e91005616642b6800d1c6e04fc78f80132992399c0b894492742140c28484811e3600b63b98f188027003471b8e91027e334c0098d9f1b92311404681a30ff61ff43e790d101a251d405784610d02120c11487c3215e127c220850919cd00a6748802b0b3200540068e37027e16a478f80292892399c4bd809916623724a3284791e325154222801121e500a600a85a91e3e3a44015800d1c6e04fc02485030a123c6c3b984ad089a3c642198445005e100c85986f70dde00a47338b311f723f0423c84d91e12020c76a862503b23b4a014ce910056166400693e91c6d006e78f85a1032100567918e91001a38dc0be80ca801b006c00a800d0b76019200dc081005200dc01680151d2200cc22c8ed9005602fc19b833906563c5c7708f090406052c0d287fb00ea1f3c4078df3003613cc6cf8f19095e3c6c2588864817f005474880370066116476c802b02ae020401480c5034602fc03ac7fd0fb600dc00a8e91282a01d2062c157002a3a440a280bf931e37ca019c0330e662e62019c70d0e36020400a8e911e12361c77986ef02ae00ca014c0151d2200340148f22810300dc00a8e91001a3c8c0bb8075a812399a01bc03700cb0054748800d1e463c84031c59d0321016e07780651a6500de00a800d110900ae07980ef01d600ac7798d331b3e131c040402d806e0054016800d0b7500de01b802d09320034791851b1e36) (q (ReplayFast.packedGroup 6 0x3d340648191016a02dc5358a5d0a6615c406f4097805e29a47ce8097016e29ac0c8802f1e9a29742b880b50a66037eb6a8a60816b299c05a86ed14d102d6017847114ce02d453280c9032215742b186ef016e29ac7a68a5d01965a9447391010c9e19c4067896314c20e4428591370a02103497285cd14c617d434684ad2ac903267ce802e816b0284533403d8b1e2bf4658402f805e29a401e8a59008e025eb4d8a6480ff1c6424b403d805e29a401e8191012e299403f972114ad025e0178a69007a1e740c8407f805e29a401e81910f32299c05b8a6b06e2522c52d932114ba15ec23595ed1862239c4718a27113a3da4115961b14c658eca798563072240fcb7a403d805e29a4457802f14d2296c05b8a6b2d362f1447388a1116a2992017ca5b016a032452e80e7012e4c840c880b714d603845338bc511ce22742658f73111200f40b6816b14c200bc03f8bf508365b845314097816e29ac0708a670e323dcc444948b012e037a070c0b714d61c2c377854701c1039e05a8a5b016e29ac52c80e714ce2dac0c88a610ace13fc46c88d111b6219c7a987b52332032a073ca590192297405b8a6b14b626340c885830a86234a064ca5b016e29ac06481912042238c3d980e714b213fc53040e7816e0324281897c819302d426c8a5b016a29640648a67016e29ac33e8a590cb615eca2683912042239c88080e7183e298c3418a610b7a589c4df81c3048a089c5138665189e09d2073ca5908c2039c53185f5016e29ac81088e710ce15ec33e849f0836572a073c0b714d64084473889d2de22982064c0b714d6296c3d186ef0aa218245cd8a62816b299402380b501ce299c05b8a6b14b24c8452e86e10196298406492ee81cf02dc5358a6514b6011c52c80b52642297481088e7113a44043278f730dde033c2a884f914c2093c20696bb0b9a044c8a98c9314c502d6532804714b2296c05b8a6b032202d45308b7d14c6034c533870901c7008c4a340d3978a4064a9f40b594b629940c8804714b21d3c52b80b518ee298452b8a5b016e29ac2ba804714b22df43738a632c9202e413683b311c64bbc3d98a6701a657f205ac0b714d6193c33e80b50172038c531964911e2289a071c0b714d62df453040b781c61e44533879514ca1e5c0c880b714ba44d453080d714b5038e389948314ca19b40238a59016e29740658a5b0afa201c7d380b9019a038c0c895330b0e45446dd40e38196296c05c80cd14ca011c52c8599164244a487e8d771b661684b038f72816f02dc8c280b92d3e296c06580cd01c606442bb85910e22419c3c08dbb0c6a0a7a071d69f0f262994023932114b102deb4f879514ca011cad68a58812f3dcc01eca610ada025c5358b7f11ce227401e409788d61a147fe966b160a032c52e81910a6627e4531868509321b4405b81df03221b7c26e84d7086655cc2fa81e9207a1dfc46583af05323fcc43380b90d02025a01ec56d16fe238c3d988e51122239c88086fb0dbe1b443798a69225600f4297871f011617d4531942328f900f61c886f30cc6038c3098683165a2c144048c77059622e45a6803c81c71bcc534865509321b7c3688a6329365bc42fc8a5d0b9a14ac206933d09f503867b98889234a037e0b3856d0e761b7452b82d30eb61d4c0528c0f0171034e2b38a591ee6059c52d85750b321dac38686ef171a13144d682d314ae338cb4e875301720f041b082c101a613f4b448fef267a024c30f40d3911203462a38596819f1b9c53040c98ce2193c381857f076e0ed484c80b91d46295a050c7a5014102fe547804715a102de2f994f10bdd020e0418085195e272a050d1cf014202dc05082590dda0eb405f40a181921bdc99680a0819309641b0870d0dda0f045258075075a481c0438c9680d30eb403440a18d920282037d20705b60e9403740c581c61a1c46a40b7818a19943d2825906c21c3401d94832d12476c9c08b8d00b60b9c269859718b622e405b40c58f4a0d8438686191af502fe3d283610076100458f8c6481430dac37b87a50e1a0b6c05089a504e102863868162812f03347ff409582162cba01bc3a5006d00fe1d5803e811f119c20c406189820182045c6e31715021e0ae898e810309ac94d407f88d24ba203ac3f9001a0fea032c7131b11018e07688f280c303e425d405f8a8e2ef202dc5550aae022201dc3610f4a1c34475400d87de040c0068bcd00760f744ce8c3309f901361c48f6303f50116b288ad68077040c4fa800d808a0fa4b19806118320194026803b07de0f741fa800d0436017c45e8ead087a0b2c12f826100c60e8c90f8b250a72016a006c06100ca00ec05c80cb115a01141f483ef07ba01ac0064045809a00ec0d683ef07ba4cf4094897f133a35c2006c06100ca00ec05c80cb115a0fa4b198c19009a0f741fa82ad11f6299c53488ff14ae29ac707822d0cfe239c0068ec9008a3fcc63b82850596279c0f08a6480d7360464f4061807606b41f783dd07ea162c3898061042a25fc033834480d331dc00940618e260182033c6d11645019601d81ad07d20fbc1ee905705c60e2c0328e512b3e21cc4bf406587d23e0431d83dd05c60e2c1c4803b035a0fbc1fa82cd00fe0194ad9833c80cb45ac38b950e80c7032c05c88ad001a3c3469a8df71b52148c7e98cdd16ea00d4178814701d2) (ReplayFast.packedGroup 6 0x1b9c63188890ada3dcc51e859723b628e45bf88e7220217342fc8a350d062784582880900d1005603c80832e6212440148889014a13242cb80cb002a198c7b994c92e62023c0898bb909ee091c5a588990d0601fa047c4dd0052222405284c90b2e00542358f7329924b6cb98841509fa4a5c37b806910120da4002808f17662c141bf80b90d0627bca4d852b13ea0c9c358408f80d209341d081dd23521ac200ac663111211ac7b980a50992532496d97310052504c0658597011e145c011811b18462fa43578c8d0d4a027400a89d71d790296b9884150cc600a47b9846b111213243568c090d72165c596880900064aa45f48c390482045c04784fd0bc225da047c51712b1020e26c8079811e1d440478029111215b403c8083014a07345b88bb718a2037c07040a5805e02a41cc8ad081070e447b98551049e020c0118f610f4e02ac1b6967b18dd027613f824b0009020e1c880ab18ed01e60478083005202949908f9d111215b403c85ad002501e61d68269046e326403c8ad301922b4203cc6f7013a36746df8b85017601e454f8c1f159502ee56c8ad722564564b174083805202949908f9d111215b47b980bb06fe0e0c0678083193202740748ad71b82463401740e98ce201e456a839b1b8200ba04ec88d11023d4c46b912b15b20d543b640839ee60e0c0b6816b00461bbc2a880e3049e1e9c8b188690e120274041913d1f82187c1878ce0819f02947ce88890ada11e406740bb805202947ce88890ada11e405d80cfaab62b4c568870301930f6c03c40bb8046029406593211f3a22242b680130f4e32647b080b913aa0abc05d8079076e4b8c56a40bb95b2229456b40a581964c84444856d158a2afc5618aa50ce2194c38188df0176426453a87a70dd2033c1cd8012811f00a47b98167111215b40528653011e414406480130f5603b40748ac314ea08ac18480f184d200ba076c6ef1ee6008c0b5816d01c62334392807710d20f841c440e9971a194c16980e915b229fc3738d1081d30b4c0748cb7019503a6338865314fa0b6c03c912b0dce00bc380870311b22e7ca768a77046e228426740c980524144444856d01d203245b88c7701be09a407040e9a0a23144064c023171a0322070ca7b072e2b5206fc6fb068657b2064d05100521eac00981cd015300a4444856d005e12541cc867115aa57b45618aef11cd023e05280291ee6222406f80e10192599c047858f033a2c847e09052811f029401480df01c2032496d83e707aa0facb3383ed1ee62224a4592a90b2e076c0548f73111244dc61c808f1b8502a601488890b2e032c3798f7309fa31b4a0482a919ae521431280a92846244cab68dbf0c422c5471f8ae8819300a406f8391032222242b683ad13c208dc0648ad9158a2b5c895915901a903263298671019202ea070c6ed04d20eb206fc39f0722064444480df158a2b6489588d911ae228444880e115ae0354a9f8aaf0b1e2a82070c0231719037e01183910ca60644444856d0ce2037c46680e303f21be4384968d11ce238c88087b301c22b0c4b18f710736033a070c671072201e4565839b190e00ba06fc6710722194c0c888890ada02ec064858f033a037c206823f15aa44ac1cd88d9188200ba064c67103f21714b4688e5112201e406a8ad481772b0ca268ac0814b00a44448ad301763d340658aa90e0603241c880e114f20e7c55f8ad30ada029433f8677017238ec56340e195a63dcc0b388890ada461a064c0cb00522b4c7b98167111215b48288ad101925afc53c40c98052414456980bb1e9a2aa438188890ada008c06480130f56038c3848f61157e2d2405240c995a20e64476802e817700a456988890ada0f6c54d80bb01960324568865d11be29e401188cd159e51341cc80b68193032c5698f7302ce41441c8970114f2005c7b596c6817700a44be40a595a62b4403cc6591b6900a6444856d0b2656b4b358191116200bc05280290dbe1bcc05d80c9100e2aa44038ad1157e03848b8916f083601e2064c8890b2656b4b358191116200bc05280290dbe1bcc05d80c901bd01e67b888d7112221b4567892b0dfe14cc03c87230a2629e41a3812b15c1038607080e71ee2236488091f1200236fc56340e7953e2b5406b8ad08193103420b917722de032446c80e11ebe223442d8f71155a2b2c54f8ad52c362b42070caa515822a5c55f8e95157903262069101113a3d7c0648aa481bf3dcc59094988193103420b91771ebe45bc54b8abf1b7e232455e40bb80521bcc36f88b1005e3dcc0b397310a3a103420a82271012066463b82d506f62104855910111ba3d7c6518ac2805322c4b3588891ee602ec33197310f121a1428e8415101231dc1d68c3917aa13f43bb8028817722c405295ad2cd622242c980bb1c2a13f205dc0bb157e00bc7b98167023a209c3bd8a78817756b4b3588890b263dcc34c80c8814b22c4017966b2b5a22242c98f7302ce1e1c377870701c626b40b780a50a3a02ec064c80709fa2c847e040bb957e2b4453c865904560c2205bc9e1005d02d637b91a50dee02d445c812509f902d6335826f04e6074c05d87d4805f00bc05a80970192064406f8a65016e238c3d991ad0992296205bc0b714d603240c8802f1e9a29742b880b50df6482c848876d14c619fc05c80cb076a233c52b40df805e))))) (q (q (q (ReplayFast.packedGroup 6 0x477c0178101145604245268a6c821340dc07d41019cd603ee0288059151603ec3008a8681f7016404b80511516015c05c86fb24ce28ac15786531f9603de1db80ca80af014404b805901f6064407a83c101ee28ac1d486692b520af433d80571dca2a2454081df151617f4b8b8bc481ef025c02880f5210a29b402c8101005e03ec07b8190820717d42fe82e88203599c8ef83a700b2025c0288a8b0e4e2a1a07dc7a10dea03ea07ec3c100e903ee3d0805101f603f4536839f077a3e4207ec7a1187e066417a40fb81961e847c78059005e03ec0288097076a03f43338a8b150e39cc51540fd812e01643d0802f01f60ed416a86fb0dda1d843b386d5072218bc44880fd07824a240528f3081fb00bc372861b0782541a07dc7a100a2025c26c96170bea42145368f8f150e28ac06583b5166d03ce1dd807480a31bcc079805101f60644b4d80970c2e01641ed8a9b157e29e45e285bd11ce57c49338a3681f703cc04b80510c2e01643d08f8d0ec2198451b863915362afc53c822b214616f4449809b11ce15ec5bf40f380a2185c1cf9083157e322402c80970ed6185c54d846101e600bc1b8895707b60e7c0c88bc511ce440443392672caa4d4c25080cb146e165c20d80cd2b3a47c405c930d158d03ce04b91b50f6e181a028cf9d01f607348ef83a700b2025c0c886fb0dda181c9338f4d18d6026c07982db157e367405289c700a103ce2bc80f314ea0ed44b28d9d1b7d03ce32886fb01e503ee8fd80fb00b200bc7ce8191012e5a6c933826681f7016404b8f9d032203ec30092ff11de22ca07dcf9d23f629d407d9267146503ee02c802f0322025c07bcd57019503ce16d87e0812f47ec2a68a7f00b203ec01780fd01ee185c376809724ce28f204bcac50b7a011416a86e50e9a24fc34c83931ce6370440d80f3012e30ac41586eb075e223415a82b7017204341a5885b1742047c3ec88bb159a1bf42e3841d0d9e107c27740fdad36153456940fb8a9a477c56997270dda15340c880f70c2e0e9c02c8ac52caa163c5578c990a6628fc0e740f78e9e141407ad267002903ce16a8dc104560e4caed40598dda03cc3c5805915ad025e40e91010b7a08ac1c98f5f23e24254129869b08fa58c202cc0590dda499c51c405981961bb4079879f159e016405c82af0ca619c43d08ab70af2320c8f340598dda03cc3cf8acf0ce21e8455b908500b20e9c07b4059a10a0f0412186ed01e61e7c56786710f422adc3a780f5012e47b41ab8059189103de53380f594f6032c2bc87cc81e75c7c376854d15ae29ecb4d918b19be41b4567856d02ce0e441d3802f1d82032a074c8070b7502de2b8853309d102ae89180fb16820312031c15d00ed00fe00a8a90804b02dc1ab802f01960f640d783e5001a0fcc00980f301ea00fc5ba80631772454cb3d887f004a25ec02e80dc80c70d5c1f983e507b200bc079801306c200340d7835d01ea00fc7e9800506be10f406583471bee0be417b8ec901d201740558d351c4202e466e8eb31d6219fc1588da9064e3bb40668b5300c503a61ab80cb07b200341f9897b01d24aa49a6403f86ba032cb1d8747007e498c07440f5ac6601a2079c01306ba0d5c9948f81013a34dc076cdf705ee3b2205bc35701960f641f2800d07e6057c00980b726523d8c7c89007092902de0098357005e0d741b080cb068e22b405c86c72c6631dc66e8b751fa60174ad4822f076a1b9405b95d514ed03a643f832700a9037e1b982ea81af005451d85671455033e2a3870b13022ee429540338a86160c3ae803281930bc48f5802e80434cf401040bb8712377205bc2a1293a0a8a055c3e507e6388443b960481533b0c75d82f71e0d02966df9389159d02767dc9153022a0e2a047c15d059a1fd2041c165022e156c0f1403b80761e941ff407f82263dec11940798316032a014c7191045008e8488a34802b0054011802909b228da014c0151112008c2c38a3d1f3a28b433e9321145e28cc2b68029145201e451c80e30e1228d47558c1e80f31934af6860125ad00a600a88890046161c51e9321145e1c0c0658f9d145a28cc2b68371076a27a43a888e7147622743738b9f2d7600a463b4023802a28cc444856d1ee606440658079146e19340118a3d00fe163c51680d314721bbc4c085470e162334180874301c617d435a8a2880ff00540118a3d00f228dc0c88a33145e5a34472889101aa28e4377807f098a28a203fc015032228cc03c8a37145e008c51e968d11ca224406a8a390dda032c51e8371032228bcb4688e51122035451c8a3b0b9e09a463b4023802a01e451b8023032228cc44485932b5a28b451780d70f2228e203cc023002a01e43ca8a3c80f3005403c84c9145901e6b9884150cc6008c00a8f7308d601e4514880917bd01e6444876b0932165c0658f7302ce0ed400b88e31ed201fc607822700f101fe97d8079a27602da014cd9d1469008e00a8029146e06445198889004628f403c858f23b628b40698a3880f300540148a370322008c51e92db146628bcb4688e51122035451c807904d201a203cc01514665a34472889101aa30a451c4023802a4b6c51988890b2656b44588a2d145e01a406b802314721c1c4a340299ee6198cb98841500521a1428e8b2d10124aa43594029802a13245169731082a103451992db1476) (ReplayFast.packedGroup 6 0x70c54380b78c0239a2010c0b71f3a019400f802f032200842b38d9d14da089c5484021803e00bc03280cb023229fc5488ef51b3a008208cc57912d502de00f802f0722290a032c01f005e0e44521801f005e0b6c0df81e50722069437d8235021a02e4af286bd0311017611395e5021a02e2010c2271599007e010801f072a29dc02e81db00ca29b4051c0470146315404d40a3808e3e740c88567016d019617681f1003e0e540108a7700ba076cb24903f29d629d202ec68b00ba5b9c537823715fe5b940c8405d8dca2bdc3878047230616540658191046e44e429985670ae643e200fc02105da07c40de801f00ba0f0c0ed405d875e06fc16a8699132e56a447180b91ed235240b3805d206202fa02ec2d5132e238c7b4963d1a91007e0df82d5004206f417681f100ba0694ad480b92bca238c7b48d49003e315434c963d017d007e0df82ed03e200840de871b07220b5402e95a901720694af288e31ed235240b388e7076608b438b869903823dcc05f81e50d1a27241568f9d0322073c0f08953003d01760df936303221c3c34592a50d32563c2c880bf0372070440380cb2c9219ac29980b9014656aa010c6e50baa008411a81db07864d8c0c895d3226a070474a81b8804317f4372839500420174aa988cb1142419489a8a6e80bb0e54123802126c606440cc85fd0baa0bb40f88391068e0bbc1788713023e0ab41fb8c2d0432077c08c89e3067e01942b3822f0d2601745ca848d14d908669b189d9067602e40a994c51a85047e32785fd0cde1a8412488b682330cc436e406585f6019419d84a304323762010c247072a193c17681f10dca076c08f802122ca046413d82ad017208bc120402183b6091c1ca81990c9e0bb41c8871b0d320d1c03a81cf049222dc47295272bda0ab41fb81ad0b6e032c27e802102c5092637e85fd05da403444895571c3e077c29784fd267a0cea08fc64f0bfa047a123c64f0bfa0ebc1e1811f03b509068b2955303be232c15188a10d2a59dc537423f8bfa01ce3378072846b06f42fe86fb047e08d40df80cb048202e41de8247037256f460f858111ce070459d889d068e2054aab4241abc6239c4508240848f08d40df8471077a1a545da864b048a239caf681118ada0442122c89d1142555ca9381df055a0102120cc272652072211fc6e3031108d62fe88f5046719340c442278df61a6432786e1044e08cc11a868f2b0d08d638d8391072a00bc16d80a5190a2af2119c8e51051089e2fe864f11e9039605c86fb044e06fc53a94ed0c02295c61380e5116d089e1578d6307664b8c0c44225855e090c33a81fb034a22945624223932a238c1ca9241213a3db2070c0b901c22b5c0658223155615fc0e58d6329de299c0e68a7a8447072c4f08a670cea0abc3298f712a4a2362070c0b90e26088c11289c301c1089653383990395088e45882af0786194c53381cb1c0e2364450952b0e26563c54e4221845a0ecc33f876e843f1c4c573421d9d4a5aa47954217a2723dc40a341ff83fe45441c7420f93c222c42cb420d9b3a5a147ce8d9d1542232456640e39ee6038c4a380150a42522c11a8002840f16640e78709040e2344022964901724ca40178f8314fe07a416a963d2b5d081e2cc81cf15a60694373970f002a038c02281e8840b17dc102404584d20112102cc75203613fa022cad3040202e402281a50dce04344e78acd038619bc7344201808a069437386750de2273a0c9d4f314ed01b60c9806c83ff08e48ca413d827a06420fecf9d1ae9039e5dc879a80a3014407340d780a2035a034c05100d1038602880e083f701445b840bf80a202fa0f8c05118ed07ae028849483d301445ba41e580a22de20f1c05115b50786028847283bb01447e9407b80a201ea0edc05116c907660288a5283a3014449a41cf80a21eaa0e5c05115a907260288a3a8383014455641bf80a229f20dec051159506e60288a9e836f014454741b580a22b420d8c051127106a60288b54834b014456c41a380a22e920c7c0510759062e0288b1c8313014456141859eea408a0acc561169e060c0c78e5a820310ec3e28aa0806f0e948f680370cca520c3208c4b074a400c165863f1c423dec2b24037874a07440e9805923da0d5c01b8b7b030a05641f081011a1d06161d291ed290602845858076806f47b48eb83c119e600da0bdc323064a47aa031c15900c505de37b8c6d1d5d058e3e28f9d08762a820b0c55d129e4542054c0a90ebd057e39880ca82b70b8c1e3833e82af34f46dd89a10fa10556540804715350526a7e8434828f0054515402b80560a7a0a2c4090061050e47388e911421ed4b2685a30bea55ba09fc115159d04f62bb869c8243055c090413b913613f2097c3c300bf0d8438691cf1af6017c571412b8e1a1bdc4f089a5063104a65a5915109e904963808c87104241c208cc6fd0231048e1ab807482431c345ec411f8ce231a434f41198bfa0a5a08ac047151904464a7855c821f10ac01840fd86ae03f2086c35705b61c5c1e095448217188c546410985ca046c39f4105820a2bc47534105832a060c711410188b6041404440fb8f1a02e2039c64f00e503d63499010812f39fc04b8197030635a204bcd8d02fe3a0202cc32523d9006e13282570035015e004931880a303d402b80b900a2016404b86fb01f6)) (q (ReplayFast.packedGroup 6 0x14406881cf00d203ec0e581b5046a043407240d18322014406881a5019e06d407d800301965a344718f692bc203c2068c0510006033c07d80d102162b1456980a3072e328c46c88a1113a3fcc880870d0196046c566811f023202e4944810d0bea27b401741198cba568c1d881191155047e1cb8ca311b23fcc1d783c1017246cc80e868d1541046e38285f70236309c1e080b88237321c81581199c3600ba085c3971946234423d819081a3033c06881b51f86000c3a686c301f608ac02881a50ce20644b4688e71146238c7b486c508be158c0b3868f06f9040e00a8a8a81f7033c0c88051039228dc51e864f2d1a15c406b896b184a28e40a181f0819f064402885030006028464c80cf01f607440d881a50392072c2998103002a06dc08580b9023217d438f847b1185046605081cb251202da085c65f0a6615c41d9867f188618f49258221060e3bb447286cd05b20b5c461846308ca21b481e87af0a22084439b4103839208ac2b886c50dca0ae401780b9021a06f484888e31ed21a3c1ba40fb819e140c02880a11932064400180fb15ae28e42b885eb0ed21ba4017810d159219dc4708087802a021a07dc0cf00a20644001853301f628f405180cb0cba15cc2f240fb8dc2005436986330ead033e2818051014232640c8800303f615c406783971472225406b86e1110e168a05bc1bd016e0622067c1910142072c0f8805103f6062405b8d9d037902de37185f90bb5028e03d803e811719f438180030e9a07240db822b0116239c70b85bd0311022e00189e90195014628180a3100e37c404580a30d3202dc1e187132b1e01440c440b7816e0f1405180030e26563c458802f072a1ba470388d71122033c023810b020640f205bc0a30196000c05c891b016d028e05194830369028ea4180a301720f149b181911f522b3c389958f153615bc54580cf96520052051c08b0146033c3ca91351535033e33680a329062a6a051c0030146032c0668499076209e428180cf078636a2067c0cb1152454490f83c309e9028e06584990b32140c3c88795159e14cc60a8a8b11121de470a849904f256ac4549151243e061a043c5671519018e3748216807b2b14b8c8abc80670b54a7486552c8e2b145dd82b88007000c0c880330aa2000c0c880330f4e0664b434033807a29bc0018191037e00cc53c8a7b0dc20174b8788d11ea6018c11b902114fe236444e961b2dca29da031c03314f2000c0c8803d008e4c84536403d807a3d3411b403d806629e401e8a7f0ce229ec37d81bf0c9e032c37096a50afe42641c8801f005e0b6c08f403d800616340c84033800606447ce8003032213640658a7b007a29fc37d8a6f2b7a00cc11b948b11ce2274031819314f65bc453a40638006064426c80cb007a29fc5378a6d08c21eda01ec08b0007000c53f9135000629fc4f2800314fe00f453d87070b32066434c8947034e0b6c27e8b21136d00f6537800314fe06fc01e8a6d0e7a03ea01eca6f007a08dc0318aff14f1018e001948314fd00f623580031ffa29fa001c1bf007a29ec37d806314de000c4c68a6c80c700f453d81bf00c629b48d688d11ea6231c0434063807a018c53d4087807a29ec37d876d212219fc53b80b920b608dc08c803d14f606fc37091ad1d06235a01ec087007a29ba043c1bf019e29b4051867d0aea1db447187b3023500f60678199010e08dc3c7803c810f021c09d88d11ea615c440f90910cfe29dc42180b8827706fc0678a6d023713fc53a40cf810e028c26480028147021c0cc86f90e061c0411b8a770a8e18447f640878ed6066453c80a314f6021c0238a6d002a3dcc001866b0df21c0c38089ad046e29dc2a39649019e2fa47828fec8147028c08cca6d00c7018c00a40a3837e028c2b38740810f021c53a40d18dd203c2043c1bf0dce021c53b8c550d1a1c2411b80e312d2159c5364087837e193c3b582050bee29b400a8889162e15b481f8964800729bc33e85750eda239c47188a10f6629bc0df876b0b320664444801500c629d453d86552256000c53c8b7d2a9229dc2fa870901a23fb2001c01500c629ec444876b0b321a6400191db0b2d018e0df81e511c61ecc04386fb03ca074c1c88063043204ec7b9811b023104ee37d81e503a629e41c88063059604ea10cc199037e0b6c53a8679238e29da0e9c8e30f6606fc370970f0722007c0e982db005d07960f28e9314f107965e28a6f0e361dac59c88891e9a15b481f8548827719ac0cc8f73111201fc09d41d3837e007c327802f023f1af453a411983e219ac017801f14f20b2c73a400391123dcc1c88a790cc6066416587a514f6018ca45807f060a000c09d408bad4e0642043d12b14e9018e0df80630caa29d2031ca79037e1b8411b846b0a66166433186fb0ed606641c880151ee62ce453a80b90cfe207c47388e522022244391808b068e29dc3418231165a018c01782ef0ba60b7438b840d10d21b740438b9480c70b6c1898fcf03a6018c41e40b7916200ba02ec01f005e11bc02e80150041017600f802f05b6193c1c880b714de2a8454b86fb0d7a017205bc01f005e0e4480a81c30dc219cc08c80b714e904660328ac5044e007c6ce802e80cb007c0178391202a070c34c86012a0222347a9805d0089008600f802f07221a6403286e10042011c0aa8673202a) (q (ReplayFast.packedGroup 6 0x4ca402281af0b5616dc012872f0db202941e980b3019a0cec66a9337211633d402a40cd805e4bb470040b382c6032a052c5b7004a03ca045d4ef146d009663283d926c60092028cb6900a101fe06d810e80df02740f84065929e2d0202ec3971a81016e076801280b30414105405196362e4c2be8b86808b0f249b1403d803a08da016c02d01f20a4410a843127b900de3278232804300744f08236803b014400e803d0a06016464c8ad7006e2b4c02e81910a66016c02283a500260084335806f00ca02e2037c3a52c4a38a4562405b807a014406581a5006e2b4c001802f1236016a032c2011589017601b8065007a014401b8ad300b2011456b81a5003a0e940098f9d00b900de065801d006e01bc066802e80df01bc05c8003076200f4028808a80df00f4028801d006e134455080450a06136499a8a910bea032c230810105fa01ba01bc01d007a014402c8ad7032201fc05c8037014a00ba01bc01d0a0600da052c03d00a2032c00183b1011706940ed8032808b00f4028805915ae069400e8503000601143d48191019600dc01781e900fe02e41d8803280ff199411781a5181e2c4411d404580a200f400e804500cb00f40288ad300a200f40d28003005e191402dc03d00a207a40d2805915ae007405c95a9047e2b3202cc051007a069400e80031832064402c87a515a6016c0658065005e246c05c869516562a44562820500df56a4566406580b21e9401e801d00a201160228ac480b700f402880590f4a2b4c60c8191034a007455080470ce62a445628207008a2b3401781e91dad01660658051007a069400e8503000602841b0870d15a6016401794811236236405c889d078256a456687050cde1bbc6bd89a50bea552c19d40598e1a0d84037403d8e06000c02c803d05a60b6c01786e9072a1a3c8f2403d971a00f202cc03d003a0144001805900fe2e3405081b50ce2032c1da971511ce3fcc0ef80650afe0d84281832d0116016c4be80be80b7032c1da80a1036a19c4b8a88e703be1b54450802f0e1a016c7f785f52e324bfc0de81b70d1a038a02dc36101960ed405081b50ce25c544738ff303be019419682d50e0632741fb8391249602e40f791d501b2016a045c7a707023cbc2d583fe80ff000c02c801d007a0d8403f80b9057a08bc1e082a305420cec31f913f0ac501fe06583b5005e15fc16a870d06c21c0c32b8d6f0722059c03f808b06820b9c17287490ac5022e1978b8c80ff00bc1b08503248a0cec03382e502420c947f7938500d5019615682bd2d5602e202cc269007b00f400e8503014a0e94059806500b232d2032c0a5003a0e948f68357139e0b6c0458703000600f405c83b30cfe404c4738ff300a2140c0bd80cb00ca0ab41ef82cb001a0b2413092312016057c06381df1b9a0d0408988990e2e161434b4065803a02941d291ed01660d9c045801d007a02941d280cb0afe03348f68703000602e41d9867f2026238c7b488e7045a1d340b3807f24921d4c325866b0d96228c06a801d00a2000c24c8461017e04fc5458065150d03567ce8154819b0e941ac83570f5221f40d686c6814b022c3818003007a02e41d9867f2026238c7b488e710ce3fcc1168503005e195c8f4913b03ba007c0b381b509a206e406580cd08420a240de81df0e2e27cc2b1409380ea00941fe408b83221c0c001803d01720ecc33f901311c61ecc4739101003a032c0458093159e072ca40802f139e367456081c3014a5402049c5710e06000c01e80b9076619fc80988e51122024c0178a411182007c0da40938a661c0c04981b51c3e3674052409381aa06246ce822681171c0c001803d01720ecc33f901311c60074281808b132a00bc01bc037139d022e06581910e06000c01e80b9076619fc80988e31ed2239c433801d0a06022c0b3809301cb3dcc0db409382ce46c481881b88117032c116924922760e440178037202900f600e822f011600f41e095a9010e06f4b0f81df175e2fdc0dc403d8116007411782bd0e06014400183c12b52024c0c880e509a21a5406582a30afe077c3b8822311ce00bc88089cf014a070ca80803c81cb000c028801d0116024c0c895a907820af4065857f044600bc1d296c106ae5664052861b07ee16c4796409387820af428185990ae2088c01796c1139e00dc0e7408b8d1e000a043c1b500e708d40e5401d800601cc045801d010e238c3478dea810f024c0458073000600746b180b901ca021c3d480692042043454c80cb076a410200ec0e50116021c04987a900d202840398003002a051c51c8a2d0da60d5c33e857b08c251341c88d9d01fa01d451a92fb003903967ce80868117021c0458f9d0371022e03980150115024e072809301e300540db409381ca024c0da40e5810e01cc00180e51f3a0f6a072c8f101a1024e049808681a328dc067c14701273e74023407380a228f40d281fb010e01cc56987a900d2028456b86e11946236444e820c80e7021c60c8051147a07ec56b8225017201ccaaf81a515ae1b8465188d71122140c64c8e1f0e4214bc1a383c1021a541c049933d20bd01ce0d28ad70d32560c0398acc810f01442818191019e03ec0688c99039e01a404381a503f6028c56b8ad30a66089446280b9021a560a043c0d101f6033c0c8800301ca0e5c08586e1159e021c61240e5819e) (ReplayFast.packedGroup 6 0x393c1498e268033001c1e08089019602641ef801b0072389c101804b001a388c00c8d1901de00d41e08ec7000e356c2b58dcd011e1ee487190d10b3251d423c94af1eca02f4727869908b211347238d1b0e3a183a05ec1071eca139435b86af09522cb41b483872dd5023e065801b0782001c1e883df07ae0034a578e4f011e1124723408f843604b404791eb1a6d023e10d8107295e0b440478e4f0d5e123c2238e42811f15ac10d82d1112e0da2044c0f901ba009cba740399fa2001a00dc0071fa2026400d820304220f041ef94af1dd1006e00383c10436041c16886b7003601241e08019001a0f7c04c8ec707a2004c04a80391afa02241a688330ffe06840bc827f019a00d404793f11b661124a578dd281130f441ef801305da0eec0f84039859e031200dc3c1003200341ef80991d8e001c00d803901f2003485d8fd12e9e0bb473d802703663eb41a6403984063f4473d401b801a0f7c69080351afa0124003821b01320f441ef801307ae003408394af05a23aa410880951ba2023c750914d08923faa00cc00701fe02f4ba7400787be001c1e88013077640540f84007877602641e883df00260af407180070032006c17789cf005d006e01c80ef003500e61b280da8033001c04c80e30296090c1e883df0026003401c89cf003238946bf80c102f203ac7bd81a10f8e03ca01cc0070132038c12180ec80330bbc017400786660264071814b04860f441ef80131a0a001c06c8dc71bb5001e04c83df1a0a038c0a582c9058e090c1e8801302a2022421e80070b9620e443c832506b6140c766853b0b423b3a003c14b00720bbc1a68831100a071c916800727e203ac0778d850032349a071c24301320f441ef801307ae003473c82ef041203f41978333066e39ec07184a5245a3a84402814f0e6d03f604c83df001a388c0a08e7904120f4400982ef04860d3441788310fca20140e3800f003a04c2079cd7f27763492076c3d107be004c006814b01da0bbc104834d105e20c43f28805038e003c95d80cd167e3712076ce251afe39c46ed40d985de0d3441887db100a0362071ce791cf637445af87392459006e00d8d2481b738942a58e5c81b3071c916800f2232377a060ce791c4a35fc5b08e5c8133032c1eb83df01b634c40068e8b01da036400c8d9702e63994a0983df07ae3c440068e8b01c6036c69883d100260d9404c8d9701d63c4c2d081ab0ffa21ac1dd8f7b1bda15a448e847905ee030475f40db87ae0f7c00680db019603b406c80fd001a0f7c1eb80f281fb146407dc3bb007903667458f15062e060406c40f39d163c442d08f1281b70f5c1ef800d01b6032c076ce311d165bcc0b883651cc9036e1ef83d707a2004c0068e8b01de038c0d587fd21a2036c12183bb177247ac0f840e3829a38d4807835b1e21036e9da80af1cca023406cc3651b2d03560ae84ec819b40b46e8406b80d60c440174067a406037a02cc40b13d500ee34c81ce805b01641ce839b0076032c033802d07d60f44006825900862b5c01781a5014628f4031865d11b2087407c80610c6a18ec8128b4524e64f6c5698f4b048a2b3202cc03b00ce016453f40919696450c27a40598042063c01d80cb00ce0af41d282cb15a6069405c891b005d00ee01d800301960ab41c8839b073a0164162802f032202e4b6888e711c620743d98063039208a484a8188810f156c61a4059873a0e6c065802d0ada0ab41c88059008600bc04883b70172027c3388fc3016231fc04340b18dd2513484c870118fe2b2204fcacf036a28dc37d86e518fe1974b1690988123024456781b5146e56fc9054091994219c47e18c8280b30fac12c403b805a00ec06583b50ada0fac1f183d1001a0ab41c88f0d079e482c45088e31ed20244338809f00b2037c79481670e3a0de43148928813f0ab4030864b0d4502461c882ad0ada0f441f5800d076a3a6c04f920b11c61ecc04886c501623d9c3ab81670c96037c030c0610b9102c60da82c503b1027e1da83cf1fe608b47c98173050d024690588e31ed21bec1c882b929c60dd4316822b289a06d416582c5031500ee04f81cb07d6032c1da83e307a23c340068e9b0296027c016803b012206440da80b105aa0b5c81d8ec904ba0722058c56d07220ed41e788a1055a174433888e31ed20dd431486a2812300341e883e3007600b42b6839101960ed41e783eb19b63a6c786809f055a08ac0588091025606a2048c19f012102c611583b5079e20743e690950ce2068a048c8a1103a1d2c1c8834f106243440da86710ca6593c12880910161027e065802d0ada0ed41118371004200ba03ccacf0dc21bec33b8c632131019e1c8825b290601e41f58067214d01e61f583d1043d019e01683eb07a2003431a869112c22d2c06f957f022e2c8409c40599696504c06f402d805a01640c883eb001a019ca048d9a80cf0fac1e8800d02b2032a02cc3d107d6003402c80ca805b0f4401683e300ce1594ae1847706a1019e01683e307a22674084823c805b0fac1f183d100f2033438c800d142e268404f802d00ce266a066c719026a04dc1f583d10aba003423b84750062366c0f687f480f30f4400685651eb211dc8478078816701344564025804a00f2052c791025d009601289530dde04843fc4025804a150c01e40519f3a0142012c543001a)))) (q (q (ReplayFast.packedGroup 6 0x24bc3cb80588073006401683eb1eed0066004802d00864ca41f68039055e1e5c8d48f77077e0fb41c483f30f2e006436c81d5005e012c054404387921c4c02480430f0a1904171838f0c560204901404384f2002401c8049055e00b43cb8045085a1c4c7a8839d0086032c026958f10c62254412404d885a0e7402580cb00863d440268591112a2d1a024c0cb001200e402482af005a1e5c3138051a652012e06b8190809309e438994d5031a4ff48a84039805a09e4065803900921de402589131b6e01362c9915080971de43cb83ed07e646a40264019803259ea024c039005a1e5c02483ed23520efc1f9804c809300e406582790e2634ac353935b22a100e6065802d04f200e402483c905c62eb40ff809680931c4c065805113860b8c016877900722ee413c835d005e23dc024821300950146171802d0ef2032c01c8bb904f21c4c9948019005e01141f380491d5a012e6f2890b02fe3512024c7132b1e07fa022c3f71eee1644b94403997721e5c82e83ed2352054c1df83f30d520e2401c86d903aa2f84017402da6521c4c85280450012011c0168005055e051a016c02d23fd00e68c980ba806b0654036402b879603d2013c3b70a1d007600e809a80371b8c30e40198e26270a004c009019618ac4f084a7036a2b4c0c8802f0af229040018845265228dc1cc94ef013e02e2004c009007a0064b538c1906e2073499489571f3a2b4c0da8acf0dc21bec00d876d11c61ecc068800b1945006e33e8677167a31fc5c14019807a5a9c02881cd26522b4c0da80cb005e53bc068400983220024008c1cd0079002600883c300122b3c389958f036a2aa401e8a9b265215bc0814011955200bc00880cb036a15cc01e932915a6022c05c40119552032c0da8573007a4ca41718c7f1ec62b4c5c68ac7072201e2007c16700b9002e1cc802e80131e4402f400785960b34006800707c600b41f585530d6e1abc36380090b76020c2dd8127010e063a004c007005a0b3400686c709a21abc35b82c5000200240a889c513e2032a004c2c5001a001c01685530d5e0b3436383eb0b761aec00083e302ca13ec94b905f19fa17b4004803d2e124cc2004c13502c9001e00680090002001c16582c500160fc47bb801303c6037ca6a815880170004006882c80130004006882d0002002400582c50172001c01782cb07e23ee4009806903d60e24a6f80f700b5002e3ca911080130b3c000800d007a0aac00480770f5201d426f835e8013002c00480070596000401e838929be0aac16280b9059a0e34035816b2a3202cc065400b9eee00f2004c001000e00f404e82cd267a0132003c2cb059a000400383f113c24d9c01e400782460006000832f066e267c003800909b6009c01594de801300240008007043607d2004c099001a0f7c004800107a2004c1eb8bb901923742004c3df07a2004c04c83d700120474064400987be00040058009177237f2005c3df0132000419982031772377a004c00901d60f7c291800b0132052c00383d107be0f5c8f5800f035616846ff400f8ffe200441993c906a63d6c6fc871b1c0646ec16593f680172ee4000400987be026400083331b0a0f4400982031b8e2ee46a54001800e086c04c83d107be004c0068ec70032090c15e82c904be098412a801b00920004398800902f201840078d7d1b9a09fc6e980350422002c0dd8c37065a0cd404a80cd022600446d784431fd61c742528db2802317a405381448017084401a80491d8e354404a80cd001636bc0088db308922d8a008c15d1815002e01a8e2b27da1f24005400f8002006c004817907be003400c82c9057a1cc4003825504c2097c165824301323b1c1e88013078601846be8dcd04fe00446a88203012a0334007804b1b6636bc10180350092110428489bd0f7a015a008c1bb05262f4a004c3df001a006416482bd00021cc400d800704c2097c165824301323b1c10d83d100260f0c6908061006a35f46e68d77011a02bc3e488490fba1fa46308dd100123aa40078ea1007204c4008804b1d3a11044ff84270406175461b8e7a8097012c25e8f048097044c13088988073140c8b084510bbe12e45ce40018036001c00c825f05960af4121800d07be0264763821b07a2004c1e180391afa00046908d77006a02340eb80af09321f243ee87e918c204cc6e8850300123aa400791611e0a53c42048b9c801f117406a4009842231740968ea08003012412f8243002615143fd87fd0fca203c3ed8c61001234346898fb1167e3d04000800f0932012c69381bb065a0cd404482111a7e273436e4089a0f2373c29a84a51a75012e281820303ce41e42ea841f087a10e469c4039800e0064015c261005500263fe90d10ff61f940578009167d006e003801904be090c00683df01323b1c7118d1901de006c0d087fd21a202bc9db808d1c220d946ad401b87be003471180070032097c68c80ef006a098416482bd0486026476383d100261cc403085231ab6023405787c921a220cc3fe81ab003606ec71382030071006e1ef800d000e006413082c9057a1cc40308dcd04aa2f4c00683df01323b1c71180070032097c68c80ef0486098416482bd0e6201846ad808d015e43443fe81ab0f9220cc291803507a2004c00d80398f7a10f4276834d06a60bc429b8dc502ba391a00dc2110406) (q (ReplayFast.packedGroup 6 0x3d4c02887a703225b440654051806e02e40178031001e006451e94ed158900fe6408ac4806f003c01b8019147a00bc01680311c0e2364880803f18fe2b3201fc00f003200bc6438ac4806f003c1de8031005e19c411c802d1c0e23447a988d911423f0c84d8037007e1e9c0c8968d108a07e201fc01900762b2401a9090806f003c01680311f8619c4088944c806300b40078019005e06940e48031039601cc0c481c513820ab4491808e806b15b400540319852003a016c00f00320e44016803f03d600d401881c100760644b4688e71fe63d8c0e480b901ee0dbc455402d8722003c79e80370ec606440078019005e00fc0f580cb0af2479c1db88e711c63fcc3d98051005a0722028c399009624f201fd329001d00de00793290ec6003c00c81eb006e07240c8802f18aa032c0de8579024a062201bc00f003207ac3b18191005e0e64025893d11a23d4c62a80cb085e28d201ac02f0732003c00c8035005e1ba400787a7032207e40288968806b4ca4067803a8063003c3d393290396003c0e48391005e06246e08601110222dc7b18c27017100b690081b8803f0abcae38a3c803b013c065801f055a16b4a6485af2652007435880cf055e02e41de8055064e2d2a00fc01f0b5a16a401a401f809e00c4256801f003200b428f8036803f16b400f402d819616b4a6485af005a2d2a018c04f0b5200c49b18f9d0db6005c01bcc99265215b47e1804700a600fa018c5ad005b0004002401d802e009400585830039005e00b800b005a07f200bc00b0b5e002c03680070062160c7ce83bb002e0ffa014c02b0ead0096018800b0196160c7ce8029006e0094016914116965ca400383fe806f16bc00540298016160cb53803d265241fc0e6837f03d6004a012c1850079005e06581292e52037a005c01700161d8c012800f0dee05a200bc1cd0ec60194005967b004a00a2005c763007a01947ce816100fa005c00580ca802f1e5c074400b80ee005c2dc800b06fe00f2005c05d00ee005c1d785b900fa3e7401e8385001644dc4448551006d002e04480771aa601f47ce8047111205dc0a3800b0101017603b801700fa3e74042800100ba0226994803c80bb1a9c6a985b92a3601741258047028d02161ea85ba80fb032c018856b00ef0194a0485bb00623e74032920300fa021444494b680bb345457a817d0302340a00bc01700b901360268fe30c9101a6015875480cb3e54027406393c2003a01ac5dd240e003a00bc017006a35540c08e1880bb017456f4061800e00c4049405f8ce2193c0584037808e00dc08a8a87148e2a42019c3a5006501764b88d4c809f00840074033873a003a014c88929fa2dba00fc0070009005e01a8183032e353a007c01f007a013c001802f003e005c1ca80cb005200f4007856d003e00bc0658003002e00cc0c88a410dd20b5402f8063147a028c46d805d054a1ed40ba85a6801f00bc0658003003e005c1ca8029007a00bc0658003003e005c019819114821ba416a805f147a003c2af4017807a005c019c5830a86022a00bc03d002e00cc00b81910106072c00182d5007a032c0d28579076a355c90581c911ce219c02f80b90ea6059c7ac81b9111246c40db40178322020c0e58003007a032c2c78591034a355c0e480170172017e1e08076802f069406581b9002e239c43381910ada0b543a991b102ce0392027c59100671c440304029817222b4019401f800600bc16a803d0196007c0cd80290dd2013c0c8905d1482520446c88db012a246c45087b50172017c032813d154241942d380a32c925db2032cf59162e059c02e8a3c809f00a4017803d26425a9c00183950196381c4688f531e9a011c0448017152100a601e802926423d340404029803e00bc001803d01960644014804f034900a60cd85910e22467c7f880b9010206e4b40857702ce1fda00fc01f007a160c2a1802900c9007e01e802f0006032c034804f034a164438880a5233e072c05c86e5003e19d4af58841107e22744488dad2d6a06f2027c191000600bc16a803d019615e433887cd0392013c2c78c551eb201cc0b38afd0ea602e458b8cb0809f032c3388003032215e43e681c90ba2239c45082d5010202340b38753017259240de804f031102367b9808080d300f40c88003005e0b5406586e9072a2904703891b11b202e4450809500d2163c0238a911ee600f42c780471522000c0b3805d147a5924566804f158901a601780cb000606445208095072a381c46b889111b2228444e891b0172193c374803d05aa157c0b3805d061245cc51e862d075e0af40618069033a00a40468719159a36b42948ad717721df204ac02f0006032c48d80b92b3600f2047c0b9055e0722046c2bd0d2a3d64153816e80cb256c2af40198d320062004c0650011022e0a4800881131a640aa408781560022041c0a10011020634c80be80f341a40044007800e002203bca01001101b64fd800880d7303c00440698d320782030d06f0011017e34c94ac80b31a646724057a9060022026cb050011012626e8008808b1e9400440438d12002201cc663001100c63d48008805b1384004402b8dc21ba453340198056006405c402b9ec61c4c7d38693077e0fac1f3802b21160a9ca8e87132b2205ac4dc807d0272056a00cc3bf003200b41f58389007212cc0b5816d0062) (ReplayFast.packedGroup 5 0x3603189e1005e4ca40008083000a032c2bc8c63001a2b0451994ef073202e4a268c7f0cee2af2006c0632652318c000808313c200ac00280cb0af21664006804b028e465c14088d1145a3d4c62a8022801b278401783bb0002020c0658007000a3dc4a778399038a234405c8e611ea6010c63f806d008202c40f9908b081a424433e816b00fe2a62002c00100ae0014000800d008a476a006c0051e9a2a843b1819100022b5c370800d1112157c2ae8a910c72191c31f807b0cb644c446c8861090a1034007852f2cc6032a007c04d2931003656b86e1000a1d8c0c88001000e15b4006819b00222a4400a804900664ca461980b5001d004603d96952261003600280cb15ae1b843b18f4d15420644000800d0c7211ac2ad8a9100f6196c898966311b214bc4308485081a13e427d86f701ce021c007400d8ac600140658ad70dc21d8c7a68aa1032200345488e4900f6196c898966311b214bc43096092931003600a9329041e003a002c03d155e032c001932915ae28f4370800d000a06442b9853321f2470a006c03d2652028c0008024800b002c01e801d20fd000e0418001805a00f40008191000607e4b4688e30f6600d4994800d000a012c7b881cd005d00360168035000600040c880cb03f215e40e585332daa0622002c00300020644b4688e30f6615c4016803d26523f0c4b58069236a0082001c02d007a00640d2864f155e00040c8800304b2073499480cb15ae07ac05185730a661792000cf9d005a00f400c8003006a32649948fc301960404008801307220004002800d04720ef400f86710eda238c3d98029257e01ca00fc02f005a00f400c9329034a2b5c01f8a3c801b00b401e93291f86006405c8021003e023a000c0cb005a00f49948003000200341718091006207fc02c8066806309e4006801307c60004016803d0032032c08080470006422c8a18263003a055a009c011005e00b401e801901964ca4001801303d600c403a838900de2f247a1805a806300b407d4011802200b63b18191005a00c40d28035039601cc62a81b901a6062201ac04f00060962018c01900c500b6018802d00c61d8c00c932915ae00540518a91008e3bd462a8acc80632114027402d8ec60644065857913c2003c0179329005a00c451c839900bd00c6338864f12d651341cc804a805b06442bc80b9004253bc025896a8043038451c4003805a00840e68002804300b41b88020805b003c994802d001e00647e18031006e02e433a805100a600ec02a803514710156007801900a600ec0288037017219d401680311f86038401ac0352899014e01b80b9005e00b40188e0711a2))) (q (ReplayFast.packedGroup 4 0x3c2007c0050006072c065800d034a3e740c885792416239c472889d1122003c0e0858f18aa06240de87190035003e7ce8503001a38bc002800d034a032c7ce81910af2000c0e5920b11ca2244027816b02da3e740c88005001a06940e6802f0dca40f42fa81f7016d0036000805680134ca40274005801a00f4002876b000200241c8800f03220eec030400f801a00f499480010106003c006819b001200f40e6800d000a171406585790b3200bc0158399009622548c7400f80120e44006803d1e7a00040048007000a032c1c8800d007a5b4403888e5112200040048011001e0114006803d068e0734017802b073228bc5d18a38801f00040038391001a00f41dd83fc801300140658015032215e4007865d001a00f400080030b8a004c0e6802f005600a4a7780092132236446b80390c5a19dc40e8891154e2b244928abd12422a2481e8ba304a64254301834b015a5a5a009c005001e00540c880cb0af2000400380cb001a00f400281cd1246004a00ac001001a005c01e4013817253bc017400f801a00f40008017001d00460068088801f003401e800f00064ca451c400f800a032c0c88579001a00f438d86fb0dc24ca444a804b145e1d6444388d10b4a3d4c3218027107628d2006c00d0ec60642004c0cb000a0004a7780090171) (q (ReplayFast.packedGroup 2 0xedc00180b90396001c11c91b500f231fc01781df037a062431b95ba8017003c005801d20fe013a007c011000a00340d2800303961bec065800f0372160433e877511ce219c0278001047201b403580c71cae06da008c1910006003400281a503961bec065800f0372160433e877511ce219c00480b92362) (ReplayFast.packedGroup 0 0x1000a00240e4800d034a032c027800b075e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37677 : (runProg 6 (evenMask 217) (s37677,get4 s37677 0) p37677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h64 h78 h79 h91 h96 h104 h106 h109 h110 h114
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s37677 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3472,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z976 4),Z4729,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u96 Z1658 96),(R Z6098 u64 64),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2677,(R Z7171 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z170 68),Z3749,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1143,(R (R Z4838 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1942,(R Z6386 u110 110),Z1942,Z1942⟩,⟨(R u53 Z2822 53),Z7431,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z3988 u14 14) u78 78),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1317,(R Z5024 u79 79),Z1317,Z1317⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),(R Z6710 u64 64),(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u57 Z3010 57),(R Z7686 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z714,Z4238,Z714,Z714⟩,⟨Z1479,Z5737,Z1479,Z1479⟩,⟨Z2421,Z6961,Z2421,Z2421⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3540,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4749 u14 14) u78 78) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,Z6158,Z1782,Z1782⟩,⟨(R Z2716 u114 114),Z7200,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u65 Z213 65),Z3799,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1176,(R (R Z4858 u14 14) u78 78),Z1176,Z1176⟩,⟨(R Z2001 u40 40),Z6474,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2881 u64 64),(R Z7482 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4029 u14 14) u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1372 91),Z5081,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2234,(R Z6792 u64 64),Z2234,Z2234⟩,⟨(R Z3074 u64 64),(R (R Z7765 u64 64) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4406,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1533,(R Z5855 u114 114),Z1533,Z1533⟩,⟨Z2467,Z7004,Z2467,Z2467⟩,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3594,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,(R (R Z4770 u14 14) u78 78),Z1070,Z1070⟩,⟨(R u4 Z1827 4),Z6234,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z7264 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨(R u96 Z1213 96),(R (R (R Z4891 u14 14) u78 78) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2023,Z6549,Z2023,Z2023⟩,⟨(R u57 Z2914 57),Z7522,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4048 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1391 91),Z5282,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2268 u42 42),Z6884,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3101,(R Z7848 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z859,Z4534,Z859,Z859⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5978,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7042,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1115,(R (R (R Z4793 u14 14) u78 78) u114 114),Z1115,Z1115⟩,⟨(R u53 Z1874 53),Z6310,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2781 117),Z7340,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z330,Z3881,Z330,Z330⟩,⟨(R u121 Z1271 121),(R Z4919 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2076 104),(R Z6614 u110 110),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2947 57),(R Z7596 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4134,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5409,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6927,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,(R (R Z3205 u110 110) u125 125)⟩,⟨⟨Z924,Z4670,Z924,Z924⟩,⟨(R u96 Z1642 96),Z6042,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2646,Z7107,Z2646,Z2646⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4733 u14 14) u78 78) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),Z6110,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,Z7179,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z174 68),Z3762,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1155,(R (R Z4844 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u104 Z1951 104),Z6406,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2836 117),Z7442,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z387,(R (R Z4005 u14 14) u78 78),Z387,Z387⟩,⟨Z1326,(R Z5028 u79 79),Z1326,Z1326⟩,⟨Z2198,Z6728,Z2198,Z2198⟩,⟨(R u121 Z3027 121),(R Z7696 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z718,Z4258,Z718,Z718⟩,⟨(R Z1495 u125 125),Z5752,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2432,Z6972,Z2432,Z2432⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R (R Z4754 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1791,Z6174,Z1791,Z1791⟩,⟨(R u53 Z2725 53),Z7229,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,Z3805,Z225,Z225⟩,⟨Z1180,(R (R Z4872 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u104 Z2005 104),(R Z6490 u64 64),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u104 Z2891 104),(R Z7488 u64 64),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4034 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1376 91),Z5114,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2238 u105 105),(R Z6828 u64 64),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3087,(R Z7790 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R Z783 u32 32),Z4478,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1541 96),(R Z5861 u114 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u104 Z2485 104),(R Z7008 u64 64),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R (R Z4777 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u4 Z1838 4),Z6262,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7287 u110 110),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,⟨(R u96 Z1222 96),(R (R Z4895 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u104 Z2059 104),Z6557,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z2922 57),(R Z7538 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4078 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1409,Z5303,Z1409,Z1409⟩,⟨(R u106 Z2272 106),Z6899,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z887,Z4546,Z887,Z887⟩,⟨(R u91 Z1592 91),Z5990,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7070,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3686,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1120,(R (R Z4797 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u117 Z1903 117),Z6330,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),Z7365,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z4950 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2080 104),(R Z6638 u110 110),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z2953 57),(R Z7632 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4166 u114 114),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u96 Z1432 96),Z5538,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u45 45),Z6934,(R (R (R Z2370 u14 14) u42 42) u45 45),(R (R (R Z2370 u14 14) u42 42) u45 45)⟩,(R (R Z3209 u110 110) u125 125)⟩,⟨⟨(R Z942 u27 27),(R Z4682 u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u96 Z1646 96),Z6054,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2658,Z7119,Z2658,Z2658⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4739 u14 14) u78 78) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1736 u42 42),Z6126,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2697,(R Z7187 u64 64),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z181 1),Z3778,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1161,(R (R Z4848 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u104 Z1963 104),Z6430,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2846 117),(R Z7452 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4013 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,(R Z5041 u79 79),Z1335,Z1335⟩,⟨Z2212,Z6741,Z2212,Z2212⟩,⟨(R u121 Z3037 121),(R Z7726 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z722,(R Z4291 u114 114),Z722,Z722⟩,⟨Z1500,(R Z5802 u114 114),Z1500,Z1500⟩,⟨(R u109 Z2439 109),(R Z6981 u64 64),(R u109 Z2439 109),(R u109 Z2439 109)⟩,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R (R Z4761 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1808,Z6198,Z1808,Z1808⟩,⟨(R u53 Z2735 53),(R Z7247 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3823,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1189,(R (R (R Z4883 u14 14) u78 78) u114 114),Z1189,Z1189⟩,⟨(R u104 Z2010 104),Z6502,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2897 104),Z7503,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4039 u14 14) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1381 91),Z5192,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2247,(R Z6838 u64 64),Z2247,Z2247⟩,⟨Z3093,(R Z7796 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4498,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1567,Z5868,Z1567,Z1567⟩,⟨Z2490,(R Z7027 u110 110),Z2490,Z2490⟩,Z3323⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3639,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R (R Z4781 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u68 Z1854 68),Z6282,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z7295,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z303,Z3873,Z303,Z303⟩,⟨Z1231,(R (R Z4899 u14 14) u78 78),Z1231,Z1231⟩,⟨(R u104 Z2064 104),(R Z6566 u64 64),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2930 121),(R Z7565 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4094 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1418 u27 27),Z5398,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2280 106),Z6905,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3177⟩,⟨⟨Z895,Z4602,Z895,Z895⟩,⟨(R u96 Z1634 96),Z6010,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2584,(R Z7081 u64 64),Z2584,Z2584⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3726,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R Z4817 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6346 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2808 53),Z7399,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z3976 u14 14) u78 78) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,(R Z4977 u79 79),Z1300,Z1300⟩,⟨(R u106 Z2176 106),Z6678,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2976 121),(R Z7642 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z706,Z4182,Z706,Z706⟩,⟨Z1447,(R Z5576 u114 114),Z1447,Z1447⟩,⟨Z2407,(R Z6942 u110 110),Z2407,Z2407⟩,(R Z3234 u64 64)⟩,⟨⟨(R u91 Z952 91),(R Z4692 u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u96 Z1650 96),Z6070,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2662,(R Z7133 u110 110),Z2662,Z2662⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z4745 u14 14) u78 78) u79 79) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1761 u114 114),Z6138,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2710,Z7193,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z206 65),Z3786,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1166,(R (R Z4854 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1977,Z6450,Z1977,Z1977⟩,⟨Z2859,Z7459,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4024 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R Z5048 u79 79),Z1339,Z1339⟩,⟨Z2222,(R Z6763 u64 64),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7747 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z729,Z4310,Z729,Z729⟩,⟨Z1518,Z5843,Z1518,Z1518⟩,⟨Z2454,(R Z6997 u110 110),Z2454,Z2454⟩,Z3302⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3587,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4765 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1816,(R Z6218 u110 110),Z1816,Z1816⟩,⟨(R u117 Z2740 117),Z7260,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z264,Z3829,Z264,Z264⟩,⟨(R Z1207 u32 32),(R (R Z4887 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2014,(R Z6530 u64 64),Z2014,Z2014⟩,⟨(R u104 Z2902 104),Z7513,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4043 u14 14) u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1387 91),Z5228,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2261,(R Z6868 u64 64),Z2261,Z2261⟩,⟨Z3097,(R Z7831 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z825 1),Z4518,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5962,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u104 Z2500 104),(R (R Z7033 u64 64) u110 110),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3645,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1107,(R (R Z4787 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6298,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2760 53),Z7304,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z317,Z3877,Z317,Z317⟩,⟨(R u57 Z1254 57),(R (R Z4903 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u104 Z2070 104),Z6594,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z2938 121),Z7576,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4118 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1422 91),(R Z5403 u114 114),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2293,Z6914,Z2293,Z2293⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z914 u114 114),Z4620,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u96 Z1638 96),(R Z6026 u64 64),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2634,Z7093,Z2634,Z2634⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3732,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R (R Z4822 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1924,Z6361,Z1924,Z1924⟩,⟨(R u53 Z2818 53),(R Z7410 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3984 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1307,(R Z5008 u79 79),Z1307,Z1307⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),(R Z6694 u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨Z2999,(R Z7666 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z710,Z4206,Z710,Z710⟩,⟨Z1471,(R Z5696 u114 114),Z1471,Z1471⟩,⟨Z2411,Z6947,Z2411,Z2411⟩,Z3247⟩,⟨⟨(R u91 Z961 91),Z4714,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u96 Z1654 96),Z6090,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2668,(R Z7151 u64 64),Z2668,Z2668⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z4730,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1659,(R Z6099 u64 64),Z1659,Z1659⟩,⟨Z2680,(R Z7172 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z171 68),Z3756,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R (R Z4840 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1944,Z6394,Z1944,Z1944⟩,⟨(R u117 Z2833 117),Z7432,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z3996 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1320,(R Z5025 u79 79),Z1320,Z1320⟩,⟨Z2189,Z6714,Z2189,Z2189⟩,⟨(R u57 Z3011 57),(R Z7687 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z715,Z4242,Z715,Z715⟩,⟨Z1481,Z5743,Z1481,Z1481⟩,⟨(R u109 Z2428 109),Z6969,(R u109 Z2428 109),(R u109 Z2428 109)⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4750 u14 14) u78 78) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,Z6162,Z1787,Z1787⟩,⟨Z2717,(R Z7201 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z214 65),Z3800,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1177,(R (R Z4869 u14 14) u78 78),Z1177,Z1177⟩,⟨(R Z2002 u40 40),(R Z6478 u110 110),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7483 u110 110),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4030 u14 14) u78 78),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1373 91),Z5085,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2235,Z6799,Z2235,Z2235⟩,⟨(R Z3075 u64 64),(R Z7767 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z780 u14 14),Z4410,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1535,(R Z5856 u114 114),Z1535,Z1535⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7005 u110 110),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3307⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3596,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R (R Z4772 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u4 Z1828 4),Z6238,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R Z7271 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3858,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1216 96),(R (R (R Z4892 u14 14) u78 78) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2029,Z6550,Z2029,Z2029⟩,⟨(R u57 Z2916 57),(R Z7527 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4054 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1392 91),Z5293,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2269 106),Z6888,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3102,(R (R Z7850 u64 64) u110 110),Z3102,Z3102⟩⟩,⟨⟨Z864,Z4538,Z864,Z864⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5982,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7044,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3680,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1116,(R (R Z4794 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u53 Z1877 53),Z6314,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2782 117),(R Z7342 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3882,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4938 u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u104 Z2077 104),Z6622,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z2948 57),(R Z7604 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4142,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1429 91),Z5412,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z6928 u110 110),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,(R Z3206 u125 125)⟩,⟨⟨(R Z938 u27 27),(R Z4674 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 Z1643 96),Z6046,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,Z7108,Z2647,Z2647⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3495,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4734 u14 14) u78 78) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1706 u105 105),Z6114,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2689,Z7183,Z2689,Z2689⟩⟩,⟨⟨Z175,Z3763,Z175,Z175⟩,⟨Z1156,(R (R Z4845 u14 14) u78 78),Z1156,Z1156⟩,⟨(R u104 Z1954 104),Z6409,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2843 117),(R Z7443 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4006 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5037 u79 79),Z1328,Z1328⟩,⟨Z2204,Z6729,Z2204,Z2204⟩,⟨(R u121 Z3028 121),(R Z7701 u110 110),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z719,Z4266,Z719,Z719⟩,⟨(R Z1496 u125 125),Z5798,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2433,Z6973,Z2433,Z2433⟩,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R (R Z4756 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1802,Z6182,Z1802,Z1802⟩,⟨(R u53 Z2726 53),Z7235,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z228,Z3806,Z228,Z228⟩,⟨Z1181,(R (R Z4873 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u104 Z2007 104),Z6493,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2892,(R Z7500 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z493,(R (R Z4035 u14 14) u78 78),Z493,Z493⟩,⟨(R u91 Z1377 91),Z5176,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2239 u105 105),Z6832,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3089,(R (R Z7793 u64 64) u110 110),Z3089,Z3089⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4486,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1544,(R Z5862 u114 114),Z1544,Z1544⟩,⟨Z2487,(R Z7015 u64 64),Z2487,Z2487⟩,Z3311⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3632,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R (R (R Z4778 u14 14) u78 78) u114 114),Z1090,Z1090⟩,⟨(R u68 Z1848 68),Z6266,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R (R Z7289 u64 64) u110 110),Z2753,Z2753⟩⟩,⟨⟨Z297,Z3862,Z297,Z297⟩,⟨(R u96 Z1223 96),(R (R Z4896 u14 14) u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u104 Z2060 104),Z6561,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u57 Z2927 57),Z7550,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4080 u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1410,Z5312,Z1410,Z1410⟩,⟨Z2273,(R Z6900 u64 64),Z2273,Z2273⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z888,Z4550,Z888,Z888⟩,⟨Z1594,Z5994,Z1594,Z1594⟩,⟨Z2576,Z7071,Z2576,Z2576⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3697,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1121,(R (R Z4798 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z6334 u110 110),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2789 117),Z7367,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R Z4968 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2081 104),Z6642,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2955 57),Z7633,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4170,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1433 96),Z5568,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2373 u14 14) u42 42) u45 45),Z6936,(R (R (R Z2373 u14 14) u42 42) u45 45),(R (R (R Z2373 u14 14) u42 42) u45 45)⟩,Z3211⟩,⟨⟨(R Z943 u27 27),(R Z4683 u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u96 Z1647 96),Z6058,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2659,(R Z7124 u110 110),Z2659,Z2659⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R (R (R Z4740 u14 14) u78 78) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1737 u42 42),Z6129,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2699,Z7190,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z182 1),Z3780,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1162,(R (R Z4850 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u104 Z1966 104),(R Z6434 u110 110),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2847 117),Z7456,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4014 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,(R (R Z5042 u79 79) u114 114),Z1336,Z1336⟩,⟨Z2214,(R Z6747 u64 64),Z2214,Z2214⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7729 u64 64) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z723,Z4298,Z723,Z723⟩,⟨Z1505,Z5813,Z1505,Z1505⟩,⟨(R u109 Z2441 109),(R Z6988 u110 110),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3298⟩⟩,⟨⟨⟨Z35,Z3583,Z35,Z35⟩,⟨(R u117 Z1058 117),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1813,Z6202,Z1813,Z1813⟩,⟨(R u53 Z2736 53),(R Z7253 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3826,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1192,(R (R Z4884 u14 14) u78 78),Z1192,Z1192⟩,⟨(R u104 Z2011 104),Z6514,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨Z2898,Z7510,Z2898,Z2898⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4040 u14 14) u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1384 91),(R Z5202 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2248,(R Z6847 u64 64),Z2248,Z2248⟩,⟨Z3094,(R Z7816 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z811,Z4502,Z811,Z811⟩,⟨Z1568,Z5872,Z1568,Z1568⟩,⟨(R u104 Z2497 104),(R Z7030 u64 64),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3641,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R (R Z4782 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6286,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2757 53),Z7298,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z304,Z3874,Z304,Z304⟩,⟨Z1235,(R (R Z4900 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u104 Z2066 104),(R Z6567 u64 64),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u121 Z2932 121),(R Z7566 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4098 u79 79) u114 114),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5399,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2281 106),Z6907,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3178⟩,⟨⟨Z901,Z4606,Z901,Z901⟩,⟨(R u96 Z1635 96),(R Z6014 u110 110),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2585,Z7083,Z2585,Z2585⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3727,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,(R (R Z4819 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u117 Z1913 117),Z6350,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),Z7400,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3978 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1302,(R Z5003 u79 79),Z1302,Z1302⟩,⟨(R u106 Z2177 106),Z6682,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7651 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z707,Z4186,Z707,Z707⟩,⟨Z1450,Z5583,Z1450,Z1450⟩,⟨Z2408,Z6943,Z2408,Z2408⟩,(R Z3235 u64 64)⟩,⟨⟨(R u91 Z954 91),Z4694,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u96 Z1651 96),Z6074,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2665,(R Z7136 u64 64),Z2665,Z2665⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4746 u14 14) u78 78) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,Z6142,Z1765,Z1765⟩,⟨(R Z2713 u114 114),Z7197,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,(R (R Z4855 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1988,Z6453,Z1988,Z1988⟩,⟨Z2866,(R Z7460 u64 64),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4026 u14 14) u78 78) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R Z5053 u79 79),Z1340,Z1340⟩,⟨Z2224,Z6781,Z2224,Z2224⟩,⟨Z3052,(R Z7753 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z758,Z4374,Z758,Z758⟩,⟨(R u96 Z1527 96),Z5849,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2455,Z6998,Z2455,Z2455⟩,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3589,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4766 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1817,Z6222,Z1817,Z1817⟩,⟨(R u117 Z2741 117),(R Z7261 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z270,Z3830,Z270,Z270⟩,⟨(R Z1208 u32 32),(R (R Z4888 u14 14) u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2018,Z6533,Z2018,Z2018⟩,⟨(R u104 Z2904 104),(R Z7518 u110 110),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z546,(R (R Z4044 u14 14) u78 78),Z546,Z546⟩,⟨(R u91 Z1388 91),Z5259,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2264 u42 42),(R Z6877 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3098,(R Z7832 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z840 65),Z4520,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5966,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R Z2503 u110 110),(R Z7035 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3647,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1108,(R (R Z4788 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6302,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2761 53),(R Z7306 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z323,Z3878,Z323,Z323⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4905 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u104 Z2071 104),(R Z6597 u64 64),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2943 121),(R Z7577 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4120 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1424 91),(R Z5404 u114 114),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u109 Z2336 109),(R Z6916 u64 64),(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z915 u114 114),(R Z4650 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u96 Z1639 96),Z6030,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2635,(R Z7094 u64 64),Z2635,Z2635⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3743,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,(R (R Z4823 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1929,Z6362,Z1929,Z1929⟩,⟨(R u53 Z2819 53),(R Z7422 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z3985 u14 14) u78 78),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1310,(R Z5009 u79 79),Z1310,Z1310⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R Z6698 u64 64) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R u57 Z3000 57),(R Z7672 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z711,(R Z4230 u114 114),Z711,Z711⟩,⟨Z1472,Z5718,Z1472,Z1472⟩,⟨Z2418,(R Z6955 u110 110),Z2418,Z2418⟩,Z3254⟩,⟨⟨Z966,Z4718,Z966,Z966⟩,⟨(R u96 Z1655 96),Z6093,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2670,Z7156,Z2670,Z2670⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z4731,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1663 1),Z6102,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2681,Z7173,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z172 68),Z3758,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R (R Z4842 u14 14) u78 78),Z1151,Z1151⟩,⟨(R Z1945 u40 40),(R Z6398 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2834 117),(R Z7433 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4003 u14 14) u78 78),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1322,(R Z5026 u79 79),Z1322,Z1322⟩,⟨Z2194,Z6716,Z2194,Z2194⟩,⟨(R u57 Z3013 57),Z7688,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z716,Z4246,Z716,Z716⟩,⟨Z1485,Z5746,Z1485,Z1485⟩,⟨(R u109 Z2429 109),(R Z6970 u64 64),(R u109 Z2429 109),(R u109 Z2429 109)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R (R Z4751 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1788,(R Z6166 u64 64),Z1788,Z1788⟩,⟨(R Z2718 u114 114),(R Z7214 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u65 Z218 65),Z3801,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1178,Z1178⟩,⟨Z2003,Z6482,Z2003,Z2003⟩,⟨(R (R Z2884 u40 40) u64 64),(R (R Z7485 u64 64) u110 110),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4031 u14 14) u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1374 91),Z5087,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2236 u105 105),(R Z6805 u64 64),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3084,(R Z7768 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4418,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u96 Z1537 96),(R Z5858 u114 114),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2477 u64 64),Z7006,(R Z2477 u64 64),(R Z2477 u64 64)⟩,(R u96 Z3308 96)⟩⟩,⟨⟨⟨Z88,Z3606,Z88,Z88⟩,⟨Z1081,(R (R Z4773 u14 14) u78 78),Z1081,Z1081⟩,⟨(R u4 Z1833 4),Z6242,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R Z7277 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3859,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1217 96),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u104 Z2057 104),(R Z6553 u110 110),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2918 57),(R Z7530 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4066 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1393 91),Z5294,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2270 106),Z6889,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3103,(R (R Z7851 u64 64) u110 110),Z3103,Z3103⟩⟩,⟨⟨Z882,Z4540,Z882,Z882⟩,⟨(R u96 Z1588 96),Z5986,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7052 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3683,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,(R (R Z4795 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u53 Z1881 53),Z6318,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2783 117),(R Z7352 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3883,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4945 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u104 Z2078 104),(R Z6626 u64 64),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z2950 57),(R Z7626 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z595,Z4146,Z595,Z595⟩,⟨(R u91 Z1430 91),Z5417,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6929,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,(R (R Z3207 u110 110) u125 125)⟩,⟨⟨Z940,(R Z4676 u114 114),Z940,Z940⟩,⟨(R u96 Z1644 96),Z6050,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,Z7109,Z2648,Z2648⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3496,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4735 u14 14) u78 78) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨Z2690,(R Z7184 u110 110),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z176 1),Z3775,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R (R Z4846 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1957,Z6418,Z1957,Z1957⟩,⟨(R u117 Z2844 117),(R Z7449 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4007 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,(R Z5038 u79 79),Z1329,Z1329⟩,⟨Z2207,(R Z6730 u64 64),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7704 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z720,Z4270,Z720,Z720⟩,⟨(R Z1498 u125 125),Z5800,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2435,Z6979,Z2435,Z2435⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z4757 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1803,Z6190,Z1803,Z1803⟩,⟨(R u53 Z2729 53),(R Z7237 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z244,Z3808,Z244,Z244⟩,⟨Z1182,(R (R Z4874 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u104 Z2008 104),Z6494,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u104 Z2893 104),Z7501,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4036 u14 14) u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1378 91),Z5177,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2241 u105 105),(R Z6835 u110 110),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3090,Z7794,Z3090,Z3090⟩⟩,⟨⟨(R u96 Z803 96),(R Z4490 u114 114),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1551 u78 78),Z5866,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u104 Z2488 104),Z7020,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3317⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3633,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R (R Z4779 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6274,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2754 53),(R Z7291 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z301,Z3866,Z301,Z301⟩,⟨(R u96 Z1226 96),(R (R Z4897 u14 14) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u104 Z2061 104),Z6562,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2928 57),(R Z7560 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4086 u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5333,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2274,Z6901,Z2274,Z2274⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z890,Z4552,Z890,Z890⟩,⟨(R u91 Z1597 91),Z5998,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,Z7072,Z2581,Z2581⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R (R Z4814 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u117 Z1907 117),Z6338,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,(R Z7369 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3973 u14 14) u78 78) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,(R Z4972 u79 79),Z1288,Z1288⟩,⟨(R u104 Z2082 104),Z6646,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u121 Z2973 121),Z7634,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u109 Z645 109),Z4174,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1438 96),Z5570,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2401,Z6937,Z2401,Z2401⟩,(R Z3232 u64 64)⟩,⟨⟨(R u91 Z945 91),(R Z4686 u114 114),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u96 Z1648 96),Z6061,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2660,(R Z7127 u64 64),Z2660,Z2660⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4742 u14 14) u78 78) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z1743 106),Z6130,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2701,Z7191,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z186 1),Z3783,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,(R (R Z4852 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1969,Z6442,Z1969,Z1969⟩,⟨(R u117 Z2848 117),(R Z7457 u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4015 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R (R Z5044 u79 79) u114 114),Z1337,Z1337⟩,⟨Z2220,Z6749,Z2220,Z2220⟩,⟨(R u121 Z3039 121),(R Z7731 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z724,Z4302,Z724,Z724⟩,⟨Z1507,(R Z5838 u114 114),Z1507,Z1507⟩,⟨Z2444,Z6990,Z2444,Z2444⟩,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3585,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4763 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1814,Z6206,Z1814,Z1814⟩,⟨(R u117 Z2737 117),Z7254,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3827,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1195,(R (R Z4885 u14 14) u78 78),Z1195,Z1195⟩,⟨(R u104 Z2012 104),(R Z6518 u110 110),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u104 Z2899 104),(R Z7511 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4041 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1385 91),Z5205,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2250,(R Z6855 u64 64),Z2250,Z2250⟩,⟨Z3095,(R Z7826 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1569,Z5954,Z1569,Z1569⟩,⟨(R u104 Z2498 104),(R Z7031 u110 110),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3642,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R (R Z4783 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u68 Z1859 68),(R Z6290 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z7302,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z307,Z3875,Z307,Z307⟩,⟨(R u57 Z1242 57),(R (R Z4901 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2067 104),Z6570,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z2934 121),Z7567,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4106 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),Z5401,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2282 106),Z6908,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3179 u64 64)⟩,⟨⟨Z911,Z4610,Z911,Z911⟩,⟨(R u96 Z1636 96),Z6018,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2613,Z7086,Z2613,Z2613⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3729,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1127,Z1127⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6354,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2810 53),Z7401,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3980 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1303,(R Z5005 u79 79),Z1303,Z1303⟩,⟨(R u106 Z2178 106),(R Z6686 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2979 121),Z7657,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z708,Z4190,Z708,Z708⟩,⟨Z1469,Z5586,Z1469,Z1469⟩,⟨Z2409,Z6944,Z2409,Z2409⟩,Z3237⟩,⟨⟨Z956,Z4698,Z956,Z956⟩,⟨(R u96 Z1652 96),Z6082,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2666,(R Z7141 u110 110),Z2666,Z2666⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4747 u14 14) u78 78) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1768,Z6150,Z1768,Z1768⟩,⟨(R Z2714 u114 114),(R Z7198 u110 110),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,(R (R Z4856 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1995,Z6458,Z1995,Z1995⟩,⟨Z2872,(R Z7473 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z440,(R (R (R Z4027 u14 14) u78 78) u114 114),Z440,Z440⟩,⟨(R u91 Z1368 91),Z5071,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2225,Z6790,Z2225,Z2225⟩,⟨Z3072,(R Z7759 u110 110),Z3072,Z3072⟩⟩,⟨⟨Z765,Z4386,Z765,Z765⟩,⟨(R u96 Z1528 96),Z5852,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2458,Z6999,Z2458,Z2458⟩,Z3304⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4767 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1818,Z6226,Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z7262,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3837,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1210 96),(R (R (R Z4889 u14 14) u78 78) u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2020,Z6537,Z2020,Z2020⟩,⟨(R u104 Z2905 104),Z7520,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4046 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1389 91),Z5264,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2266 u42 42),(R Z6882 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3099,(R (R Z7845 u64 64) u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z843 65),Z4526,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1581 96),Z5970,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7036 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3649,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,(R (R Z4790 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u68 Z1864 68),Z6306,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),(R Z7319 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3879,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1268 121),(R Z4907 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2072 104),Z6602,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7586,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u68 Z587 68),Z4122,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5405 u114 114),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6917,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3183⟩,⟨⟨(R Z916 u114 114),Z4654,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u96 Z1640 96),Z6034,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2639,Z7098,Z2639,Z2639⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3745,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,(R (R Z4824 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1931,Z6366,Z1931,Z1931⟩,⟨(R u53 Z2820 53),Z7423,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3986 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1313,(R Z5022 u79 79),Z1313,Z1313⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z6702,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R u57 Z3001 57),(R Z7681 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z712,Z4234,Z712,Z712⟩,⟨Z1473,Z5721,Z1473,Z1473⟩,⟨Z2419,Z6957,Z2419,Z2419⟩,(R Z3258 u125 125)⟩,⟨⟨Z970,Z4720,Z970,Z970⟩,⟨(R u96 Z1656 96),Z6094,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2671,(R Z7166 u64 64),Z2671,Z2671⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),Z4732,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1689 65),Z6106,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,Z7176,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z173 68),Z3759,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1153,Z1153⟩,⟨(R Z1948 u40 40),Z6402,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2835 117),Z7434,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4004 u14 14) u78 78),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1325,(R Z5027 u79 79),Z1325,Z1325⟩,⟨Z2196,Z6719,Z2196,Z2196⟩,⟨(R u121 Z3026 121),(R Z7693 u110 110),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z717,Z4250,Z717,Z717⟩,⟨Z1487,Z5749,Z1487,Z1487⟩,⟨(R u109 Z2430 109),Z6971,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4752 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1789,Z6170,Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R Z7226 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3803,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1179,(R (R Z4871 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u104 Z2004 104),Z6486,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7487 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4032 u14 14) u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1375 91),Z5108,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2237 u105 105),(R Z6817 u64 64),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3086,(R Z7787 u110 110),Z3086,Z3086⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4470,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u96 Z1539 96),(R Z5860 u114 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2478 u40 40) u64 64),Z7007,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R (R Z4775 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u4 Z1834 4),Z6253,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R Z7286 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z281,Z3860,Z281,Z281⟩,⟨(R u96 Z1219 96),(R (R Z4894 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u104 Z2058 104),(R Z6554 u110 110),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2920 57),(R Z7535 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4074 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,Z5296,Z1394,Z1394⟩,⟨(R u106 Z2271 106),Z6892,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3104,(R Z7852 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z885,Z4542,Z885,Z885⟩,⟨(R u91 Z1590 91),Z5989,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7068,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3684,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,(R (R Z4796 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u117 Z1900 117),Z6322,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),(R Z7361 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4946 u79 79) u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u104 Z2079 104),Z6634,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2951 57),(R (R Z7629 u64 64) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,⟨(R u96 Z1431 96),Z5535,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2362,(R Z6931 u64 64),Z2362,Z2362⟩,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R Z941 u27 27),(R Z4678 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u96 Z1645 96),Z6053,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2649,(R Z7117 u64 64),Z2649,Z2649⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4737 u14 14) u78 78) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1734 u42 42),Z6122,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2691,Z7185,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z180 1),Z3776,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,(R (R Z4847 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u104 Z1962 104),Z6422,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2845 117),Z7450,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4008 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R Z5040 u79 79),Z1331,Z1331⟩,⟨Z2209,Z6734,Z2209,Z2209⟩,⟨(R u121 Z3036 121),(R Z7723 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z721,(R Z4290 u114 114),Z721,Z721⟩,⟨(R Z1499 u125 125),Z5801,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2438 109),Z6980,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),(R (R Z4759 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1805,Z6193,Z1805,Z1805⟩,⟨(R u53 Z2732 53),(R Z7244 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3809,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1186,(R (R Z4875 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u104 Z2009 104),Z6498,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2895 104),Z7502,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z515,(R (R Z4038 u14 14) u78 78),Z515,Z515⟩,⟨(R u91 Z1379 91),(R Z5182 u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2242,Z6837,Z2242,Z2242⟩,⟨Z3092,(R Z7795 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u96 Z804 96),Z4494,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1553,Z5867,Z1553,Z1553⟩,⟨(R u104 Z2489 104),(R Z7021 u64 64),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3637,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R (R Z4780 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u68 Z1853 68),(R Z6278 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),(R Z7292 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z302,Z3868,Z302,Z302⟩,⟨(R u96 Z1228 96),(R (R Z4898 u14 14) u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u104 Z2062 104),(R Z6565 u64 64),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z2929 57),(R (R Z7563 u64 64) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4088 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5339,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R u106 Z2279 106),Z6902,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3158⟩,⟨⟨Z891,(R Z4598 u114 114),Z891,Z891⟩,⟨(R u96 Z1633 96),Z6002,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2582,Z7080,Z2582,Z2582⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3725,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,(R (R Z4815 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u117 Z1909 117),Z6342,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2807 53),(R Z7396 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z3975 u14 14) u78 78) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,(R Z4975 u79 79),Z1299,Z1299⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z6650 u64 64),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7641,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4178,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1439 96),Z5571,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2406,Z6941,Z2406,Z2406⟩,(R Z3233 u64 64)⟩,⟨⟨(R u91 Z948 91),(R Z4690 u114 114),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u96 Z1649 96),Z6066,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2661,Z7128,Z2661,Z2661⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4744 u14 14) u78 78) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z1749 106),Z6134,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2709,Z7192,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z202 65),Z3784,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,(R (R (R Z4853 u14 14) u78 78) u114 114),Z1165,Z1165⟩,⟨(R Z1975 u110 110),(R Z6446 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2857,Z7458,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4016 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R Z5047 u79 79),Z1338,Z1338⟩,⟨Z2221,Z6761,Z2221,Z2221⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7740 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z725,Z4303,Z725,Z725⟩,⟨Z1509,(R Z5839 u114 114),Z1509,Z1509⟩,⟨(R Z2452 u79 79),(R Z6991 u64 64),(R Z2452 u79 79),(R Z2452 u79 79)⟩,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3586,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4764 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1815,Z6214,Z1815,Z1815⟩,⟨(R u117 Z2738 117),(R Z7256 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z257,Z3828,Z257,Z257⟩,⟨Z1198,(R (R Z4886 u14 14) u78 78),Z1198,Z1198⟩,⟨(R u104 Z2013 104),Z6526,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2901 104),Z7512,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4042 u14 14) u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1386 91),Z5207,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2259,Z6867,Z2259,Z2259⟩,⟨Z3096,(R (R Z7829 u64 64) u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z823 1),Z4510,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1573,Z5958,Z1573,Z1573⟩,⟨Z2499,(R Z7032 u110 110),Z2499,Z2499⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3644,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1105,(R (R Z4785 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u68 Z1860 68),Z6294,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R Z7303 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z310,Z3876,Z310,Z310⟩,⟨(R u57 Z1253 57),(R (R Z4902 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u104 Z2068 104),Z6582,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z2936 121),Z7568,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4108 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5402,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u106 Z2284 106),(R Z6913 u110 110),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z913 u114 114),Z4618,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u96 Z1637 96),Z6022,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2623,(R Z7091 u110 110),Z2623,Z2623⟩,Z3388⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3730,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,(R (R Z4821 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6358,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2817 53),Z7409,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z3982 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,(R (R Z5006 u79 79) u114 114),Z1305,Z1305⟩,⟨(R u106 Z2182 106),(R Z6690 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7659 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z709,Z4198,Z709,Z709⟩,⟨Z1470,Z5675,Z1470,Z1470⟩,⟨Z2410,(R Z6945 u64 64),Z2410,Z2410⟩,Z3243⟩,⟨⟨(R u91 Z958 91),Z4706,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u96 Z1653 96),(R Z6086 u110 110),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2667,(R Z7144 u64 64),Z2667,Z2667⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4748 u14 14) u78 78) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1773,(R Z6154 u110 110),Z1773,Z1773⟩,⟨(R Z2715 u114 114),Z7199,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3794,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1175,(R (R Z4857 u14 14) u78 78),Z1175,Z1175⟩,⟨(R Z1998 u40 40),Z6466,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7479 u110 110),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4028 u14 14) u78 78) u114 114),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1370 91),Z5072,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2233,Z6791,Z2233,Z2233⟩,⟨(R Z3073 u64 64),(R Z7762 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z767,(R Z4398 u114 114),Z767,Z767⟩,⟨(R u96 Z1530 96),(R Z5854 u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2461,(R Z7000 u64 64),Z2461,Z2461⟩,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4768 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1822 4),(R Z6230 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z7263,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3839,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1212,(R (R (R Z4890 u14 14) u78 78) u114 114),Z1212,Z1212⟩,⟨Z2021,Z6541,Z2021,Z2021⟩,⟨Z2907,(R Z7521 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4047 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1390 91),Z5267,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2267,(R Z6883 u64 64),Z2267,Z2267⟩,⟨Z3100,(R Z7847 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z845 65),(R Z4530 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1583 96),Z5974,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7038,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3651,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,(R (R Z4792 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1871,Z6309,Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z7334,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3880,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1270 121),(R Z4914 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2073 104),Z6610,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2946,(R Z7587 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),Z4126,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5408,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6923,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3197⟩,⟨⟨Z917,Z4658,Z917,Z917⟩,⟨(R u96 Z1641 96),Z6038,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2645,(R Z7106 u64 64),Z2645,Z2645⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3746,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R (R Z4825 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1933,Z6382,Z1933,Z1933⟩,⟨(R u53 Z2821 53),Z7425,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3987 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,(R (R Z5023 u79 79) u114 114),Z1316,Z1316⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6706 u64 64),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z3002 57),(R (R Z7684 u64 64) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z713,Z4236,Z713,Z713⟩,⟨Z1476,Z5734,Z1476,Z1476⟩,⟨Z2420,(R Z6958 u64 64),Z2420,Z2420⟩,(R Z3259 u125 125)⟩,⟨⟨(R u4 Z973 4),Z4722,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u96 Z1657 96),(R Z6097 u64 64),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2675,(R (R Z7169 u64 64) u110 110),Z2675,Z2675⟩,Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37677 ok37677)
