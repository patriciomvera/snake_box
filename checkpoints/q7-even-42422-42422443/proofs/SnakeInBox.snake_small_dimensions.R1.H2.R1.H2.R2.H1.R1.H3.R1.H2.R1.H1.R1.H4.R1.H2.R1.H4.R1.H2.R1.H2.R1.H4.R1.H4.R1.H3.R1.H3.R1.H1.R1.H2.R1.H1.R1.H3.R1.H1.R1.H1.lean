import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s19945 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 112162266251316) (lf 155659) (lf 155659)) (node (lf 12550840499) (lf 1130525564609478712) (lf 12550840499) (lf 12550840499)) (lf 9076798002144061472918) (lf 2056379)) (node (node (lf 10805715087) (lf 9371900848231422787630) (lf 10805715087) (lf 10805715087)) (node (lf 16980091053) (lf 6936804516513626652694) (lf 16980091053) (lf 16980091053)) (lf 6510288977) (lf 3375413)) (node (node (lf 1269787) (lf 8855446079352376918102) (lf 1269787) (lf 1269787)) (node (lf 7047094345) (lf 127558247841886) (lf 7047094345) (lf 7047094345)) (lf 1859755) (lf 3375481)) (node (node (lf 3959791659) (lf 1044959918186889238) (lf 3959791659) (lf 3959791659)) (lf 123709085573321) (lf 2056439) (lf 116560715481146))) (node (node (node (lf 1384593) (lf 131955220676686) (lf 1384593) (lf 1384593)) (node (lf 103916265447573) (lf 16845930564) (lf 103916265447573) (lf 103916265447573)) (lf 123709622493385) (lf 1148555360443678910)) (node (node (lf 10134659219) (lf 8265096207105371308084) (lf 10134659219) (lf 10134659219)) (node (lf 12819308721) (lf 8191291205416773091360) (lf 12819308721) (lf 12819308721)) (lf 7046996005) (lf 3547567)) (node (node (lf 2617548835) (lf 1022413881831981068) (lf 2617548835) (lf 2617548835)) (lf 13893214411) (lf 16980517101) (lf 3408255)) (node (node (lf 97318390292621) (lf 1022425977802244128) (lf 97318390292621) (lf 97318390292621)) (lf 8855446076609772716176) (lf 1024117) (lf 117661569302606))) (node (node (node (lf 13624270987) (lf 136354877866086) (lf 13624270987) (lf 13624270987)) (node (lf 1515577) (lf 16846094424) (lf 1515577) (lf 1515577)) (lf 794709) (lf 3211535)) (node (node (lf 117110136316053) (lf 9371954898024021098554) (lf 117110136316053) (lf 117110136316053)) (node (lf 8338874188302428700867) (lf 8560118003799113007142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7047274537) (lf 3473751)) (node (node (lf 6912548903) (lf 1022418280012775438) (lf 6912548903) (lf 6912548903)) (lf 1062962225558880396) (lf 7449731119) (lf 2064508)) (node (node (lf 97318524510375) (lf 1022435873675477028) (lf 97318524510375) (lf 97318524510375)) (lf 48933972254741) (lf 8523800679) (lf 138552827412566))) (node (node (node (lf 95667176464522) (lf 8855392013067104190508) (lf 95667176464522) (lf 95667176464522)) (node (lf 9224227824150620029082) (lf 6493974567954688507918) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8523604047) (lf 3178785)) (node (node (lf 3825410069) (lf 9150548944137946316878) (lf 3825410069) (lf 3825410069)) (node (lf 127008023060679) (lf 108864268189756) (lf 127008023060679) (lf 127008023060679)) (lf 9150666052579047833768) (lf 3359083)) (node (node (lf 7046766629) (lf 1022431474555158548) (lf 7046766629) (lf 7046766629)) (lf 8781587041621250719886) (lf 13577312605488510795824) (lf 113261375242286)) (node (node (lf 11879702701) (lf 16845684774) (lf 11879702701) (lf 11879702701)) (lf 48934106587159) (lf 13872496543863466033208) (lf 116559775957036)))) (node (node (node (node (lf 1335435) (lf 126455917625396) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 1022431477239513148) (lf 1482805) (lf 1482805)) (lf 66526963769429) (lf 139105000128700)) (node (node (lf 11879456909) (lf 9298194936729743179822) (lf 11879456909) (lf 11879456909)) (node (lf 4228341807) (lf 7674701301061115166742) (lf 4228341807) (lf 4228341807)) (lf 123710025179345) (lf 3408183)) (node (node (lf 12483518602) (lf 9372081014206750490710) (lf 12483518602) (lf 12483518602)) (lf 14564270279) (lf 9224444023323630321834) (lf 3473785)) (node (node (lf 12550774955) (lf 1022407285701640218) (lf 12550774955) (lf 12550774955)) (lf 123709085556937) (lf 2056419) (lf 131953878499386))) (node (node (node (lf 1646761) (lf 131955623329876) (lf 1646761) (lf 1646761)) (node (lf 9002857885867424759972) (lf 1130525565549002822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 136903762026649) (lf 3416479)) (node (node (lf 10403111059) (lf 8486511179185817124916) (lf 10403111059) (lf 10403111059)) (node (lf 12685090977) (lf 8560289137286418513952) (lf 12685090977) (lf 12685090977)) (lf 57731273252903) (lf 3162439)) (node (node (lf 8338730055520019054755) (lf 1022425976460066828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13893197963) (lf 16980484269) (lf 1409068)) (node (node (lf 103915728511117) (lf 1044959918857977888) (lf 103915728511117) (lf 103915728511117)) (lf 712787) (lf 7852433461) (lf 136353267253326))) (node (node (node (lf 1207006482650996746) (lf 7527055302971760164908) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11511308765289616048152) (lf 15571116136) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1024085) (lf 3195157)) (node (node (lf 1237015) (lf 9371900864724097204300) (lf 1237015) (lf 1237015)) (node (lf 11953868503918762827842) (lf 127554489745446) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 7584161865) (lf 3277145)) (node (node (lf 95668787273890) (lf 1022439170734014478) (lf 95668787273890) (lf 95668787273890)) (lf 44535523106831) (lf 16175194287) (lf 102266124582956)) (node (node (lf 105015240155279) (lf 16845668388) (lf 105015240155279) (lf 105015240155279)) (lf 134704738771141) (lf 974951) (lf 136354475212896))) (node (node (node (lf 1187857) (lf 9298167914032467279916) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 108861181181966) (lf 1548349) (lf 1548349)) (lf 140202833862863) (lf 3195173)) (node (node (lf 5973155865) (lf 9372081009808703979598) (lf 5973155865) (lf 5973155865)) (node (lf 1035945575462789314) (lf 8560172060188781084734) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 909355) (lf 3285391)) (node (node (lf 11342766245) (lf 15234924564) (lf 11342766245) (lf 11342766245)) (lf 1712209) (lf 8892402629997261095088) (lf 131953073193006)) (node (node (lf 11879686313) (lf 1022431476434206768) (lf 11879686313) (lf 11879686313)) (lf 47834326425623) (lf 136905775325369) (lf 136350985551916)))) (node (node (node (node (lf 1597603) (lf 113262180548666) (lf 1597603) (lf 1597603)) (node (lf 31339638464533) (lf 1022431477373730878) (lf 31339638464533) (lf 31339638464533)) (lf 103972048137830297449857048) (lf 1720444884563640414)) (node (node (lf 14027202705) (lf 8855274923874838855732) (lf 14027202705) (lf 14027202705)) (node (lf 12819325103) (lf 103364428267546) (lf 12819325103) (lf 12819325103)) (lf 123709958062288) (lf 3211577)) (node (node (lf 1297089471455625232) (lf 9372081023002843512934) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 15638012101) (lf 7584194637) (lf 3375485)) (node (node (lf 12550758539) (lf 1022420479841370138) (lf 12550758539) (lf 12550758539)) (lf 132505178579089) (lf 1859763) (lf 117661435084876))) (node (node (node (lf 1812045835) (lf 131955757547606) (lf 1812045835) (lf 1812045835)) (node (lf 9002857885867424645268) (lf 1022435876628267088) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8265118743802991411352) (lf 3260681)) (node (node (lf 14161240211) (lf 9298194940028278063156) (lf 14161240211) (lf 14161240211)) (node (lf 104466222612640) (lf 103365099356196) (lf 104466222612640) (lf 104466222612640)) (lf 128108608413863) (lf 3440975)) (node (node (lf 10773132750418941878306) (lf 1044959917515800588) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 5167947789) (lf 8523751535) (lf 1671244)) (node (node (lf 8707655931444491223180) (lf 1022413883442593828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14430134467) (lf 16980549845) (lf 126458065109076))) (node (node (node (lf 94567664820362) (lf 7527109346167288709164) (lf 94567664820362) (lf 94567664820362)) (node (lf 136901614280873) (lf 90169349013516) (lf 136901614280873) (lf 136901614280873)) (lf 8389304397) (lf 3326229)) (node (node (lf 14362542231) (lf 9371981929517390020684) (lf 14362542231) (lf 14362542231)) (node (lf 116561655931074) (lf 114361021104176) (lf 116561655931074) (lf 116561655931074)) (lf 136904835915977) (lf 3391845)) (node (node (lf 126455515504802) (lf 1022399588717477908) (lf 126455515504802) (lf 126455515504802)) (lf 114912858300559) (lf 17114718415) (lf 117659287601196)) (node (node (lf 8781505959783715651750) (lf 1022421580158320678) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 972894631594852500) (lf 16712130775) (lf 138553901154406))) (node (node (node (lf 5435957263) (lf 9372080991117006307372) (lf 5435957263) (lf 5435957263)) (node (lf 68723570810925) (lf 7969732111551181389844) (lf 68723570810925) (lf 68723570810925)) (lf 139653010940118) (lf 3309863)) (node (node (lf 14563877015) (lf 8855473099850629562452) (lf 14563877015) (lf 14563877015)) (node (lf 4899528773) (lf 114362497499206) (lf 4899528773) (lf 4899528773)) (lf 2056429) (lf 3457393)) (node (node (lf 11879653541) (lf 1022407285433204758) (lf 11879653541) (lf 11879653541)) (lf 101553310987325458780586000) (lf 958515) (lf 117659824472116)) (node (node (lf 132503030833297) (lf 15235153968) (lf 132503030833297) (lf 132503030833297)) (lf 122610110881943) (lf 1121531563521933528) (lf 116559910174766)))) (node (node (node (node (lf 598033) (lf 139650460008506) (lf 598033) (lf 598033)) (node (lf 93091568025196665124454420) (lf 1022425980218163268) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 119311441764505) (lf 14093884494345342271550)) (node (node (lf 1812111379) (lf 8855355988668131672116) (lf 1812111379) (lf 1812111379)) (node (lf 139650796044462) (lf 96767761055776) (lf 139650796044462) (lf 139650796044462)) (lf 123709555343520) (lf 3440955)) (node (node (lf 1297089471455625232) (lf 1022401787203895308) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 1663051) (lf 892973) (lf 3473789)) (node (node (lf 33538393350157) (lf 1044959918455324698) (lf 33538393350157) (lf 33538393350157)) (lf 8265082710607389065360) (lf 8389599349) (lf 136353133035596))) (node (node (node (lf 11476770955) (lf 131956428636256) (lf 11476770955) (lf 11476770955)) (node (lf 4228177943) (lf 16846028880) (lf 4228177943) (lf 4228177943)) (lf 9150593986187708924056) (lf 3244301)) (node (node (lf 1243039678253408274) (lf 8855355991966666555450) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 13356277955) (lf 122056797306916) (lf 13356277955) (lf 13356277955)) (lf 9076870067985174806694) (lf 3260753)) (node (node (lf 98967322140834) (lf 1022399588314824718) (lf 98967322140834) (lf 98967322140834)) (lf 1062963875027697860) (lf 7449927759) (lf 1835104)) (node (node (lf 1433647) (lf 1022421580024102948) (lf 1433647) (lf 1433647)) (lf 48933972369429) (lf 8523817079) (lf 123159664394326))) (node (node (node (lf 1171471) (lf 9298077842039919706156) (lf 1171471) (lf 1171471)) (node (lf 34638710399003) (lf 103363488743436) (lf 34638710399003) (lf 34638710399003)) (lf 8523620447) (lf 3277079)) (node (node (lf 2214797335) (lf 9372081008709192351820) (lf 2214797335) (lf 2214797335)) (node (lf 56630687948871) (lf 114361557975096) (lf 56630687948871) (lf 56630687948871)) (lf 1117024664621465800) (lf 3408231)) (node (node (lf 3825541159) (lf 1022408384810631188) (lf 3825541159) (lf 3825541159)) (lf 122609573945487) (lf 62129454063665) (lf 136350985551916)) (node (node (lf 1450033) (lf 1022435873809694758) (lf 1450033) (lf 1450033)) (lf 1098997070629994644) (lf 2039929) (lf 95669054717996))) (node (node (node (lf 3288604689) (lf 8264979110216524578862) (lf 3288604689) (lf 3288604689)) (node (lf 139100906021045) (lf 122055723565076) (lf 139100906021045) (lf 139100906021045)) (lf 1843297) (lf 3440943)) (node (node (lf 12416458905) (lf 9298239993616737894484) (lf 12416458905) (lf 12416458905)) (node (lf 5436416069) (lf 122059750096976) (lf 5436416069) (lf 5436416069)) (lf 2056431) (lf 3424627)) (node (node (lf 15637815465) (lf 1022431474689376278) (lf 15637815465) (lf 15637815465)) (lf 114912858317001) (lf 2056437) (lf 136351522422836)) (node (node (lf 1466419) (lf 1022425979412856888) (lf 1466419) (lf 1466419)) (lf 9076798002144061571270) (lf 1121531562716496056) (lf 136351119769646))))) (node (node (node (node (node (lf 548875) (lf 113261777895476) (lf 548875) (lf 548875)) (node (lf 12148170915) (lf 1044959920468590648) (lf 12148170915) (lf 12148170915)) (lf 9076798001593970114710) (lf 1711436585663037500)) (node (node (lf 11879456911) (lf 9298122879135705120814) (lf 11879456911) (lf 11879456911)) (node (lf 139100905971885) (lf 7674674279463350894614) (lf 139100905971885) (lf 139100905971885)) (lf 6510288929) (lf 3424565)) (node (node (lf 1270046982567772170) (lf 9298167937122211463254) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 7047159881) (lf 2056395) (lf 3408249)) (node (node (lf 3959808043) (lf 15234940950) (lf 3959808043) (lf 3959808043)) (lf 132506252353743) (lf 2023651) (lf 117660227125306))) (node (node (node (lf 1646737) (lf 136353267253326) (lf 1646737) (lf 1646737)) (node (lf 101716973625493) (lf 1022431477910601798) (lf 101716973625493) (lf 101716973625493)) (lf 136904298930389) (lf 1148555360443547838)) (node (node (lf 10403094675) (lf 8855392017465150701620) (lf 10403094675) (lf 10403094675)) (node (lf 12819308705) (lf 114359947362336) (lf 12819308705) (lf 12819308705)) (lf 1603345246266916932) (lf 3195205)) (node (node (lf 11208532131) (lf 1022418279878557708) (lf 11208532131) (lf 11208532131)) (lf 13758980291) (lf 16175177933) (lf 3441023)) (node (node (lf 103915728511141) (lf 1022431475360464928) (lf 103915728511141) (lf 103915728511141)) (lf 1728595) (lf 8389566517) (lf 123159127523406))) (node (node (node (lf 11476885643) (lf 138553901154406) (lf 11476885643) (lf 11476885643)) (node (lf 8120639541) (lf 1044959923018727518) (lf 8120639541) (lf 8120639541)) (lf 794701) (lf 3260687)) (node (node (lf 98966248267922) (lf 9372080998813587701818) (lf 98966248267922) (lf 98966248267922)) (node (lf 1613893) (lf 103365233573926) (lf 1613893) (lf 1613893)) (lf 66528037642343) (lf 3178841)) (node (node (lf 6912598055) (lf 1022425976594284558) (lf 6912598055) (lf 6912598055)) (lf 1062963875027648652) (lf 16175194343) (lf 2080894)) (node (node (lf 97318524510351) (lf 1022439172210409508) (lf 97318524510351) (lf 97318524510351)) (lf 5704818709) (lf 8523800663) (lf 139652339056726))) (node (node (node (lf 113259362508938) (lf 9298113870836938735660) (lf 113259362508938) (lf 113259362508938)) (node (lf 9224227824150619963546) (lf 7674566188674247294990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 69825364418639) (lf 3211553)) (node (node (lf 5972893717) (lf 9298122896727891165262) (lf 5972893717) (lf 5972893717)) (node (lf 127008023109831) (lf 114361826410556) (lf 127008023109831) (lf 127008023109831)) (lf 1117024664621220008) (lf 3391851)) (node (node (lf 3825606697) (lf 1022435872601735188) (lf 3825606697) (lf 3825606697)) (lf 8781650092566125297806) (lf 132506789224625) (lf 117659421818926)) (node (node (lf 132503030849709) (lf 1022418282294476848) (lf 132503030849709) (lf 132503030849709)) (lf 52232775721031) (lf 13872496542763149099064) (lf 123156845821996)))) (node (node (node (node (lf 1597579) (lf 131953475846196) (lf 1597579) (lf 1597579)) (node (lf 31339638579237) (lf 1022435875286089788) (lf 31339638579237) (lf 31339638579237)) (lf 103971162662587912732344344) (lf 139105000063164)) (node (node (lf 14026940557) (lf 9372080992216517935150) (lf 14026940557) (lf 14026940557)) (node (lf 8523341883) (lf 114359276273686) (lf 8523341883) (lf 8523341883)) (lf 123710025179297) (lf 3424567)) (node (node (lf 102264984453258) (lf 8855473106447699329120) (lf 102264984453258) (lf 102264984453258)) (lf 15638012103) (lf 1941613) (lf 3539321)) (node (node (lf 11611234443) (lf 1022408385213284378) (lf 11611234443) (lf 11611234443)) (lf 132505178579145) (lf 2056403) (lf 139650460008506))) (node (node (node (lf 109962438312080) (lf 136353669906516) (lf 109962438312080) (lf 109962438312080)) (node (lf 9002857885867424759956) (lf 1044959921408114758) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 136904298930377) (lf 3383707)) (node (node (lf 12013723795) (lf 9298167918430513791028) (lf 12013723795) (lf 12013723795)) (node (lf 12685025441) (lf 122056528871456) (lf 12685025441) (lf 12685025441)) (lf 13208400242012188368966) (lf 3260743)) (node (node (lf 1351717) (lf 1022431474018287628) (lf 1351717) (lf 1351717)) (lf 1679437) (lf 15906480301) (lf 1425454)) (node (node (lf 130304007577741) (lf 15235022880) (lf 130304007577741) (lf 130304007577741)) (lf 14430150867) (lf 16980582645) (lf 138552290541646))) (node (node (node (lf 1207006484530069517) (lf 7822203208151649861676) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416622761) (lf 5903597691702104670220) (lf 12416622761) (lf 12416622761)) (lf 1024077) (lf 3227925)) (node (node (lf 1252047977019793426) (lf 9298167931624653324364) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 117111747289283) (lf 8560118009296671146032) (lf 117111747289283) (lf 117111747289283)) (lf 7584161833) (lf 3473755)) (node (node (lf 1035923583082487970) (lf 1044959917650018318) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 52232238784527) (lf 17114718439) (lf 112161729380396)) (node (node (lf 131403519221903) (lf 1022413883576811558) (lf 131403519221903) (lf 131403519221903)) (lf 119311307415701) (lf 974935) (lf 138553498501216))) (node (node (node (lf 1140973581) (lf 9298194935630231552044) (lf 1140973581) (lf 1140973581)) (node (lf 33539064504365) (lf 114358739402766) (lf 33539064504365) (lf 33539064504365)) (lf 140202699579599) (lf 3227941)) (node (node (lf 10268893333) (lf 8855401042256591503444) (lf 10268893333) (lf 10268893333)) (node (lf 1035945575865450695) (lf 107764890763326) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1630363545496010794) (lf 3375473)) (node (node (lf 11879653543) (lf 16845537300) (lf 11879653543) (lf 11879653543)) (lf 62127843434573) (lf 1085498367919390896) (lf 102266661453876)) (node (node (lf 132503030833321) (lf 1022435874480783408) (lf 132503030833321) (lf 132503030833321)) (lf 52232641372183) (lf 136905641238745) (lf 138550008840236)))) (node (node (node (node (lf 106663500726410) (lf 123157785346106) (lf 106663500726410) (lf 106663500726410)) (node (lf 33538661720085) (lf 1022435875420307518) (lf 33538661720085) (lf 33538661720085)) (lf 123709622509781) (lf 1720444884563640382)) (node (node (lf 7674638256168252850316) (lf 9297996781644673400884) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325179) (lf 114359544709146) (lf 17114325179) (lf 17114325179)) (lf 123709958062240) (lf 3227961)) (node (node (lf 158336117121048) (lf 1022395190134030348) (lf 158336117121048) (lf 158336117121048)) (lf 14564335817) (lf 7584194605) (lf 3391869)) (node (node (lf 1417261) (lf 1022425977399590938) (lf 1417261) (lf 1417261)) (lf 132506252353737) (lf 1728691) (lf 123158993305676))) (node (node (node (lf 1812062219) (lf 138552827412566) (lf 1812062219) (lf 1812062219)) (node (lf 4228325415) (lf 1022439175163199568) (lf 4228325415) (lf 4228325415)) (lf 9150593986187843240088) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 9150666023434607001652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465954111648) (lf 104464611000356) (lf 104465954111648) (lf 104465954111648)) (lf 131407143297191) (lf 3178833)) (node (node (lf 99517413499043) (lf 15234859020) (lf 99517413499043) (lf 99517413499043)) (lf 114912724082829) (lf 7584211023) (lf 1687630)) (node (node (lf 8707709976289488486540) (lf 1022418281489170468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14430134419) (lf 16980549813) (lf 131955623329876))) (node (node (node (lf 112159850864778) (lf 7822257251347178405932) (lf 112159850864778) (lf 112159850864778)) (node (lf 16711622825) (lf 7231916387398939181068) (lf 16711622825) (lf 16711622825)) (lf 1826911) (lf 3162391)) (node (node (lf 14362534034) (lf 9150666036628746534988) (lf 14362534034) (lf 14362534034)) (node (lf 116561924366530) (lf 122057602613296) (lf 116561924366530) (lf 116561924366530)) (lf 136904835915945) (lf 3424613)) (node (node (lf 1384489) (lf 1022401787740766228) (lf 1384489) (lf 1384489)) (lf 122609573945543) (lf 17114718383) (lf 123156845821996)) (node (node (lf 8781442908838841073806) (lf 1022424878693253158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1098997070630109332) (lf 17114783975) (lf 136355548954736))) (node (node (node (lf 2214731789) (lf 7527082325669036064814) (lf 2214731789) (lf 2214731789)) (node (lf 12685107381) (lf 96766955749396) (lf 12685107381) (lf 12685107381)) (lf 139653010940110) (lf 3440941)) (node (node (lf 10805780629) (lf 9150621005030519259220) (lf 10805780629) (lf 10805780629)) (node (lf 5436416071) (lf 122059079008326) (lf 5436416071) (lf 5436416071)) (lf 1941707) (lf 3482023)) (node (node (lf 12416524453) (lf 1022408384944848918) (lf 12416524453) (lf 12416524453)) (lf 101553901283135817486237712) (lf 974899) (lf 123157382692916)) (node (node (lf 16174686377) (lf 16845766704) (lf 16174686377) (lf 16174686377)) (lf 119311441649815) (lf 1121531563521933496) (lf 123156980039726)))) (node (node (node (node (lf 598041) (lf 131955086458956) (lf 598041) (lf 598041)) (node (lf 101716973740181) (lf 1022431477776384068) (lf 101716973740181) (lf 101716973740181)) (lf 136904298930391) (lf 140204310257855)) (node (node (lf 3422724115) (lf 9371864822732938641460) (lf 3422724115) (lf 3422724115)) (node (lf 12819341497) (lf 101165807632416) (lf 12819341497) (lf 12819341497)) (lf 1892579) (lf 3473723)) (node (node (lf 15100813465) (lf 1022405085738827788) (lf 15100813465) (lf 15100813465)) (lf 5302231115) (lf 8389501005) (lf 3539325)) (node (node (lf 33538124849165) (lf 15234973722) (lf 33538124849165) (lf 33538124849165)) (lf 8855378520966094717072) (lf 991349) (lf 138552156323916))) (node (node (node (lf 13624254603) (lf 138553498501216) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544570687526) (lf 1022439175700070488) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 778267) (lf 3260685)) (node (node (lf 1243039680132481045) (lf 9371864826031473524794) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 14161584323) (lf 6789194543922755797030) (lf 14161584323) (lf 14161584323)) (lf 1908841) (lf 3293521)) (node (node (lf 98967590576290) (lf 1022401787338113038) (lf 98967590576290) (lf 98967590576290)) (lf 936861435992506508) (lf 7449927727) (lf 1884262)) (node (node (lf 26941189316623) (lf 1130507971080994852) (lf 26941189316623) (lf 26941189316623)) (lf 46734814781461) (lf 8121147495) (lf 126458199326806))) (node (node (node (lf 1215997189231337482) (lf 9371864818334892130348) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 11584834534455804051498) (lf 114358605185036) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 69825498701903) (lf 3293463)) (node (node (lf 3825410071) (lf 9298113889528636407886) (lf 3825410071) (lf 3825410071)) (node (lf 12027664488512367419458) (lf 118759604551736) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1117024664621465768) (lf 3424615)) (node (node (lf 7046766631) (lf 1022418280415428628) (lf 7046766631) (lf 7046766631)) (lf 122609439695047) (lf 13577312605488510992464) (lf 138550008840236)) (node (node (lf 62125695688749) (lf 1022439172344627238) (lf 62125695688749) (lf 62125695688749)) (lf 1761367) (lf 66527500640313) (lf 98967589650476))) (node (node (node (lf 5436088337) (lf 9297996778346138517550) (lf 5436088337) (lf 5436088337)) (node (lf 139100906021037) (lf 127553281785876) (lf 139100906021037) (lf 139100906021037)) (lf 6510338137) (lf 3457327)) (node (node (lf 14563942553) (lf 9372026969911710318676) (lf 14563942553) (lf 14563942553)) (node (lf 5973286981) (lf 127557308317776) (lf 5973286981) (lf 5973286981)) (lf 1958091) (lf 3473779)) (node (node (lf 15637881001) (lf 1022435872735952918) (lf 15637881001) (lf 15637881001)) (lf 123709085573325) (lf 2007267) (lf 138550545711156)) (node (node (lf 434227) (lf 1022431476971077688) (lf 434227) (lf 434227)) (lf 8191327264458147414166) (lf 1121530463204868280) (lf 138550143057966))))) (node (node (node (node (node (lf 286739) (lf 116560312827956) (lf 286739) (lf 286739)) (node (lf 12148170899) (lf 15235219512) (lf 12148170899) (lf 12148170899)) (lf 1777753) (lf 139105000128748)) (node (node (lf 14026940559) (lf 9298167915131978907694) (lf 14026940559) (lf 14026940559)) (node (lf 1135011022429913260) (lf 101165136543766) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 6510223393) (lf 3473717)) (node (node (lf 10403070090) (lf 9371954913417183887446) (lf 10403070090) (lf 10403070090)) (lf 13490512069) (lf 2056363) (lf 3424633)) (node (node (lf 11745468587) (lf 16845553686) (lf 11745468587) (lf 11745468587)) (lf 123709085573265) (lf 2023635) (lf 123157785346106))) (node (node (node (lf 1384601) (lf 138552290541646) (lf 1384601) (lf 1384601)) (node (lf 103915996881045) (lf 1022435875957178438) (lf 103915996881045) (lf 103915996881045)) (lf 123709622493337) (lf 1148555359906676926)) (node (node (lf 12013707411) (lf 9298113875234985246772) (lf 12013707411) (lf 12013707411)) (node (lf 12819243169) (lf 8191327234213792120864) (lf 12819243169) (lf 12819243169)) (lf 1603345246266916900) (lf 3227973)) (node (node (lf 11476983971) (lf 1022420478901846028) (lf 11476983971) (lf 11476983971)) (lf 13758980235) (lf 16175177901) (lf 3473791)) (node (node (lf 97318390243469) (lf 1022435873407041568) (lf 97318390243469) (lf 97318390243469)) (lf 5839167571) (lf 958549) (lf 126457662455886))) (node (node (node (lf 7453250302387237781643) (lf 138554572243056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120639529) (lf 15235530846) (lf 8120639529) (lf 8120639529)) (lf 1024097) (lf 3326223)) (node (node (lf 116558434312338) (lf 8265096220299510841420) (lf 116558434312338) (lf 116558434312338)) (node (lf 5704851525) (lf 7674701309857208188966) (lf 5704851525) (lf 5704851525)) (lf 66527500754985) (lf 3211609)) (node (node (lf 10847144907794660253730) (lf 1022431474152505358) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1695823) (lf 17114734831) (lf 95669054717996)) (node (node (lf 105015240155303) (lf 1044959919126413348) (lf 105015240155303) (lf 105015240155303)) (lf 119311307530437) (lf 1040503) (lf 126458870415456))) (node (node (node (lf 927837190414786698) (lf 9371900847131911159852) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9224218816401005428890) (lf 7674638246268285353998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123710025162959) (lf 3244321)) (node (node (lf 3825475609) (lf 9371909873022863589454) (lf 3825475609) (lf 3825475609)) (node (lf 963883583378350274) (lf 118759872987196) (lf 963883583378350274) (lf 963883583378350274)) (lf 909421) (lf 3441003)) (node (node (lf 7046832169) (lf 1022439171136667668) (lf 7046832169) (lf 7046832169)) (lf 8781650092566125265038) (lf 1085498367919587536) (lf 123156980039726)) (node (node (lf 16174686383) (lf 1022421580829409328) (lf 16174686383) (lf 16174686383)) (lf 52232775720983) (lf 136905775456473) (lf 126455380754476)))) (node (node (node (node (lf 1335443) (lf 138550545711156) (lf 1335443) (lf 1335443)) (node (lf 33538930286629) (lf 1044959920737026108) (lf 33538930286629) (lf 33538930286629)) (lf 103972048106303450790821912) (lf 1139548161054703804)) (node (node (lf 11879587985) (lf 7527109350565335220276) (lf 11879587985) (lf 11879587985)) (node (lf 69823216705583) (lf 122055857782806) (lf 69823216705583) (lf 69823216705583)) (lf 123710025113761) (lf 3473719)) (node (node (lf 1318945) (lf 9298194964217533874272) (lf 1318945) (lf 1318945)) (lf 14027399365) (lf 925805) (lf 3187075)) (node (node (lf 12550791339) (lf 1022413882771505178) (lf 12550791339) (lf 12550791339)) (lf 132506252353741) (lf 2056371) (lf 113263388508236))) (node (node (node (lf 1138699) (lf 123159664394326) (lf 1138699) (lf 1138699)) (node (lf 9002839869819446395028) (lf 15235334214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 136904298930329) (lf 3211529)) (node (node (lf 14161207443) (lf 8855473082258443518004) (lf 14161207443) (lf 14161207443)) (node (lf 12416589985) (lf 127554087092256) (lf 12416589985) (lf 12416589985)) (lf 13208400242012188368934) (lf 3342663)) (node (node (lf 3557105701) (lf 1022435872064864268) (lf 3557105701) (lf 3557105701)) (lf 5436448837) (lf 1957999) (lf 1474612)) (node (node (lf 6936768500368374268044) (lf 16845635616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14295916739) (lf 16712114389) (lf 117661971955796))) (node (node (node (lf 112709673787531) (lf 7527082324569524437036) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416622745) (lf 6493893502061884063756) (lf 12416622745) (lf 12416622745)) (lf 6510256205) (lf 3277077)) (node (node (lf 10201784466) (lf 8855473095452583051340) (lf 10201784466) (lf 10201784466)) (node (lf 117111747322053) (lf 103365904662576) (lf 117111747322053) (lf 117111747322053)) (lf 8121032777) (lf 3318163)) (node (node (lf 126455112851618) (lf 15234875406) (lf 126455112851618) (lf 126455112851618)) (lf 52232104501263) (lf 16040911055) (lf 113261241024556)) (node (node (lf 105015105872015) (lf 1022418281623388198) (lf 105015105872015) (lf 105015105872015)) (lf 134704738771093) (lf 17114800375) (lf 131956831289446))) (node (node (node (lf 2214731791) (lf 9372026947921477763116) (lf 2214731791) (lf 2214731791)) (node (lf 68723570860085) (lf 122055320911886) (lf 68723570860085) (lf 68723570860085)) (lf 1144037465621446862) (lf 3260709)) (node (node (lf 10805780631) (lf 9298122900026426048596) (lf 10805780631) (lf 10805780631)) (node (lf 1035945575865442498) (lf 122058542137406) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1958125) (lf 3408241)) (node (node (lf 12416524455) (lf 1022401787874983958) (lf 12416524455) (lf 12416524455)) (lf 62128917192783) (lf 1085498367650955440) (lf 112162266251316)) (node (node (lf 11879686289) (lf 1022439173015715888) (lf 11879686289) (lf 11879686289)) (lf 103367511432038939215151174) (lf 136905641238713) (lf 102266258800686)))) (node (node (node (node (lf 204817) (lf 131953878499386) (lf 204817) (lf 204817)) (node (lf 93091568025198314593337380) (lf 1044959920871243838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 119311441764553) (lf 1720444884563509310)) (node (node (lf 1204243) (lf 7822338320538517733428) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 127553684439066) (lf 17114325167) (lf 17114325167)) (lf 123709957996704) (lf 3359035)) (node (node (lf 158336117121040) (lf 1022398488668962828) (lf 158336117121040) (lf 158336117121040)) (lf 15638077641) (lf 1024109) (lf 3416479)) (node (node (lf 33538393350181) (lf 1022431474957811738) (lf 33538393350181) (lf 33538393350181)) (lf 132506252353681) (lf 9224480056518695862450) (lf 126457528238156))) (node (node (node (lf 9597722763) (lf 139652339056726) (lf 9597722763) (lf 9597722763)) (node (lf 4228325399) (lf 1044959922079203408) (lf 4228325399) (lf 4228325399)) (lf 9150562459341049888920) (lf 3178765)) (node (node (lf 1220629) (lf 9372080995515052818484) (lf 1220629) (lf 1220629)) (node (lf 103366442483872) (lf 107763145932836) (lf 103366442483872) (lf 103366442483872)) (lf 9076870068535266394310) (lf 3211601)) (node (node (lf 810742502202319010) (lf 16845471756) (lf 810742502202319010) (lf 810742502202319010)) (lf 114912724033677) (lf 7584210991) (lf 1736788)) (node (node (lf 8707709974640019669132) (lf 1022420480512458788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1744981) (lf 16443416757) (lf 138552693194836))) (node (node (node (lf 112161729912970) (lf 9297996777246626889772) (lf 112161729912970) (lf 112161729912970)) (node (lf 16711622809) (lf 7674638245168773726220) (lf 16711622809) (lf 16711622809)) (lf 6510338135) (lf 3211543)) (node (node (lf 1253401) (lf 9372026965513663807564) (lf 1253401) (lf 1253401)) (node (lf 116561924391109) (lf 7305757431078695960632) (lf 116561924391109) (lf 116561924391109)) (lf 136905372803273) (lf 3457381)) (node (node (lf 2751782949) (lf 1022405086275698708) (lf 2751782949) (lf 2751782949)) (lf 131405666967751) (lf 16040714415) (lf 126455380754476)) (node (node (lf 8781505959783715651726) (lf 1022425978204897318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 9002984002601856041108) (lf 17114783959) (lf 139654083887216))) (node (node (node (lf 3288473613) (lf 7822230230848925761582) (lf 3288473613) (lf 3288473613)) (node (lf 12685107373) (lf 7231979442191768993812) (lf 12685107373) (lf 12685107373)) (lf 1144037465621446862) (lf 3359023)) (node (node (lf 12416393365) (lf 9298194957620464107604) (lf 12416393365) (lf 12416393365)) (node (lf 5973286983) (lf 127556637229126) (lf 5973286983) (lf 5973286983)) (lf 1941675) (lf 3359091)) (node (node (lf 15637749925) (lf 1022418280549646358) (lf 15637749925) (lf 15637749925)) (lf 101553901350691461298454544) (lf 1666396741098422322) (lf 126455917625396)) (node (node (lf 16174686353) (lf 1022420481854636088) (lf 16174686353) (lf 16174686353)) (lf 122609976533143) (lf 1121531563521802424) (lf 126455514972206)))) (node (node (node (node (lf 1188989886728962064) (lf 138552156323916) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 103915996995733) (lf 1044959921273897028) (lf 103915996995733) (lf 103915996995733)) (lf 136903762043081) (lf 140203773386943)) (node (node (lf 5570207763) (lf 8486430114392524308532) (lf 5570207763) (lf 5570207763)) (node (lf 12819341489) (lf 103364830920736) (lf 12819341489) (lf 12819341489)) (lf 1859779) (lf 3522875)) (node (node (lf 15100813457) (lf 1022407284762116108) (lf 15100813457) (lf 15100813457)) (lf 630859) (lf 8389500973) (lf 3359103)) (node (node (lf 90673421238059478307651620) (lf 1022418281220735008) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8855446076609906966672) (lf 8121131093) (lf 139651667968076))) (node (node (node (lf 10403045515) (lf 139653010145376) (lf 10403045515) (lf 10403045515)) (node (lf 11437512784544570687510) (lf 1044959922616074328) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 679963) (lf 3326221)) (node (node (lf 117108257235091) (lf 8855392020763685584954) (lf 117108257235091) (lf 117108257235091)) (node (lf 13624729795) (lf 8560081975002093977638) (lf 13624729795) (lf 13624729795)) (lf 7584161895) (lf 3342673)) (node (node (lf 98967590600869) (lf 1022407284896333838) (lf 98967590600869) (lf 98967590600869)) (lf 8707800064226900869260) (lf 8523735119) (lf 1966192)) (node (node (lf 34637770711055) (lf 1022425978070679588) (lf 34637770711055) (lf 34637770711055)) (lf 5973385285) (lf 8121147479) (lf 131955757547606))) (node (node (node (lf 1216014781417381898) (lf 7896134299634698403884) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 11584834533905444192282) (lf 127552744914956) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6376054863) (lf 3326231)) (node (node (lf 5972893719) (lf 8265105228598277226574) (lf 5972893719) (lf 5972893719)) (node (lf 12027736546106405347394) (lf 122058139484216) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1080992019110232232) (lf 3457383)) (node (node (lf 3288670245) (lf 1022420479438716948) (lf 3288670245) (lf 3288670245)) (lf 8781650092566125297862) (lf 13577312605488510992432) (lf 139649520484396)) (node (node (lf 11215841098488869093392) (lf 1130525563401519142) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 52232775721043) (lf 13872496543863466164312) (lf 102266124582956))) (node (node (node (lf 5436219409) (lf 9298086850338686091310) (lf 5436219409) (lf 5436219409)) (node (lf 12685058221) (lf 8559982887014198624278) (lf 12685058221) (lf 12685058221)) (lf 6510338129) (lf 3211569)) (node (node (lf 14564139161) (lf 9372062998708729348180) (lf 14564139161) (lf 14564139161)) (node (lf 7047028805) (lf 122060286967896) (lf 7047028805) (lf 7047028805)) (lf 1958059) (lf 3539315)) (node (node (lf 8560118009301034123428) (lf 1022439171270885398) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 132505178595533) (lf 2007251) (lf 139650057355316)) (node (node (lf 3959857203) (lf 1022435875017654328) (lf 3959857203) (lf 3959857203)) (lf 9076798002144061571222) (lf 2072827) (lf 139649654702126))))) (node (node (node (node (node (lf 1204363) (lf 123157382692916) (lf 1204363) (lf 1204363)) (node (lf 837768498751226002) (lf 16845832248) (lf 837768498751226002) (lf 837768498751226002)) (lf 66526426882133) (lf 1139548161054703804)) (node (node (lf 10805715085) (lf 9371954891426951331886) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 103364159832086) (lf 1564735) (lf 1564735)) (lf 53332287299617) (lf 3522869)) (node (node (lf 12483518610) (lf 9298276023513268551766) (lf 12483518610) (lf 12483518610)) (lf 14027399367) (lf 1663147) (lf 3449251)) (node (node (lf 11611234467) (lf 1022405086678351898) (lf 11611234467) (lf 11611234467)) (lf 132505178595473) (lf 2023603) (lf 126456320278586))) (node (node (node (lf 1646745) (lf 139651802185806) (lf 1646745) (lf 1646745)) (node (lf 6936804533563976614036) (lf 1022439174492110918) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 136903762026697) (lf 9408965512754617893054)) (node (node (lf 14161191059) (lf 9371900851529957670964) (lf 14161191059) (lf 14161191059)) (node (lf 12685090993) (lf 118757993938976) (lf 12685090993) (lf 12685090993)) (lf 1603345246266621988) (lf 3342661)) (node (node (lf 12013854883) (lf 1022421578413490188) (lf 12013854883) (lf 12013854883)) (lf 13893198019) (lf 16980484301) (lf 3539327)) (node (node (lf 130304007577765) (lf 1022439171941974048) (lf 130304007577765) (lf 130304007577765)) (lf 696403) (lf 958517) (lf 131955220676686))) (node (node (node (lf 1206988890464952330) (lf 138555109113976) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8120639513) (lf 16846143582) (lf 8120639513) (lf 8120639513)) (lf 696397) (lf 3178773)) (node (node (lf 116560313385109) (lf 9298113888429124780108) (lf 116560313385109) (lf 116560313385109)) (node (lf 5704884293) (lf 122056931524646) (lf 5704884293) (lf 5704884293)) (lf 8121098345) (lf 3227993)) (node (node (lf 127005338443943) (lf 1022435872199081998) (lf 127005338443943) (lf 127005338443943)) (lf 52232238784583) (lf 16175194319) (lf 98967589650476)) (node (node (lf 97318524477583) (lf 15235055652) (lf 97318524477583) (lf 97318524477583)) (lf 119311307530389) (lf 7986798679) (lf 131956428636256))) (node (node (node (lf 113261375783055) (lf 8855401020266358947884) (lf 113261375783055) (lf 113261375783055)) (node (lf 9224227823600260169882) (lf 96766553096206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 140202833862871) (lf 3277089)) (node (node (lf 5972959257) (lf 9371954909019137376334) (lf 5972959257) (lf 5972959257)) (node (lf 1035941177416278210) (lf 7969876249829001691198) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 892971) (lf 3457387)) (node (node (lf 7046897705) (lf 1044959918052671508) (lf 7046897705) (lf 7046897705)) (lf 8781650092016033906830) (lf 1085498367919587504) (lf 126455514972206)) (node (node (lf 132503030849681) (lf 1022425978875985968) (lf 132503030849681) (lf 132503030849681)) (lf 48934106488855) (lf 136905775456441) (lf 131952938975276)))) (node (node (node (node (lf 1597587) (lf 112162668904506) (lf 1597587) (lf 1597587)) (node (lf 33538930286613) (lf 1022425979815510078) (lf 33538930286613) (lf 33538930286613)) (lf 103972048137830297584074776) (lf 2089087)) (node (node (lf 14027071633) (lf 7822257255745224917044) (lf 14027071633) (lf 14027071633)) (node (lf 8523341871) (lf 8560009910810986151962) (lf 8523341871) (lf 8523341871)) (lf 123709622460577) (lf 3522871)) (node (node (lf 158331889188880) (lf 9372081019704308629600) (lf 158331889188880) (lf 158331889188880)) (lf 14564270277) (lf 8389533805) (lf 3219847)) (node (node (lf 12550758563) (lf 1022418280818081818) (lf 12550758563) (lf 12550758563)) (lf 123709085556881) (lf 1859795) (lf 116561923440716))) (node (node (node (lf 1006739467) (lf 126458199326806) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 16845946950) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9150593986187843240136) (lf 3227913)) (node (node (lf 12013756563) (lf 9150620987438333214772) (lf 12013756563) (lf 12013756563)) (node (lf 104466222612656) (lf 96768029491236) (lf 104466222612656) (lf 104466222612656)) (lf 13208400242012120989734) (lf 3408207)) (node (node (lf 3557138469) (lf 1022439170599796748) (lf 3557138469) (lf 3557138469)) (lf 5436448781) (lf 7584211047) (lf 1523770)) (node (node (lf 8707709976289488486564) (lf 1022408385884373028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295916691) (lf 16712114357) (lf 123159530176596))) (node (node (node (lf 112711552835723) (lf 7822230229749414133804) (lf 112711552835723) (lf 112711552835723)) (node (lf 16711622837) (lf 6493974566855176880140) (lf 16711622837) (lf 16711622837)) (lf 8389402709) (lf 3293461)) (node (node (lf 117657945956498) (lf 9150621000632472748108) (lf 117657945956498) (lf 117657945956498)) (node (lf 112163609419970) (lf 7674728336952530599984) (lf 112163609419970) (lf 112163609419970)) (lf 136905372803303) (lf 3375461)) (node (node (lf 126455515512999) (lf 16845488142) (lf 126455515512999) (lf 126455515512999)) (lf 100949364644900102929465414) (lf 16040911023) (lf 116559775957036)) (node (node (lf 7010555477762724118670) (lf 1022420480646676518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1098997070630109380) (lf 16712130791) (lf 136354877866086))) (node (node (node (lf 3288473615) (lf 9372062976718496792620) (lf 3288473615) (lf 3288473615)) (node (lf 68723570860077) (lf 127552879132686) (lf 68723570860077) (lf 68723570860077)) (lf 123160269340878) (lf 3227943)) (node (node (lf 12416393367) (lf 9298167936022699835476) (lf 12416393367) (lf 12416393367)) (node (lf 1646665) (lf 127556503011396) (lf 1646665) (lf 1646665)) (lf 1941731) (lf 3441009)) (node (node (lf 15637749927) (lf 1022405086409916438) (lf 15637749927) (lf 15637749927)) (lf 62128917192781) (lf 1085497268139327664) (lf 116560312827956)) (node (node (lf 16174686381) (lf 1044959919931719728) (lf 16174686381) (lf 16174686381)) (lf 122610110881991) (lf 136904835801273) (lf 112161863598126)))) (node (node (node (node (lf 335889) (lf 138550948364346) (lf 335889) (lf 335889)) (node (lf 93091568025198314593337364) (lf 16845881406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 136903762043093) (lf 1720444884026638398)) (node (node (lf 1543675923) (lf 8265060178308352278580) (lf 1543675923) (lf 1543675923)) (node (lf 140200551866543) (lf 7674638256163890004000) (lf 140200551866543) (lf 140200551866543)) (lf 1013431976446263456) (lf 3391803)) (node (node (lf 1297089471455625232) (lf 1022399588180606988) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 15638143177) (lf 893005) (lf 3441021)) (node (node (lf 26941055082509) (lf 1022435873004388378) (lf 26941055082509) (lf 26941055082509)) (lf 8855446076609906966728) (lf 2007157) (lf 131955086458956))) (node (node (node (lf 10403029131) (lf 126458870415456) (lf 10403029131) (lf 10403029131)) (node (lf 3825524759) (lf 15235416144) (lf 3825524759) (lf 3825524759)) (lf 9150593986187843141784) (lf 3195149)) (node (node (lf 1243022086067363858) (lf 7822338323837052616762) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 4765294659) (lf 114360215797796) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266394278) (lf 3244369)) (node (node (lf 94569275629730) (lf 1022398488803180558) (lf 94569275629730) (lf 94569275629730)) (lf 130306155323533) (lf 8523735143) (lf 1753174)) (node (node (lf 8707709976289488437388) (lf 1130506871569350692) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 48933972369477) (lf 2023543) (lf 139652204838996))) (node (node (node (lf 112161729937549) (lf 7896125292435443646508) (lf 112161729937549) (lf 112161729937549)) (node (lf 1531963) (lf 96766418878476) (lf 1531963) (lf 1531963)) (lf 6510338127) (lf 3227927)) (node (node (lf 1677910037) (lf 9372062994310682837068) (lf 1677910037) (lf 1677910037)) (node (lf 1630279) (lf 7674701319752812838968) (lf 1630279) (lf 1630279)) (lf 136905372803241) (lf 3359079)) (node (node (lf 3288670247) (lf 1022407285298987028) (lf 3288670247) (lf 3288670247)) (lf 114912858267791) (lf 1974385) (lf 131952938975276)) (node (node (lf 8781505959783715618958) (lf 1022431475763118118) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1098995421161226388) (lf 16577781975) (lf 139654889193596))) (node (node (node (lf 5435957261) (lf 7527109347266800336942) (lf 5435957261) (lf 5435957261)) (node (lf 16980091067) (lf 114359142055956) (lf 16980091067) (lf 16980091067)) (lf 139652943757518) (lf 3408175)) (node (node (lf 14563877013) (lf 9150666041026793046100) (lf 14563877013) (lf 14563877013)) (node (lf 7047028807) (lf 8560289163674697580624) (lf 7047028807) (lf 7047028807)) (lf 1958115) (lf 3391859)) (node (node (lf 12416589993) (lf 1022425977131155478) (lf 12416589993) (lf 12416589993)) (lf 101553901350691461164236816) (lf 2023669) (lf 131953475846196)) (node (node (lf 8855234388183685070992) (lf 1022421581366280248) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 135804653068439) (lf 9187586568371679461560) (lf 131953073193006)))) (node (node (node (node (lf 1253521) (lf 123159127523406) (lf 1253521) (lf 1253521)) (node (lf 103916265447589) (lf 15235317828) (lf 103916265447589) (lf 103916265447589)) (lf 136903762043033) (lf 1148555360443678942)) (node (node (lf 1812127763) (lf 9298086853637220974644) (lf 1812127763) (lf 1812127763)) (node (lf 12819341473) (lf 7969930276531855818784) (lf 12819341473) (lf 12819341473)) (lf 1859747) (lf 3350935)) (node (node (lf 123156108083344) (lf 1022408384273760268) (lf 123156108083344) (lf 123156108083344)) (lf 647243) (lf 7315497005) (lf 3383707)) (node (node (lf 97318390292645) (lf 1022424878290599968) (lf 97318390292645) (lf 97318390292645)) (lf 8855446076609906933904) (lf 8121131061) (lf 116562057658446))) (node (node (node (lf 11476787339) (lf 131956831289446) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544167936022) (lf 15235481688) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 1558297153620230170) (lf 3162383)) (node (node (lf 117110136283283) (lf 9298167921729048674362) (lf 117110136283283) (lf 117110136283283)) (node (lf 14161600707) (lf 7674674288259443916838) (lf 14161600707) (lf 14161600707)) (lf 8121032807) (lf 3424599)) (node (node (lf 1368103) (lf 1022408384407977998) (lf 1368103) (lf 1368103)) (lf 1062963875027697804) (lf 8523735087) (lf 2031736)) (node (node (lf 91277957943850287122169894) (lf 1022431475628900388) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5973385237) (lf 991351) (lf 136353804124246))) (node (node (node (lf 113811198713999) (lf 9298086849239174463532) (lf 113811198713999) (lf 113811198713999)) (node (lf 9224227824150620029098) (lf 82472901722126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8523604055) (lf 3195163)) (node (node (lf 2214797333) (lf 8486466157483194499150) (lf 2214797333) (lf 2214797333)) (node (lf 12027736550504451858498) (lf 127555697705016) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1117020816129196200) (lf 3539303)) (node (node (lf 3825541157) (lf 1022425976996937748) (lf 3825541157) (lf 3825541157)) (lf 8191291231262545068174) (lf 111225344864161882050265136) (lf 112161863598126)) (node (node (lf 11216124826914660876304) (lf 1044959919260631078) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 48934106587207) (lf 13872496543863466164280) (lf 113261241024556))) (node (node (node (lf 9731956877) (lf 9298113871936450363438) (lf 9731956877) (lf 9731956877)) (node (lf 16980091061) (lf 7674593214670058078230) (lf 16980091061) (lf 16980091061)) (lf 6510338081) (lf 3309873)) (node (node (lf 7969822190145161576596) (lf 9372081013107238862932) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5973352521) (lf 127557845188696) (lf 5973352521) (lf 5973352521)) (lf 1859787) (lf 3252619)) (node (node (lf 3154485291) (lf 1130525562327777302) (lf 3154485291) (lf 3154485291)) (lf 114912858316945) (lf 2007219) (lf 112162668904506)) (node (node (lf 483379) (lf 1022439173552586808) (lf 483379) (lf 483379)) (lf 9076770979996205891734) (lf 2089211) (lf 102266661453876))))))
set_option maxRecDepth 524288 in
private def p19945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110c46341cd8b0215e42fa84f90a0a17fc43d886b0b16140c36e81cd03a60534008800d116a0b9c23986c101e203320e6c5810af217d443d85ff010a0734015841f01f603c42388885140225fc11b89dc8dbb16042bc85f50bfe215443d86dd11260214015841f01f6220c442c88508fe26b2442c5ff121e117c481488390fa0d64523487d810a019a31bcb510c6d1b7643d888b110a222422c85370b82186439286f30dba110443f84170852220c0158b99070e21f2449c14f13c2253c0dd89f28d83224c20186c0916b21ec1c3802b083e11c4458c2e906cd224e2ff858b0b0211cc1738403145220cc42182d9104921ee2168871872a00aa435c5810af217d450b8855850e215401580fb05652156143808f05651a5e27c81e70ad62eec34b82870a0a13e442a81d5010a2c9a42ac5ff0c022154461828f10f52156145828911151a5e5d285ef09f2079c2b584cf09ae12ec5dd824f04aa1a5c59384f90ad6141404581b30536285a34bc13d0bfe162c2c0802b072a0e1c42a82eb12221a5c064886b112622d446c88b090d721ac46c8870922317fc488889310e2118442f4893936e224a488c5ff116a118444f48558b16160448880c90d2e114c1fc86c08d2f09042ff860110aa224c4db88b51162170434b49b784d604bc4db829b1375224e3008893025e272234bc1ff030217fc11e86890d1e1c5435086970e4e096c13588b50a6e186242ac85510d621c42e281ff0a6e186411e87230d171c1c34549118bfe162c2c0891096b3169c37cc7070df215d2488c3ff0d822eda484c6ff0d8d23fe33088e98e1a18fa471c6ff0cc91b062ff86c111d2117448446c188be238a0f3cbbb03ce1b0246cc5c10a6e0ffc1fe845305ae18645b784aa8d8316042bc86c10be922fe5d1869a8d8309545d641e7974a158c26784d709762eec2ff850309f2101445f891111b2243c5ac845311fe105c214890908da00ac1d4808303ce0d8444582d70a761b0247fc8bf11b223fa360c5c707da1b0425548ff8bfe23fc220890e96b317fc28184f9148e115c22a88e912120d741b1841f01062ce246ccbbb174a135c2ff88bf0ac610b4211802b11fe02242ff8503067e111c46c48bf977622fc2168bac921b1c3c31b48bf974a133c5dd8bbd121a2eb420f890308be170429b8601117e07640f781e510d222140c0828d02862d625dec4591776291c2ff8471083e2eb25dcc0fb011b02340154ba59776160427c85790ace15942f98bb902ee2e925ddc58109f215e426a8565062617c25dcc5810af217c407e85f2976f11b45234631803a18c43644bb585fe039c243841106ee2ece36386ff0d6d07c60f8802a8cd71bfc3354bb1854e17ca5d7c0850055042607e802a820f0424003810691c711844714bad83ea07cc01543d983c615240ea43d187a215f41ec4bab857e0ae41e742978bfe154c14b4ba98bfe174c2a58620974f0a2c30a4b5d8bfa2d725c5cb8b0c411afe38386be8d5f14cc1b584eb0d5e0d3a5d2c09100551a76350869c8d1b1a345d1c6f30db92d7e1458b5e97431a543884b9f84ee18225cec5c10a6e18425cdc08300c52e6616c84aa972f0f3c5cac2cb0025181e290860697270c8419c4b1b862200aa304c6010c12182c2bf8b1a9723199c5c7c63100391a4e37f86928dc705d427046af8dc61c543574b8188262e025c6c5230ac92e2e2c3825e971314c43084b878a9215aa373c6e709d52e162a2861e9707175430f471385b22bca314c6290e252e061d583fc96ff10141e94b7d8046009c08f4b7b8a8a189230ac5c50c292de62988b778b8a1842219c5b107a510be2178027086510061d683af00250fee200858507f52dd629f85c5051e184a5b9c5c10a6e184a14bc2970c411b8624d849f029518ae31586e109d519de27581bf0dc61c5433b4b71864a0c8c0094b6f96ca1c8a5b6c49d093e004a5b5c5c308c618425b4c5270c152d9e58186ea8ceb144c5b1855d0cea1c7c3754b5b8a62184a38ecb5b0e3919e633c8b658e0e1b6a5b1c17f03b606fa582cb0509d52d8616c84ae8d831b7437986c096b318645ac81be96bf07fc12d425d830607fc12e4b5d8b6218125adc71f0e2119ee379867a96b319ec3798724966305242a78b308c631ba43184b5785720b9a118c169024604e2113c2270afe08c25aac1a900a12d4e3248b518e1e198a5a7c073021d029e05380a50b292d36100825e969716b42d780c6969312342b54b3b81ea00aa258c4b106162cea259c49b096614225a3c123026d2d1624e82ce86b70d6c15ec2bd05c92d0e182830706712d060b6802a967f028c0614b3d81ea030a59dc14d00220ba259cc30b00552cde556855915452cd624d85ff0ba61652599c05100a614ac0d746698e1e19a2598c169024605320e2c1c5165f05ac0a746a98e1a1aa2596c5ff0b9a2ca2595c38900552ca62a982950c412c9e129825500552c9618a802a9647139c2ba825b16431be438386988d2b1c7c34a439d961a184a1cbc39700460e7258fc601031209d41314b1d8a520a040d94b078b4e14645834b1b89ea097a58cc5fd0a5216c41408606962f08041174b15861e17c2589c5ab162317f43044b0f89ca180a586c72116171c5434b4b0983fa096a306c5fd0c192c1e09784a6960b1c543714b038e3e1c7226dc5b10c19136626c802909b5) (ReplayFast.packedGroup 6 0x187c27e89ac97cb173c25c4bdd85222f722d7c5cd0b5d22460ff88908b5f16bc12785f497c703ac066468d8b92050c462868d04752f862e486f88dfb150437e4bdf82fe18aa5eec18d17892e465c8810e97b700a40128438912307ec4484bd98a0e06ca5ebc0f101a12f560108025023d2f4e27684f50dd12f462bb857f0c42097e27e825e979f0eac1e94bcd85960f3a5e5c01f07412f260c48bc4978f0b8c1ae4bc584e626b25e1c5d30a96182a5e0c29116511c7638e8602977f0ae41724bbd8a96174c184831709692eee2a585d3097212d40b784e297730ffc00680cc976f05bc0a44bb5824e05225d2c0a70436030a5ccc2c90d3e00725c5c6f10bba2e1635c870096c7174420e8029004e008c2d683ab118e2ce41888b62970709041144b7b807a01825b5c5ab140e0c5c2fa4b698b5a109c2fa4b6387aa0ffc5aac0a101992d4607780cc91cf174447380ef019a0ecc00782e6969b04745934b4782f61372598c59b097e177a594c18d04bd2c8609786809613029c06147078a2e1c1a582c03d00c52b961bd832106b9154e2a98ab58b9a182a559c55313c1294614a8a478aa6187a520c5d50c4928e62a889e0945f149c0cc4a29811e047a510c2771621285e585888a940f16ac2f9471f82f2137238ac1ed03d200aa1fdc00f01990ece1fd83f907660332387c5ab03311c1e16384a28e0b05e427046bf8b9a1ac62a8860a87db1ac435f83ec8dff020c03346fd82fe1b9a1afc4fb06bd1bee15c82e88deb2c1436c46818b4e1a02357c31b0d5d19d60ed86748de701ec5da46f18b8e2e62374c5ff171502360bb808c8daf14d45b1425d85120972368c7150da118ce38f86328d731c7c36b466d8dd219b231dc6e90c75190e37486428d571ba435c46a58dd21aaa350c6ff0d4919be37f866e8c971bfc325468f8d421a3a343c6a10d0d1b9e37986e68d9b1bcc37846a78e0e1c12341c7070d051a7e34f86a68d7b1a7c35e46ad8d3e1ab233fc6cd0cfd19c636686708d471c3c351465f8e1e197a2bac6fd0ae91b9637d85748c671bd42ba44eb8dca13aa00ec633003918b6316801c916b17fc45a458d8bfe163246ec37d11b9232e29188ca839b17f40e643d9830a0f62500c5ff16f5181e2fe860693e717fc5c249e18bfe2e0a4eec169166127260448b5489b717f426d49bb8bfa2da24dbc53d16d526b63008b4c8c4f05a45a344b182de12c2312c5ff1651188e2ff86228c4317fc310461f8bfe1892305c5ff0c3d18162ff862684cf18041334129893e04a2160c49d058112e624d84b8896f126c25b44b5893612d212fc60104bd0986300826084c7180413142658c0209921d8c5fd0c1506662fe8604832306640ca8a5080830c8419f403f80c200fc0208508831f14040c8818f0b2a0ec41d98012930b2a74571848715c925ae28084ff008a2db21a8c08506a225aa4bfc57b0b0617c24b5c04100c5067628c812f0339253e22c883a926b16b421485f4922317442d684170be922c600583291161239e2e888e587f60ff415f82e68bf70eac1ea45f98bf215dc2fd469788561a5a46cc8d90f35238e07880ef0be923762a3832106c5236622387b49197151c1be856a918f16b421385f0918b14ec2e48143095919e633c81be8d031b3c34084a5042a12ec12085f29187168428a8602916b17342c6489385b2289a445c183161122262a383830ad52216103859490f7060c144825a8dab0854369c6d50de61a12339c6d30e0e19ca386c67b0d351b6e59085748d8f05544ef463f803a21ec025462f858e2ad22c6c5450c4116062e8841b0be115e62a481e50acd141636d87070d61140e57584a1156513e620b83f888db1bcc36a440f8e1a18fc02e43878a6e12aa1bac6ff0c5e00720e6c46d0af22eec5d284d709f20e1c2b581cd099e12ec2c685890a0a155c1ba85ef03ea00ac07880f70a0607bc0f2813d081e2cbc09445038b421454116822b025609a425286030da61c1c38b440f930a281c0a5823713c10dd651c85790b021b144d6807b0bb217d452082ff01ce121c1ba86b70dfe1b1c208840f076a0f6c28182e9001e0ae451083c112d6220e07a80c48a070f6c2ff850309f228bc1f383e3130a291c077802b01060d8423b46f781de00aa236c345070e13e42b58bbb0bfe16042bc81f5175a2c9c2fa841f085a11b2362cbb9011a17d2361c6c30ca71c343294697885a00aa046c0f901191a4638a86f70ae90e1e0e68ba517760e1c2c085790d222c9c2fa46578222238c32b46498d8a162e3878648870f2eec5d281cd0d22133c2ec80690116023c1ca8387072229044d689350b161a5a43dc90d0c59162e1da8a4101ce162c2bc8483079e2d5c51782f508221b1c37f88558cca046234bc2d514420ef4198848311891a46348808f072a0e1c1c88697082e21ec52389ad08fe215243dc5ff08e521ae22288548d2f17fc23646918bde158c26b887b0d2210a401546918bb21a5c16a8a0713e628840b1802b01aa03c407b898512d6025c1e180b90c921c3c3488249046e082410889e10462272242ac44b0892231234bc37d0d2d1b7604b80ca8d2f17fc015841f08db11b452385ff03cf079c22a845708b223920f3c1e711ce117448241e788be118446e41cd974a133c26b84bb177613e40f3856b0d2e0732360c6c11196111c47746c18882)) (q (ReplayFast.packedGroup 6 0x309e1c286968077037c6134039807200ec2844d0187e23402682c31105a104d60b481349a070d2402e42dd856e12a416e4d0181e2300a67fc73308c21d0a67ec07f00a133ee1d584029473021c01548d986be0c841ae8c330aaa26d2235c5990c050cde2358a3885070a0c19b486b85760b4a360c86b0d81072e46c844908961e3a0e1c1c30396142267cc3e70195192605c864908150e661cf83990a460d0267bc11116a602e2592c091164933d6019805a97fb14a42bd8bfc99e70f9c4c04cef894a287636886d8809701cc02549f5807a2db2107c20f136627d4109895a943701b44a248f392aa038c4d2489d89522272469c49b143623cc16388d3119f12f44674a1b898e12fc46682c711e10be650d8a1d05f228d2363ccef0d8e2712678c2131811258e07380df12c5307e03f89b5806a01824aec49f183d22ce07580a1018922be45988ae841f083c4ae820d12ad083e1078211136933be0b0815b135d286e18082fd143533b6039807b125533ae66e87c899d312fc3ca4ce799962662672c223198131f663e855c9397272c4f7815713bd272e0b2815b13950fbe18483ee99c719640654ce18ac62d1a66fcccb149133560dd894a8dbf143436f48f781b2037c4bd8caf12c523ce24d88f7097a23ca361c0cb0d86102a665cccb098e3352459c4bd116532be0758cae8c6f18dc0884cc1893e330266ec49b097e1f12485c4bf098e242a66dc98f131208444a94cd981b2032a66bc5830b1e126c24e83ff07fa0d4c1734cd5893612fc3e64cd38936127c0a64cd1890a120c5184ccf893e05d409c43c1943e0f0451f499f933e0f044d24b45893a0b446548b4487df126c24e83ef05d1333618682ce940727144b382111405332e24d87d3199312f43e74cc781ea031a662c49b0f6612f43d84cc38f8a12f43e3423184620742660c173027132fe2d384a1042932f65138a3b07ce25f265dc0a3197300dc5b64cb7804e009426e4cb5862a158c659c091073d32c629885b90c2518c6318840a83ab13b427a81d4995f02840614cad861210d2655c16d0299033e05080eb019d04d60918134995316c45174bb78112014225cc4b9176e12d262dc59b18b5329e2e6867c994b0224048833c90eb148c1c88087067d212e425812f10e910fe1d4843e994715b415685f899432c9c01584d70bf1327e2e28612993b05cc09e4c9b8a4209dc1d84c998a8a19f2600c3ab1801325e29083b0992b1c743084c9384ee181a2b7cbad0adb15bc276856c992314f43b04c8f8a460e342b24c8d8b9618ca5c5c53309862e2a645c0ef01a132261498bea85c70b8c2eb83f8990f0dd442a4c85898e1772641c20d094928862d58a208cfb0a4c31041dd98b21292023c07503ba011c486867c990331642ee4b858bba2e142554c7f8c2613a412d4c7d8d4e1bba63dc521033131e62a289e08dcb1b9c3724c7788d22f0a63ac4690d7d2c5616a8311162931ce0ba813c98e30c4416a4c6f83f618ca636c3cf07a216141d78b3d0be931ae2c283ad0be231a618882ce86df14c4288836f0ab5319e0c0825a98cb149c5fa474583021d1236fc5310b72131c36f4c638b622c4236fc6df0c252e4e0d781b503da014a5c1c37b172504ae392872308da1a9c25285df02562e0a630c5870451315662a87249107080458b88830451317e36886ec983330643914c5d898e129462c85de98b7131c2514c598da21c0a62bc4bd09453156366855c96cf168c1368602831f18040c746df96ce156a347c8c502861b7c347823e976b134c5da84b898a7135c0154c51872e0e84042836697cb17ac2f28594815b02b405585948d3f00d403f805100a6308403083210aaa1a7a1a1c4dd17ca138a19dc34309e60cea328c2f1056e02e432882c8989f12a40a24c4d80f61adc1b883451841312e0398c49812e311e316858b0171311627a8507067d1976356865c86cb0adc164435f86be0d92621c48715f931062708c3f804a10da61ec091074130ee00f84369873022c1cf4c3786160baa61ac5770b0a0f4a619c4ed09f60cfa34fc52b17e1194634f8650986303ec21b4c2f8bde1382207c033081d2f4e17b8374866f14a45e9433386660cdc28443c9878a0f242ca40af815e1652616c097017130ae0b4814898530f6c2184c27813202e2612c03700a5308e15c82d08c8300bc02e8049121a190213cc0b704f2032a610c03500fe018a586c613161a096a60fc171027130760b981369837112c3c94c198d4e177a60bc5b508020f52445c6db111530563198700952f01bc0368a96982700cc02e4c1180f601c45304c0f85fe28d2606ca2513b212a451e4b0f8b7616642ef87090e062e8c3148b0f09551bee18286fa98171a9c3914c09824204c20d2c1a5026d301e07b80c68a2f020403342798b161952131c5b304f2080430684f504c9098613082630b0e13f431044a78a2e129a602c63b0c99300e05480ce980316d42ca4bff8a522ff6140860c8a9b15342eb82e309692fee09785a709492fe6136888a97a716cc3064bd1852609dc5e88bd30c192fde2dd86f897eb16cc13f860c97e706140ea4bf1830a14225f7c12f042926b62e684230be1129e16384a6831f08040c789ac84bf188c30f858704bd2fb61bd8321178f15345e348e79222105c5b188e697d717343114be9806a004a5f3c29304e6) (q (ReplayFast.packedGroup 6 0xf843244db7987609fc3b74db584d2167414585bf03fe0e9c2ba4b8d8a8e2e322bcc5210af11c760c08db489d30e340e544e583fe0a2c272860309d21c72231c4630e65069e0d380fd092536d6298839c9b67148c5c341a78926353c24a419f833e069c2844daf830a14945c385791b6606ba2efcdaf0bbd0a6614c82ae9b6705d44384db1871a15b26d7c4bb10e215b26d6c38d092936ae15a82b103ca0a625f6c46517d90e1e26183868e3b139438e44e98e2213a434a8b5e8ceb130c0a186749b5309fc5f8c5b3162115562aa8bf098ff151c0e140d38b3a31fa055c0ab01a5369e29483b09b17131c6c54da58d0608526d1c4ed18660d04186839e9b4305dc59d470b803e07da0b4c28f02d11a1634287030e150ede1db8cb095d7050c34c868b047516ee1638aea822b130c2df8b650d4e16ec11985de8227044c00a8114971b0df45c6425d84ba22fc4624c81898e320462d4d9f828616ea6cec5b91711366e24d84d9149119ce28681db17f60676339819c970f07945c34b0d851a14fc0c18b0c841712fc598820b09490ede26385b90b3a1c94391846d0d4e0edc37c4d998d2a1b3a373c31f0dcd365e27e81b297bf0c745ef482d88be20b26cac2c70f25364e186835c8cef14ec0a1867682d314fc309414b82d2052a63fc4c718b60ef42ee494f8d32253a2bac5750df21a744a7c72318fd243e4a7890e903f20f4230881e9adb15246b64d91876a30b20e1c1c311950106291837d0081363e1be8321067936166c2834098df16fc6374d898a9612d25f8c52917fa2fc262cc30f05a92c5e2ea83f891ff173c25a46e78a821b9a1dbc5dd076e316a2aec52f0ab916ee29784c30b7612b2442c8ff02211c2e26185bb0bbd1a1e00780111109158658b8560880f167420346858b3a36222f1c59d0d0a085c1df83c318b2178a342c59d0d0a1a1c236870b18b60ef42f1410b806e042a62ec07b0cad15ce289812f098e317425285730da9363629984c70a1a0b1c1b58d8b98b6317e62f855a98fb14342638c7d1ad536262dd8b8a8253080c0944d878a96174c25b4c4d8aa236020c3c375189904a60c381289b0b13cc28381b49b030c846c04c5998b2316a6c1c37b00810ee61dc86328abb130c2ae4d8186f60d8a62ec50d18b935fe04480569afb13b427d83389af70c3c1684d798a6a15726bbc5cf096d35d600e86bd06e1101e2de84070bc1307635c86ea97170e9c34848838b3a2e2a131c5b317fe098c0828882962f18ac37548838402220c0518b17183a08aa441c201110604dc0128173018a08aa6b9c1ef191714942b54c618aee3182099cc8b01a203ac1154129826604a2595c38f165535c62638c19196119e60a186791ac13156298850d1962131c62a4d6f8b9a18826b6c1850a4a14226b5c5a7098e357a082c009001a04126b4c5350a7e23ea6b3c3b1162213b42bb86209acb14642d384c71abe31645fd4d63898e358a677c50d097a33bc6b04d63851e357c6058cb08e3b1c743094871872621c25fccb6717422fe26b0c4bd1189319e0fe826b18cd357e12185bf0bbd357606f8c8699ef13546294c6b81be33da5ccc2f117310f161e28c6a976b161c5da46af8a221aba1cec5c50739195e04f8656992b16e464a4d5b88fe343a625c0d918952f8e0508be298830c5c620468f8b921a3a33ac5350ce9354e0ff8d52993f14c464f4d4381c2350a019c07100650b7617e82dc99f3037467c4cf182aa33c247bc0e711ed356606f80b88c8301ac3204c4f82b6313a617c17b185d308e1888c229837111460d4b318b762cc26abc1751a9935561ac887c9a1303ec6844c17817e305a604c1551811316e2868c5a8de314e437841a582e2069254bc071152d304603e8c108dbb035c36e43878b820e1a6a5c07f1a9533f601a8cfc977f0c1461149dd8a4e136a278c305177d073627881cc8247048c4ee4b57860a2d5a1cec28b073a2d7a6a9c1810516096a69ec2051a791926071864893e717344f94189831209d414986e889cb13942738b0c821305dc0844d518116015a6a7c3130869353618884de9a9700d4610855500c1352606e8374960b02141ac8b049a8f03a41ba4d2b811234aa6a2c4fd0a0e0d9a6a1c2110175350627684fd035d2c960bc8b249a7f02440bc856303ed013602680129a7b080c0094c2b824630aa69dc5d50b19070e291832111ba070c041803e9a7316ac5174d378afa16142fa4d35893a126c2c7858307f234ce18382e6904f20d422e8826987714845ae41d7804630ea0e7c1d709fa073a30bc7270c2d133e26785f89a6309bc3c24d2f893a0b4262bc50d18ad34b60438d2b806e0142616cc2d088211143da4b8b8b8e101c5c54d298a4605e42b18b1b0671349e2878b66992b166464a418b83160112692c5850afa17c2616c7cb08921eba058c0d7185902be05880ae9a470cbc690c02f00d6012268fc0f7062600aa681c309005500ce0198d029a3b03645c841b7862e34620d6c1ad09ea06da60bc007001a305a68dc65d05bd346607d8a389a2f0c2c1744b5396a6043a68ac0310091343e06f8d0e8caf036432b80ca9a2705ec0154d1181fa2d02687c09719ed045e33181169a1b00d403f80529a17154430f4d098626123c21b4b4b96960312053c0a7018912be34886d9095d341e0618b4b9696029a5ccc2b71731) (ReplayFast.packedGroup 6 0x316e2338622821f037c0874baf86262eba235c51d08d5102620485e098ab105c2f84c2f94d60d345784a6d95f22bcc1a48a6c983315441908366982b0c24189835c948f0a542348a46920b0dec19d49038a562e0a480c9051206240428a85311b15302e13b8c62837f14ec0df45298a5209ec1d84bfb860e0ba25b0c5c716c117062e086188ef717243bd4bf18c061b9c38c4be18936137a386c26f1aa51b7e1458c9e837f0a2436f81430e1a06fa5d0c175026d2d8629c8b6085030a046d345b59742184a2d9c5b5089216ca266c2c5099a128a5e3c4bf0de12e2e2958d848b6b16d439a4a9197862a425c2c5bd05b214e45c24b878a0e0ce25c2c4bf17092dfe1c684988f3711343cd440988121ce25afc46d0e0d2cc628c86fc8b6716cc3a040d381a63672575c5b91b3a302c32746e783061b9a36dc1ff0db62d7a548c4d9160126b6048839a91af111c46b494f852a1632487c53d08c21842069c7250e4611b435380d291f316e460c8d9c91eb108c477c5ad0be9034e2dc80d291db15441ae48db86ba22fe18482e891570c5468941c18756105c1fe412582d604940e0814880b700bc02d48a5835234aa44fc30f0106042243fc32106fa0ce22b9c5230ae5129e2d284a690f7148c6c747078b4a1c1a434c51917f5219e18b8c2e90c716b44d6485f8a422fd2095c59b02551b5628c8bfb025e1b5242ec52909b5216636f88bf1b3d1dee0ff8aeb0dbd13ae5f084ea8ec7188c30f857709da1832307c1830e89178e2e98d8886470e3419f833b18660c8c6828c8e8ae70e342b544078a461594694856a857321642f181ff0b7e0ae4203824308a3111c3b64407874a167420342b98bc6183c15c8739089a1e4215cc5e30c1e0ae43e084510f210ae630788590bc61dc43bd885d048616743b182950c4a29446b3857708d20a0463d82b90ae620c23bdc26904d60ec429487508bc716742df81ff10be0e942f18243080f305420345e3889221643bd885f074a178c2ce85bf03fe26ec51782690aee189439586db0dbd217e224860f0f82178c4dd8a2f04d215dc31287638c1e16742df83a703fe1be434c86df0ec5217630780b50f85216642c83b51b52072a42cc44918ca1d023ebc0270fad215e1c685451ae520ce24d85430ad200e40f78bb68faf007c1cd460f8bc6183c34287b48c1f183c3dac4410e71183e22485e308ce17545e1860b09da1d040ff8bf50e5a1cf439d82430c1d178e22480b50bc6111c22087d70f3a1ce429389bb17ea213c140877d0e561d74144843c8bc702d40ff84470fae1f543ce852713762fd4134877d098e090c2f146df83fe21ea361cc150c9d1a162338c7884f3025c13c46138306096a307c59d0d090ae642e88671b1a215a10ac2b9059d02d610a80b50e811446288885889cb110c3cd40b5888a02d217dc0dd0d8502d627283b5016a0a2c65887230d4e1c9423685bf03fe166c62a8d710dbe316c32786f900fa091c12282fb075218c2171c5b5079e0f4c16682e289cb02d427285df88921cd2272c21509ca16743da44e5842a0a2c65887210b7e07fc5c587b4853311243a040b5816a1cf210bc2f7190d05a61e983d708420b3a05ac85f0e72112c272826d106602d430782570e5207bc292888902d22e1c6d7838d0236085c3b6416984ae13941368599016a0a2c30785bf053205a439186a70e5a0904125824d0bbd05a630981691921217e10a8740906709bc272457589f60d0221ec59b03fe090c0978c6704d6369434c43b78b3e357a10ac0b518c602d410a83b717e20a2c65887230d4e35ac3b743b7851607fc1db4215816a0a2c2df81ff192e0ec458885290b2e16cc10a8575106610f4548483384ae041a3adcc5b0c9e0b0c20283ce8c9f166c6424649889a1e5a2aac5fd0aa90f8618783d685c70304015423d85860f5a10bc24d1b5508563ab826b0eed07962d88606816b09a40f284e5016a085422c875b174d0856134828b03fe16fc4a786a70d161a0c5868db50486167c6af8217042a08f411d815b05c6193c05842e3824219220f2c0b504d20f8427281e5115609a4307827d10d2354c34e8727121e2e9a0f2c26909ca0f8405a81e50fd609f440641e583ca217c13484e5016a06046a9839d0d3a14dc3938ba708a6117c42182e31065217e13485bf09ca0f8405a88630516217c29e86130eb71c84585875b0ef5218e13484e5016a06041ce853d1049217e44f827d10bd1d6e1348d5304fa1d6a427c38d1b65212e5ab83d487bb104c24941e5816a36d4134884b09ca23bc0f288f90a620e740c0827d10c5079605a8db504d216fc0ff8b0d09ca21fc145894f0d4e09f40f288630302354c1ce869d0a6e14f439388f511b62e9c1c1888908a615b4279859b09762f1c2ba85dd07ba23b2272c5bf09c9212e05a8db504d216fc1f088a509cb166427243e18b3e0f82171c3ab08260b8a324c6711662051205ac59b04fe0a04134828b03fe16fc4a786a70d0615d41d186490b62212c12180b5042d212e61d874703020e7429887768c9309a413f82811b6a19244278181073a14c46db88a2816b178405a8b7e8c9309fc1408269051607fc2df894f0d4e1a0c5868db50486357c10a84bb0c9204bc6b588608c9315e442543e184d216fc14581ff0aea253c353868b0d0636d41218d5f042e178411e80970606)))) (q (q (ReplayFast.packedGroup 6 0xd145ab85830b1e12744d08349069a268c4d3830d180634bc167891b076a0cac0358d210c72192c48481951b4e269417a8be312de0ffc1f38d4901ba1eec0a9840d098a17645f089a8832b0ed42c7857b12aa0f4c05884891c0e25ba017ca1f005e06544d08465093a0c14167832b177e126c5ab805909ee13fc2c7857b13460d8c1f789a505fe137c1e98cbb0902103c4c344df89fe13bc19f4465893a268418282cf0656300c320891a832b287c277849b093a0654186808f180634bc16784650cd6360c1c6863d0f4a374c6ef8a2a88cb127418682cf09362d5c1bd808f0cd5065602c8a1f09ee13fc24d849d032a0c44682887516ae1bec1b1846517aa137c6e2891090eb13fc27b805906c2127450f8195062234142c1849b13ce137c6e28935143e0c4424d84dd093a0b3c27f88751635279e02c84f70a0205e40b789e713aa074c0dd8760832b016427b84ff14720d8451584f709de126c0ca87a4947313dc27f84ef09362d5c1b183ef0d5715944bf8cde805f287c0178a37093a0c34167832b0c821aaa4f2c2ad054627924c8c48f0cd503b6076808f0b06163c6d383f9091a047a4c6c0d718911aae60189328cd72d2408f463d8b06126c2bd838d091e130626c8b470be9023624d808c880f0bd46a3408d8ac61c7a017c2d705e6287c5ae808d005d0dce2c7849d0af60b4c6f882ce811b13fc16b84f700b20da41b08a1f09de126c24e87a5011a0cfc167878d06220cbc4988195897a15943d3408d943e13fc16b84f700b20da41b082f300e2021c1b98057032a02342034195888a380a046cb49059a28e40a9832b09361e942c7857b0f460dc435b8375011a254c1e980e10846263c3d48dbd097e2662046cda7011a265a02bc78d00ae112c5fe87aa811b021c19582cd06e228e435b81530cd60dd46a480e912da263c6578ce5011a2d041048221131226344c58991032a3022203c49b0f4a12741698d050f3e266422484bf0f5634e43d44373810e13fc16b84f700b20d8450f85830b1e15ec6968dfd197630945fe87ab06e60f4c6f783ff0f3e1e8422783e30f46357c64783e712fe332c51e43738b42287c5a4849b0f4a160c27b84ff0b1e10146b88df308061e8422285c70f46108c20387a919021e9a017c4ff09ee01641b4836100e2126c24e8987005e37f44b787a5197632e44aa809501ae18f41878d71059e0ed419580b1188e19340a984c10d5626a41b9855709b918f64aa858f0af60f4c4d283bf0f3d00be038836909fe13bc24e833f12360b3c017832f00920c3c31e89a50d7a12041b84b5d96ba11147024e0787e211ba702c4ff05ae13dc02c836906c2380a5aec4ff05ae13dc02c836906c238142258b5d0f553816179807106e21acc47480329c0713bc2bd81990f55103e038849b16ae0d141b8840f0d65380627b84ef0ac92d2624e8027004a007c07d8d2f1bfe0b3a362c0870b0613dc277849b093a0c446828def0d8a03cc08f8b49168e23d426c4dff8b1e15ec16683d301e600aa6dfcc03146d36be27b84ef093613646df856a997b163c2bd83d2980712741868dae87cb28cc1a48a2687c732f460183e307ca25da601ca2507d625ea076c0ed180537f60548cb89bf7023c6fcc0fb023d357e2c7857b09160f4c6978d5f197202a44c14df38b1e12742bd8df3059e0f4c6fbc4ff09de122c07d833f1beb021c08f46c58b0615ec0bc86c51b7d37ce2c7857b1be30c3c1e94def8b1e12742bd83d31a0937b6079811e818b34bc01380c499d30d2c1a68a2298370f9c32b4bfb968e23d2485c2a91b651a4e07b8313086d19a624d890a89cb02845b644cd893633a2124c4850f25071e60d84e50f9504c624d849d17f5026e0b581c70dc1001633286930cc619a42c580e102be08446a180b70492001404e809b0b7e16741ba81310c66146436784cc9bd705945e94de982f617bc6324de780f604426f2c15b0c59378e2c8857b034608ac4ae49b5839226d26f0c0351391377e25f84bd0fa533562c1849b0af633542f94ddd8936127c0b5814c807b127c24e803d0146004a6edc4ef0af606626ecc49b093e375e0b7814c9bab0c4c5934dd3884625fa4b2c9a712ca24bc625897c96bb13bc24e857b16ba28bc1694dcb9b96288a6e8c34516ad373e0bb84ff0b1e13bc2bd833f07a6022459d4c0f981e0c0c1808a30981f303c51e4dcd85ee0bd451e4dcb946a12a44eb4cab8936127c6554a19943212844de499f933e2552663c221198d37265248a1f138f12844e34dc7855a12621cac395164d338624d831519c137160bd8583093615ec5a386c5078136664348d9918cd370e18b8dbe9b8305ec6324dbf82f22f826b3c49f1acd36f624d817b1a990f0627b84ef0ad5087e1e08968836704dc10f81b29b7726244c68197123136e618b8be09b6f008c0108be09b6b057c0b189b09b67160c2bd85f49b5f0cd41674dab893e05c40f8813687e7126c24e83f305d1274e4d784a113a5369e1e58d709b4b057c6434d8f938e27c40cb89329b1b28dc24289aa9b13126c6c2c023004213726b8c30f1a5d35ae2ac89f08347127c0d18d6782e204da6afc4ff0b1e13bc24e857b061a0c3c19f83d305a535660008d5899ab17d418b871e93eb02a44fa4c91897e29224efccd513bd3216189839e8ce705fc3394c65862a2f820c7c5b3031d) (ReplayFast.packedGroup 6 0x2240a580e70c7a28c445984e516760b8c01a8305128e0d84512834900ad052e27b84ef143e300c2b48ce5005e052c3638c8683bf00d467e81e300c1052e0bb8cd2818b01fc6728a1f18060134607802f19a203144cc89971312039c0b08c86818b01fc6728a1f180601340178cd10142093c66540a1943e300c607802f093e127451e845b01ce02842628013006a252a03fca1f18060134607802f19a2160c24d849f093a15ec2fb84df0cfe01fc3378ccb0142266400980351296122c26281b9034a27bc0a589de80ff00bc26f8a1f1806303c27b859109de127c2bd85570ad2069411489c90352001c01a8d7f018a0cac1da807f03be0f9233fc02f0b0601342bd85f707ea287c6018cd1018e32bc06185db0cdf19bc67345db800e300c27b850109de127c2b485db139206945db82cd172519be665845a8bb7001c27b84ef0ad22edc04481eb0055116e0178a1f0936260422d865707b61bea1faca1f18060134607802f19a2163c24f849d0af6009c012801f01aa34bc16782e3076a0f4c05e832b167a32ec09c8013006a077c4cc83e5898a252a0efc5830af617dc607802f1996155c03f84c5128a251c4a085db0de501fe4cb899507ca1bca026ca1f0b0612741888d051bde013401280f5126a2f82026c49d143e0c44167832b1a0a0ed46f7802f1806334424d807f01ce01345ab86fb19760d141ed81df132a195c4bc843b07ea28ca0efc2ff06e22ecc205404d805e01fc073849d143e0c44167832b1a0a0ed46018cd1009a288c17f81df0cdd013603f849d143e0c44167832b1a0a0ed46f7802f18063344026867f0cde32ec4ca467f85ea039c0a98cbb0c620f6c1f380cf12d9013603f802f143e37bc6018cd1009919be24d8be109ba17642ab86f2809b040417a802f01ce127450f8311059e0cac68283b51806126c24f81df17c213742ec85570cde02840268b1a83bf054c643407f943e0c446f7802f1806334424d8a311976265c0ef8a2505e601fc26e8b4702a6137c64341df805e287c24d86fb07b6195c21d897b07ea28ea03fc557143e37bc0178c0319a20c4424e82cf1976265c518832b09fe0bcc1bb86b30d7623a433f8033128e01fc67e8b1b1a52064c0a981df13d519be37989951446306c4bc4047922624b448b8929007a120c1f38047123119ae03c8073124119a631e8c870c5a243402484831259199e6e68a25060628aa31ec0e701b225ea29ec94b128e24f4489893912860c0c073848302c201cc1f3863089bf039c07289fc898b00bc24581110372199c5c781530dc21b1a245c88519e9119603d8a1a88b7266451a898118ba103651e8cf31455101e4c082f712ed0f964cb89990bb6263a0dec49b037a377c26388ac85f711243e04047813e0bea017c02f008e26aa112c225199d03766b58a48808f287c02380dd091e37ea076c35716ad03766d383731ae213dc27f84ef09360cfc06e848b08261bec1ae83e481bb021c6fc4047943e011c06e849d0af603b418882cf011a300c04785830a0213bc24d84070bea13646ab837d0362363c3a64407893a0c441678d0502f637fa076c3110b0615ec6d78dc50be9037606e80ec837b126c45741958cd21f2206ec97f143e011c2c784ef093612742bd830d180634bc16783d301ba360c2468b571a6a033c1f188df1922238206eca1f061a023c2c1858f01ba0e7c4a6835906ae0fe424d8a1f0df60c34697858f0af60f4c5a2897f019e0f8c0ca87c9088a241a0cac58309ee182c50f830d168a0da44808a3f08f6291206ec30d1a5e163c2bd83d301e613dc2778406808f13dc2c784ef093a15ec1a280dd061a023c69782cf037a0f4c0798047032a0e7c203cbad0acd06564bf838d19bd011e06e81bd129a023c1868d2f0b1e15ec1e980f30056054c24d8345093a0b3c31e839f19ee355c0468c03068a160c0318067005a06e44a7874308e6065449789c313da065c02341bd837a03761a284ff09de03746d38373067e0f96610894c81bb160c24d857b01ba03b46d785f5168e0ab41e040ed89ee13bc35540dd96fa13dc27780dd06221aaa06ec34509fe13bc24d849d1a5e0b3c248833f098a137c26c8ccb1842252a017ca1f005e037450f80ed1a5e0c3424d834516ae1274682840d1ae2160c2bd8e010be2332a076ca1f09fe13bc24e80ed080e03cc23282cf067e021c08f8465080e369c24d834516ae33a41f284c508b6137e2c1849b17f6374a262c4ef09fe1274167833f09ee1b142b2446589360d145ab8311081a11947008cca88cb160c46344078b1e15ec1e9849b068a2d5c674840707c9116e26c8ccb081b28d41a48a2a880f12741878df7059d03b650f80ed0b1e15ec1e981bd811e26420cac34508b6207a076ca1f1806126c1a28b5700b203cc0ca80a101da25aa0caca1f1b4e127418682cf0656300c24d834516ae160c2c783ff032a18e46908929069a06f44974195943e369c24d834516ae163c2c183ff093a0c341678c0306d213dc277857b080e0f8c0ca8199071a18f46e9860b0e8614f43e087bd0f7e14546c5419587c6163c2c183ff0f72115c513892f032a28ea203cda709362d5c2c7858307fe06f6246846e832b01ac079808f05ea06546a4840712ea33945a0897112e6048468989730cde260462781bb037a27920cac0f3011e054c01540dd8936)) (q (ReplayFast.packedGroup 6 0xbdc4c6815b1bba247a02cca1f0042369c4b4401b8036016c017403385ee011a00dc059114a287c60180211b4e00bc2c78591003601ec2328995006a2db405980f108760284519401b80b2229450f8c030042369c1b9832b005e018c4b08953013224dc019864511d21af4330811100360dc4207834912bd00ce50f80211b4e126c0198c131ba2257a04cc49f034a287c0108da700c6255c601896100b222941b9832b061e00bc2c78591006a026c44f8b6d12b2256c059815501ca0fcc4af82f3030d018e02c88a50112287c6018021061e369c27b84ff0b1e164404c803516da02cc07883f300c60d74050c3f101a1026602c88a50112127c0d28a1f180600846b883b5061e00bc08480a1017a02644b6849f034a287c0108da701120c3c0848059114a336c60189950b2215ec11684f709fe126c07883f300560d840bc816b1316264c4cc83491139026604c8c6a817b00bc06f8a1f004235c41da830f128224ec4a2893d1272057c1f9894305e6011a050ca1f004235c41da8d0f005d01660448a1f00420c3c084802f00b2016e2428dbf143d016650f802f0112300c02c807b08ca27ec01a809b13ae08cc03081c91421016650f80211ae20ed402c802f01be127c0d28da7041e02ec2c5811680b3287c0108da70112300c187802f12c2121403d805901e20fcc084802b12be256c0a982f301ca321a02cca1f0042369c4a8805912b6377411b895880b3287c0108089061e0422026c50109de127c4d881b31981011e04c8c46804300bc02680a1143e0c34010808d0cd6016c2c1849b0af6130425d802f01ce287c1868d2f076a127416784ef093615ec1c6837d0332120c3d187cb0f8a172429c85150b42128c36786b9095a1bc4255814105ea18c2018c3911b11008602d849d143e028418682cf009a00bc24d849f008e0084048808505c6053401880bc808f00bc02d80e7093a287c050830d059e0cac2c7857b1a5e0f4c02685830936127c062866b008e053465581530bee0924110805919ae1bec33382cd007a031a02cc0a1143e0c342bd80470936127c0a680250b1e34bc5aa83d2808f031402d858f0af6287c050830d1a5e0f4c1da849d059e01340178583093600c44988921017a0924181805901da17dc0238b3b04a232ba018c9cb005e0134335805b01ce127450f80a1061a0b3c195858f0af634bc1e9849b093e2f8c66b86fb0cce18b431f890d03260124016803116da02fc051813b1b7503166ee805b0b1e15ec50f80a1061a34bc1e9849d059e01340178583027203141248da10bed0316017805b01ce127450f80a1061a0b3c195858f0af634bc1e983b5009a126c0398be319ae1bec333862d0c7e24340c980491a42359c018853d007a266424180c4844308844f742e3893602441c8838f13de120c66141398b1e127c0a986c705c604e2166c63f06ea064c0cb86390c4e34544c44249926208862418ccb071a33aa0ddc4ef09360df46c18cc2818f0dd431f86390326065c6908627127902f628084f703b2074c24d89311226247c24181bb0ece1d9425e838d0ed1016e24e8a1f01420c34167832b0b1e15ec69783d3009a00bc4968073044218d447480bd011a27ac063894700e637644ec81bb00b5031e0508a1f061a02f42c7857b1a5e0f4c24e82cf06560134496802f00e608844868663010a031c06a84df029705ec58d40c7969e00ba05ec58f0af6287c050830d1a5e0f4c24e82cf06560134496802f00e6088448680bd147a031c3338c0d13b2052c6f24221809234840188947007a265a0a5c92d0a0213bc24d88f709be088467281b5141627040cd8754818f0284026892d017a199c51e8a25005e01cc24e8a1f061a0b3c195858f0af634bc1e9814b128e021401e809b132e27ac0188165009219a431c8caf018e0b8a0a5c0730936127c6908639029a031e0a9816d09be2f4a05ec49d143e0c34167832b09362d5c07683450c82251a050c04d005e043427f84ef067e028405e892d065e126412440bd805e028450f849d09de013427f833f059e0bbc16983b519a2039c05e840b121219946f340bd805e028450f849d09de013427f833f059e0c1418882ef00520b4c1da837307b602f4067840c817b13bc27f833f0b0615ec05e816702c2031c0a585f7065e13343cc414b8936127c672814d0d8d031e48e8ce5124502f6073807b19a22e3c364841119a2043424c8cdc8143287c24e84ef009a13fc19f82cf060a0c4417782d3076a0dcc0178cd1146224ac51a8a2301ce01cc05e80a10c6102f60b3816113f633944df40a187b60f9c0678978809b00bc50f858f0b22127c2bd8c03009a01a403d807908ca28c44f48035034a2db44e489bf1412028405e83d312c208bc1df82130edd02f66018a3519fa2ff401a8b6d0136343424d80bd177e372c03f40bd9806160c2bd80bd059a176c6e785f71995028624e8d051bde05e405e8b1a809b287c2c7857b009a0f4c0178c03021a126402b407f8fa211243d8405789de15ec0cc8c2c809b32ec1fa8a1f18060134607802f19a201fc672805711ee031c65780c3076a176c33785d9014203144cc40a1943e300c607802f014221544848411138205841ba40c58936265c4c4896d02c218c41ed83e70df6264a02bc4ef00fe163c27f8a1f18060134607802f19a213dc062856902ee) (q (ReplayFast.packedGroup 6 0x1400c86590ca61a943308021144e11fc08940218192000415b82db05ba0fac1f18a430626023200bc005006a2db42c78591019202cc04d81b9039200b432d80210ce2005c4c5402d812a001404d806919b20f6c098802d047208dc50789f719f205dc07a8baf142500b604a89d113aa08d467c89cd13b205dc68f4021800a07240dc803513922db404a809b0032000432d86550ca619c432f86a30cc2005c4e889cf04b2044c08184430882000c1644017893e069400b8069047208dc4dc89f7024205dc67080f5028a00ac50a83070952283a00dc6590d4a0b6a002c07913e1000650f802f000200143358c03003500160178a1f0042369c0238373000a0164000832b1ae20ed423f802d00b624cc050804b02a605940b38161009a278a016c04700b2287c0108da706e60cac6b883b5005e00b4050892f07de24a2016c02f143e00846d38047005a1954277837309fe0cfc02c832b1ae20ed424d80c500c6025c058864d19b218ec1ed8d210df624a2031ca1f00420c3c0318a2707e625f2031c3ef12ee34044c9405b805e001423f8a1f0042369c023802d06e6016406f832b1ae20ed431682f712660284025c04b0c72192c0588a45130634044cd404b805e287c0108d71076a369c1b9832b00b213bc27f833f000a24cc050847f0002127c690804b032601245d08d8e809326644a58b051485011e50f8c03000a00bc019c485146d00b650f80211ae20ed402c802f0b1600ec0028da706e60cac01980b1005a300c0238dfd090a25e2023c005005e12144ca402d800a00840178919122e11fc680892e800b00bc02c80df0002287c0108da706e60cac6b883b5000a300c3358047009200b43318665006624846f58928805b00bc50f800518060004335802c8093011c0028a1f0042369c1b98d7109362d5c37d837d06f6105c0ca4047805e287c0028c03000219ac02c80df008e012408b802f143e00846d380010cd6016406f8373065635c41da858b006602ec49182090422333c48e4049805e287c0108da7000a300c000866b00b2037c1b9832b1ae20ed44988033022d011e01080051bd22922019c90d0b163564024400589de001400d8a1f0042369c1b984ff067e016c04c803300c60bcc02340998002126c24f8153029a272a023c02f00b2037c50f80211ae20ed4023898d133237f44c04033806613dc2778001000a15a4665406380b2287c0108d71076a0c3c0178a2b07de0fcc04c405b806613dc2778001000a15a46658a34806728dc50f80211ae213bc21184f7000200142b480dd0f8d00160108a1f000a17bc6de40058036287c0108d71061e126c03184d909ba105c0a981750df60014017805901be04646ae866305e6162c02d4005803601644fd89bf000a00ca031c0010781016e02c8a1f004235c41da89bd1a8627e2019c01b005e00b602c80df0231006e000802f00f601e44f44001943e00846d38373061e13fc277801b067e0244046800112ce00cc4af802d02ce056c4ad8d1112b100ce00d8a1f0042369c000891509de0dcc27f833f0656126c5ab80ed068a190449b402d805e000450f80211b4e00b44ad80e500362454039830f09de0dcc27f833f011a259c0198216805b006c50f80211b4e0c3c277837309fe0cfc0488108800300cc50f8021061e13bc6d3837309fe006c19f808d1ae200bc2c8849b0af60004039806d1262244c076809b113e24a448f8de3045a248c254891d042222a41c6842303790006000802f01be00cc31b4001806613bc50f80211b4e0dcc27f801b067e126c05e8063000224a40dd8b56800302f4031805b005e037c50f8021061e13bc6d3837309fe006c19f808d065635c41da80a11a4201240168001188e03146ad80c707e62db40548992818f126c20380ed127103160108a1f0936031c07680c51325031e4a183ef1291031624d80ed160a289a05eca1f00420c3c2778da706e613fc00d833f011a0cac6b883b5005e24c40508d211332252c58289f50133290c6ad898080c700bc06f84ef143e00846d3837309fe006c19f8091065635c41da830f05ee016c3168c470b16000405d80490412257448e81091a86248a02dc4ef143e00846d3837309fe006c19f8091061e059c0b0815b00b6248c688891e80b7287c010830f09de369c1b984ff00360cfc046832b005e348402581931ace1b1c04d893c8067287c010830f09de369c1b984ff00360cfc0468d71076a00bc086849b08fe016c076809b113e378c3638033160a27d45218a2705ee2592019ca1f00420c3c2778da706e613fc00d833f011a016c04d889f1bc61b1c24d80ed00b200bc06f8a1f00420c3c2778da706e613fc00d833f011a35c41da8a491266266c51680730065016e01780590036287c0108da706e60cac6b883b501320fbc031805b122624ec050c0730076301468a405b943e13bc0108da706e613fc00d833f061e0234017805901be02441958d71076a01b402d80f112d600ac04a81530172311c326863b1a4224c417b8928813300bc23f8a4480c7016450f8021061e13bc6d3837309fe006c19f808d012235c41da802f07de340402d89131296250c49c82f71896059c0ad89411a2224fa02dc059143e008418784ef1b4e0dcc27f801b067e02341958d71076a00bc036805b1a4218e432580b11305016e4988929122e) (ReplayFast.packedGroup 6 0x12ec34d86990bf211b4341824101190d260078011040d0cf60fd888c830f07ec44740838106061c63f42038b62324a09bc203026d0cbe08e811b065e33dc215848f0add0cbe08e811b194233dc1c98ca2864716541e782c300010b2625e8868841316f45b286a717ee12ac1ef85dc837b302c1048c0b059206f45e8889b088e229a188c59d08110c1612185bf0bc106f651081bc82db05240b6816f0be506f629481bd17a221bc13b8c9710da131c182885b13ba21941d3822c860b2f4413b844718c621920dec27717a206f463183b111fa149c46b41bd84ee325c5e881bd18c60ec447d8527088e23520dec4c710d21b3c28c8277192e2f44631860907620a442938305074e06f2182c8c9110235a45ef4303804e2f2a0b0c17502f60582171c3e107a505ce0bb817303590b7e16c86ae836709b40d9418f84e6063a157c2af02e2085216ec5cf09a2231a16dc27f0eed0b3629b85c0859309dc4dd404191ba307c02042b7862a0e8213cc1db1af1099e2d6842304cb17342fa426381160e6a12cc6f116de26da128c25504a62d345958498849317bc15a423d8b8e0b6429c845d063e0ea41f6834e816708f419880b2847b29541968a52832f29640cb8ab0845f163c11e8000845b0edc0de870080bb03ec02e404b81ee012a115c59b1709016e0c0805a8453113c3cd422185121dea04bc09710d5085e2ea8c5a842b16cc11442138b6608ba108c5b3045504ae2d9812a841715c4105420984fe098a0efc5230645073e27d8da2839314bc33c41338b6604ca0e1c5a70da906f62cf8c6e8377167c6b141b991a6000204bc57d0789000e06b809707d6000c67141b38c522c2c0fe8b6709ce096a0d1c5ab0c1906761d584170245066e1e1809701ae19420cac4811541064e1bd8ae506be352c6194187971a232c1be85230642151c24e849b0002345c161836110f632940ef4083971a232c0bc837d0a8e0c8446e835d0386020c1858b390af6163c2c18be1083e238c1fe41618b6608b2077c079172102b607780cd01a20fdc056415f86820cfc1868085073d01765be8436809303dc024804a8007190c352805d00060b6a0aacd5100a606ac01c41458756174427c4139895614141a741238b5a0f4a090c143158904662e885ad18a9045e0f08bf3039e048c6a041138b5612ec25e85f10b9e1e1a088c02b021205e42f9410d81222c9408485f282070f0c1de8a7081db11a417240eb89da15d2073c5070679037628780cb85122fe2063cc67025e1a5434040c5959a295c0cd8aae817b060c0df40bb8b4e2fba05cc5cd0b5618842768198816f050c5b040b3865e2b3a054c1fd1619029e2d58bfe813f07ec5ac409b8a421c3a04cc5a90b8a07ec31983bb043102562e286da811b32fc583406580ca0d0203dc5770b0a0f5a032c321073d018e38f85f280b721a4135819c803b0adc00e8b990d5a0ed461482da80b30c1410a404d8d622f0c175404b980e16cc0534049878e0f342ca4047889a1dfa01ec4470efd00d626385310a2a16e45c48725192a23e42368c82805f0d4c010402d893e12745f440158b06163c00a83fe803313dc2778cf70acd005e27f84ef068100561838cd6800b0064034800100e601b4002801519da244c00d809b1262247c0178929056e12a400b8917005a246404f803505be197466c4035805e24a400082c309fe0fac1f3892f125a0d642448313073100b6000802f12520adc01e8b05122a24bc1f58d1b0db9005e039801500da244c4fa801500e6001403689130136247c676801b126200bc49484a90002160c2c785010b22126c48c801701d600d449282650f0e096449381c9019e35541fc8baf02e200b201ac01500e60014676801b126200d4000401780e60054002806d122633b400d893100d2000400b8035834600b6250891c802f246428085910af624941328017000e2d446f18229041e1cb200bc02d124e09643974015800a01ec03485010b22127c2bd81a5002e11946f089bf006a026c50489d7002a01244ca8265008e1394016822f12c2284410982590ffd012624f81a5137e32ec4b08cf1032634aa023c07b002e25e400284650136275c03489b50472284200ac07b002e127c00281a5137e119404d89d7006a2db404a8de1002a19b4326804712f208e411b8a11054227ea023ca0909ca258410980b6802f01b44a68017005f0d5c0104017800a005c4528001197637f4080803516da025404d801b093e06940368015005e0d1402380490942255a024c01500020f0c05c86470d5200041618a1905ba274a023c981138a01244b38a0d14560fac1098278805f001401a806900ca07846954021893612746994017806a005c5cd8004802f005c01a8b6d012a001400d849f034a005400c80690002160c27b834506b20d5c010802f1456260415b84e5005a259c3028743008e02dc32386a908be0b6a023c967093e06944e2821314060a9c506402f893e00140d2803506b20d5c2c88583013601a400082c309ee140424d802d0c0a099c3a189d3094228644dc84a905161e1a016c1c900c1008600089c30942290a00dc3150119005e002803516da025404d8015003201a4000801700ca0d141ac83570042276c4ea82b707d6006c06540218b1e164406480b3012a0014034802119b20f8c11b8d1f02ee27fc1f589f88043))))) (q (q (q (ReplayFast.packedGroup 6 0x25e27a84ed03aa074402f84b108ea079c071408589da126418a8b4711560e0404282e503aa2ed2046cb13053616ac0cc84ed1ade149c13b85f10b9e025c046817f020505e6446878711720cf40bc885082ff04fc0464179897a070a09fcb13053616ac0cc84ed1ade090413f827704d2029c0528121030e1daa090c28b03fe1d740bf877c811b16ac2f885cf16260a6c007824104fe09dc134809b014e048409f876f0e9e02343c0413f82f21ddc3ba82c7027d05e60bc81878e9207ec0bfc2c706b905e60468757011a0b1c3aa813f897a2ba2090c5ab0332149c589827f04ee026c053876d0f2e1dfc3ca837d0e95044e089844d06c1044e589829b0b5606642768d6f04a609fc053813d0a4e0904007827704d2026c3db8121027e05e44298187117a044c0e14179842e0dba09fc8a3042e223a090c00f162609fc09f889482071e74145877e81df2c4c14d85ab033213b46b7825304fe029c09e8527001e331c13b817f07a603bc0978103024104d6589829b0b5606642768d6f089a0292091cb13053616ac0cc84ed1ade149c052844d0f3a0a3c3af41218f6e0a2c45b40ef96260a6c2d5819909da35bc293824104fe09dc134817f07a60d740fe833c814b003c58982770f6e0a2c3c04097962609dc00785ab0332149c16984f509da0a9c14d8253002205340e882a905aa0c3424c8d6f09e6011c04d8471074e025c11d8178812f0d3c090400f962609fc65480a508460f841e280970bf2048c1548b3d0932003c66640a5808e2c4c05285cd026a281c14d80ef0c4504d65898277008e09fc05384bb026a03bc14381bd100e204c6cc87e2837b011c09a80ef050e32a41f14135814a0bd455a40a5814a011c1a98471162632a404d8aed053e1ce455581bd151a04d43a141bd81a22f5c1818372826b011c1a9847116260294576829b15ba09dc13f8269014e08dc5638135157206f45d387211616354c39440a5808e0d4c2388b1304ee09fc05380a504a604f455c8743051606f63ff812f0e910296023835308e2029402385f917ae06f2052c287008e0d4c23880a50b9e24d406881bd951a08d456e4179888606f2052cb1302f20f9c13f83c5013616ac05282b31a6e0f52159c3e1084e2f5426e40a5962609fc1e2817901e6376c06183af014a16ac2fe8be5079d05e61f383c5013616ac15981790b0a17941e7417982f22dac26e43e7878a16ac2f783cf0bde179c589825504fe0f142fe858f1a0e0f421f2c7a504421d821f1c44306c10efe13481c3077d0f862d5842318d90eee2f383ba87bf1cac3c486730e910f4e44d888d051a21ca1e2cb13195231a4007809704fe0b0c0008277013616ac2fe834907762f942e78cb7018630d20decb1304fe09dc134809b014e06f21b0cb1304fe04fc3b642f589da1c3a090c39706c21d9409087c481df11c423785511add038e57e8a7915722bcc5558ad301c60bd40ae80ee86a70d4c416883c87832a6c56d848715b10efe13482db0ed61df438e8746837b04fc42681bd11190eee1618c6900021a1a1dcc7af06562c541b7828b042f140c10b436f90c2228c28f828b077d085e1b786eb16061b7a023c217008e1cd210bc5d1162609fc04d85fd023224445b18255164e3624683819c840f001c10341bd87762262023cb1304fe34e4023876d089a0ee2023c3b9089a17441e283c1008e085c1dc8d39013604bc1e98337037a1e721e9c479072e1e341b68ab6878b2c4c13f80a7027a31cc1298a0687830ee469c809b0c91011e1dc8d39162609dc02343b9962609dc1dc87851a722c4c13f8451083617442d585f50482160425d8217162609a40fd81c2877334e410b85d1162609a42d583b90b02106c25d85f504820f040fe81c287832c4c13f8450877334e4223879282df05bc015421787820ed42e88b1304ee029c2d5874903fa0f14517858108361d2c25d85f50536331c10b875d051617141dc43c5814e11043a943c1962609fc05385ab145e111c42643b9876a2c542d282c70e0e29d457383b90d9d0efe0978c67018e1a6c34e85b708da1c9c2538b5b0f650eee38e889a874f01646c982d487030e141c0802a87331d2c223874e871f117c23087a0811b09ac046437398862be21b0c7c70f260dac3d1435d81761b4c5834023804600a40fb41c18ba207021a9c45908aa20d21a7c34f11820a24443434f85160a3c43c423b869e0a2411d434f8fda0a2c3fe423b851e20620dec28b027d05fe14380a702fe2e7c428417f814e0a2c1448352827f05fc390813f014e2c2c633874a827f07ec053813f1442214209fc17f027e0d74392846d14420b243c3413f82fe1c8c345872508da026c2d585cf069e22e40de827710d2183425d84ed140e12dc120813f04750d3e2e7817f0e461a2c392867b08da2c0c2d5837310d209a425d860d140e13b412084b7027e1b5c1a7823b8b8a08ea1a7c1bd11762cb443b417f869e0d840de817f101e173c2d581fd04d6319c34a837282ff0d841a7817f03fa0e3a0bfc1bd013622ec45c8787165a21dc0ed817f03910e3e1b0834f013616ac1358c670d2a0e3c46888cd0b9a144c590438f8136206c1a7837d897a36621bac5cf06e7146459043618b8a026c5ad881a818f07f413580c686bb026c3cb435988de2f0a1a9c85b165a21221a7c0a70e9502360fe8d9918ce) (ReplayFast.packedGroup 6 0x38a04dc09b0e51040e06f8ca9035503be08180ee81bf037c10b40c59546031454940df81be318c11a41bd8e2a35fa0bcc423038d0126683821b009105ae044811081bf10140de80df01ee05e4217843508d22ef40b54179847a11a406f83c7079a10140bc816a84a7295c52e855914b508e611c8a7281bf085c0de82350b6208f42ab840508d2108406f8bbb02d508f60e1873884770c0c21b423994f6156453b40c5818a29da11ac7310467112c3a0416b8e6605ac39b823d0e7508be40e8801101e2fe43f7422b89de1c3c0e5422789de1c3c0e341bd801206f210ec3c3065a1e3a10bc735088e1cc20d4c1a91afd06f60de81ca840f1c3c36041bd884600240e34051966e2a62003c0c31a0e001c0288016807f15442ff8113007e0184279800b182a22fc0de41bf83b606fa0fcc73b0e6e1cd439988830e7d039e27a80e683cf35c409b4045864a01120b5c73306d61cc209bc4ef09fe0ce2090c1210421004e5b88b950025048609b82268053178c0b584f1024100960148025086900465de80110bc50196032833a83bb00a461f41d581ca2e620bcc5ff0936174c59a821d02f1074637d807a8387110c39841bd8aa2314447641ab8e7211143a0414988961cc2059c0b31a0d00466c382e5002205220d0c1a10356142209fc13f0e71065e39d87370e6608ac39f419189e62f620c3c4ed1b2d05ae5de816a82ff0c24175417981ee2c220b6caa908762a3a0b5c5ff1b0e178c15e84b282cf14ac19f41658a1a166c0ee864e82c71f7413687ea8027004c20082c082c30384623415b8a1e144c288415781b22e620a6c3170dc504fe242847f15ed0196189806482270d7c1848112827b15ec11740a7814e2e4209ac13515ae2a2411b8ac4826b04d4541823314fd04d611a8239157d016e411881110061f7c263805a824f105438a4123898e3322090c4f5170d043e011800f086d00ee08786630b1602c401d8a7c822715441b1835f064e0ba2081c079020503be081807d01dd042e0b5802a80ef01dc57d82f715e101de18082f315e901ae035807714c901ce0398a6100d6293a081ca9718222992039c07300da2932032c065074103ce2d98161166a1382077c06f14c5038e03780751495037e27882e5057e0f5a063c52310fd031606f8b53007502e612582ae8167087402440a7814e02cc0b28157158102ce0538abb02b62b2a053c15902ce058c55e40a581ca3692051c3070969000e1a68002810b0d3404240a194da0d2c1a38a68813703140c88196812f093c47a409584021cba049c4691a1502360c0826f07390216035800280bf15fc2c983ce80ab0b4416783b506560282023c0910ac60c541cd403d9a5a028c0798b3f1792042a007c0250e150026007803d00aa2c4c1438047001217345038b2d04fe029c30784bb0b9a09a42d581990a16149c39681fd018e096c3a58b5f0d35003e01e805516260a1c2e6827f001e16ac13b80a70332142c02f4055817200f2023cb1304ee09fc3b58009007a173450384bb16262cb413b82690136029c1ef403d810a2c4c13b80470b5628bc01e40478b5628bc04280a7008e111c3a54047811a07f42d58a2f010a16a402380550f3a1f0c16383a5160e3234367405583020154289808d0b5628bc04280470a62024c3c8812f094e1b3c18e862a812702141d28181011a16a458982690129023602a8047162609fc13b8269014e1df4298876b0e8e1dc42e18d5305161a74393845f0c31021602a800f0f6e003c58980a70e9e09dc3c082690e390156589827701361e24589809b05b6026c02387bd01361f542e580a701362c4c1348047001e09dc13f8891010a0e942d4828b0d221c8404680550f9902362e585a9074a0a2c59185cf0eae0a2c2d580c6810b16ac43088fb1aa61a7434a8727010a0dd44784085851623ac02ac45f05990026589829b0482011c13f827704d2029c2d5819909da142c2938d6f00120e8c2c2805502060294090878b0ed61e0c3a485a9025e07ec2e186330d010156589827f014e003c2d581990a4e002443585850536142c13b805f0b7601543bf405f8ede1d3c063878080132c4c14d85ab033213b46b7825304fe029c09e852709de003c12a8241008e09dc04d85fd010a17a42f78595001202340718361089a1edc1dc878080132c4c05385ab0332149c13b827f0bfa13bc04285e90b2a0d24129800f0bde0a6c276850b09ea0aa415382550482011c134809b0856017c04b81d101c61cac004817900ab1db4063874a801310ac2ca800900aa07e462c802b01262ebc059839903b6111c3d940938126309c397861307ca1b9c34d40e3962616ac0cc852704ee0a6c2768d6f027e040a004c009040d017e27684b7096a049c5a082e502da017c0ea408d83f210c418484b50119025e093814c811b330c077408596260a6c2d5819909da35bc29384ef05520a9c12a82530482011c13f82770136029c2fe808d09760eec2f3859503f20d24042809701c603be1df875281c716ac0cc85270225025e04d804704a60954589829b054e0aa42d58199011a17f427785e70b2a09dc13f8349010a13b427a8739012e048c0e881271bad025e053809b162609dc13f804704a6095414d82a7055216ac0cc84ed1ade02342f385fd09de16541a480850e7204f40078cc709a22c9c04b813501dd)) (q (ReplayFast.packedGroup 6 0x1ed439a403f98be129201dc38f104d009626388ce8023308460f8d0d19fa0c842aa400d9a1a240c67e4003804a000c07b80450d621afc2a88577001a10bc21a8cad182a2b942798199039500360268003004a011468586bf01ee2f0c2ab8a51007600446d4828118c6030c26c829d05360034028813b02a21a4c1c2817d1a3d00ee35885830aa21afc5e185ff183e00ec08983130d260dec029401180060f2c01280450d7e004448281be8023011400180251a160a4c528804d07961afc35880f71786155c02a8011007e108424a838505420a7414385570e2a056c0fb817118c2012a02ac045004a342c1498a51009a1afc5e1855700aa219c0a64055808a000c0128d0b0526294402683cb0aa21afc07b8bc304761a4c1c28055056a0174081809a80bb05cc0c88baf1a060d9a02ac28704d2038c13e850d0095014602680450006009435885770aa21afc07b8495086e30542798321033208ea026c045004a1afc5e18a5101010116012804502f1012e117812302bd012613780bc808b01140128ab509ee2fac2e68003178617fc150804b0aae0f342138062808b009455a85ff0006173427b80450166053c07b8df51696012447a400397ae000a008c3170e09000e02a8011009a022400180251786017435880510022013404485ff004a017435885830aa2000c2ab8055007e055424a403f8d62160c5e1807514a200fa02ec055004a05e202ac04d00aa0c4c2ab80250d7e32cc2118ab509da1c3c0704055804a2ad402a8d7d061e000c276870f178617345f5804d0aae0a8402e8495185901762d6806280ab00940018ab509da1c3c11d40538d3e0172028c051066a0dec03d842e80a3125403388d8809b01540018011004a2f0c01d8051062601940bf8355009a0d5c37d88b100f6014c626842e80cb0144189802500220154001803b1786294460f806f0aa20192037c02500aa05e2028c055000600945e18557092a31040288123027d019660c805d9162014a02ac025156a13b45e186bf02fe00446108beb0006155c3878293020e0154189808b054e0e7a02dc45d0e65015607784951b22031405087328007000c01282a51786342c0bf861f09f613b45f58d09002203ec02e805506720c3c15282ab04be188c156858704222f0c5288b2f1a162fac0ec8c1f0e2a04d4050805a80ab0aac152876301f606f421081ca800700945e18a5100060204157400380aa009455a84fb09fa13b42ab80110d7e01945f582a3053e173404380fb023e23d419c800300de2ccc0058d7a80df05d40db400380aa03ec0088087023e00942ab86bf00ca2fac1518bc3065605fc5288c1f0005015600880250b9a00245f582a3010e03ec08f88f50395000e23c823900ee035c001805502a61a5a035c0a1185e29b2033c1d1085d0196189848f187101863cf84490f55000e03b8a6b15e22a2c57c8ad100de000a02ac0a11aea01c403e8a668077075c045849480232f5c012803b008a00442178055178612541bd81f880ab03ec68480df086900460128a51007601ac0088055092a0dec43e405580d6004401d8557008a00945e184d914a2075c042806700c22dec3058321001601ec60a8054802300ec02280251786101405880110076155c02280251786294420281d7021e14ac03286fb1832065a008c03b008a00945e18405016201ac0398025007629442ab8045178613640eb81dd010a182c2bb858500f60b8c37d84371832035407e8c85002101ae01d8025076a29442ab8045178613641958d09010230cc19d817f0a2e187c18782a51862094c11c847900d502c66268196810b15440e7406b80d601dc04280a106e21adc35a864b121a02c46918a5e80772f5c01282230d62161c685803b053a0a841088a51052615dc58880dc807700945e1804514a2088c0408d0b05261ac42ab82a900ea0e1401d806101e6069c0a6c2b504d21cfc39d872b10b21cba079c00b0b0a15dc0b4403b842e00945e1804514a2088c04082a9062615442ab86b10b0a342c14985870aee01ec37d83671a8a13cc0cc803b029a219c07981b1050900ee1da8073020e048c01d816c855300945e1804514a2088c04086b10b06155c24a803e850b0a1415a403f83ae00fa040c5511a12044c040806100160ca446d423b892a071a111c025008a05e65e182ae82bf2bbc1988a5c80eb0c4c11d406b80ea01aa042c0771516296c53b8af115f2021453540798c1a072a022c04500120382039c07900e503ae30681c6808b009455a86bf0b9a17fc2ab842302f203ac1118201020e13ec27e84ed0682057c16580451a79088e01281791952154c64480dc81d713dc1e480ea82f3009455a84ed0e1e05e20a7c0f700920ad2081c223193902ce07b80b281bf0c3c19d40a78846072a008c01100a205fc0a78077014d00a639f873505721cba012c2a901be040c2348489004a1014159829319521cfc3a087370e5e16642de83a903fe1b0a012c0250aae07e40708bbd0a4e138c01442b397520abe20281968553037c0818d39054f108c070428f85f61eb2070c5df0e8101560918a5d155a29ec02a8a9481af035c0708a8484ff20343ed826f0ffd040e081842f046b0024616403b807629ea10dc52f0a6a1fd20dfc69307960cea071c72f0e561ca439d860f037d0376396872f0e820374395407980f2) (q (ReplayFast.packedGroup 6 0x546e18889004231940ba84f70ae637a42c184890c1611e40e58413007600140008a27138627fc17880a480cb00140008a2d03aa2812025c0050002289c0ea89fe8037005424d849d003622fc20980648037006c00082c3026e13dc277804b1352268c1968565004b001c24d80251bbe2332025c0050036000403983b5003211e427b84ef0aca000416182f9026e001c24d8a49146e00940254073803613dc277856500020b0c09b8031800e00c46cd404b800e000424d832d0096233435b8ddf0d420d94515401b800e006c00a406580020b0c0d8401b89ee13bc24d8dc30035012e19683768063001c0dc402f8b12009c000804b003b001c00e4015802a12641c68086802b124c24c802f0b12009c00a846700ca22cc03f40158b12009c01888b3002a01cc043c589004e072a03fc589004e001c24d84d91996050420682fa80f30e0c23b407380020b0c2778b8308ed019624c8589004e13a40184061800e33aa029c0071b6d00ce0488313021100c665e800700020b0c10f801d998a366a00dc56b09b100661968a36800f00c400d8061091e03ec019808f062600ac00e84ef0346000416185830a0216442c4849b0af6014c2f9801902ea021c10a81af000e0612030cdb30067006c018808f1baa006c07c8031011e06fa018c0310065012e1de8a3e8067000416181370b12009c115401d8036007407d804b0066123c189808f086237b409e4033803a00c6277870f00020b0c09b81c709de1c3c00082c3026e029a00ec90b003701942c1857b006217cc00d812d062e335400e806100f2257401980f7175900ce00082c3026e083c09e80730066255410e89a280f31644108821501ee36aa018c12d0bde00c4672807680630074277857b025a17bc07e806500020b0c2c184f709fe164424f80790426069409e834100a615940188d8d036d00c6032812d085600c203cc06512ba04b42f780778002271c5244065803a0ad4096806500020b0c09b801701163752039c00111420b1c44b406580ca0074277857b01d5019603b85830af601942f9812d0936127423c841b117e01cc65589cb1356001464380d9019e260a03bc13d0af613bc00e807880cb0074124812c803b00742c1857b1762126c096801d00ca03dc18b8bad0e3d019600e812d0b0615ec09e806503ce006c5d84065827a0074096858309de15ec387806500fe17cc07e805300ed01fe09e806509de1c3c00e801b00ef06dc0d4822900ee1e3a032c12d003a10ac2168bad006304f4000849b0e3e29240d38968803b04b40e0831300c2160c27b84ef0af61c3c00e85670be6019405881c6803b04b40e0831300c2012c2f781cf01ee01fc195803118a6126c24e88bf044a057407b831300ca0d1451689ab00020bc4002801d01ca28120e7c4ef0e1e01840c241c180020b0c09b807f844e0186096807f09ee122455a84ef0e1e108c24d849d009622fc03041bd8002321c178897713f208dc4ea407f80020b0c09b812d084608aa030c49b039601fc147837b0076224c03041a787863312096cdb3034e000416184ff0b1213bc013812d068202840db412d825a06f404580f5037f160c2bd88ab0be106f60d38001058616242778027026e081a0a0c7ad198a1032096c0a1037e32f40d3800109361ebc3e281bd058a00141278cab190e33043b98141025a26ba0dbc0011b2a1eba0aec1b71b6a05744d941bf92c623ca0dec0010586267a0dbcdb513c506c609b81ca834f13bc387858309ee162424d857b004e17c424c85f5062a006c5a385730395066627b84ef0332159a06dc1a7133a036c4b741a781b203944ba41999b8215aa04dc1f30135065e2378d3b08e506563fb883f044220520c8cb4305cd061609e8c2c82fb070408c814506161bda0bcc3ab19f6340c1fe404b8836012a0b9c5431a8235f46ab856c82d3121c0b4400d867635f40068d8082e3107c20e802a82db0eac4258b1682d30bfc3184165860e0e7a038c28d00e2184a0aac17f02a9058e2cf830482bf114c6ce403f8a1a00fa0adc691095e1a241f5823e82ab2eac17641518a3a1bf20a7c38d0a460cfa0a6cd3f0bf1051e1618c56827f131c0b2413b828e134c6bb413985b22c3a09ac1fd0b52222a098c0030925025e2e78096823f30742ae41138a96329a087cc1d0ab504361d68bcc8207131c434405185b20142013c583004d03ce2a481e3191503be27b813106cd038e27984fb0ac9009e2bd85910b1e0c8a00fc027003e0e7a03dc07b0ff103860c2823081bb037413f40df8bda179c2ca40dd82c609ac138881681af10045cb40d584de1f8a062c7230d4e1c9423684c70256164c3ad40c38f9634c43a940b587a210cc15d8ccc816709bc3ab40b186fe0de459340a1947e120c4d540879b0a0ada042c0870109026e1c8838b005502161b98195154902060408084810f11ec23f847d153d0216555848315f9020623d847f154d01f639f84bf0e7501ee3f882b90fd9013e027801280ef0004198832d125501d627b84ef1b5e1592039c00105fa0bc451540718d3a185a037c6130e8a096a033c1eb03e1019600082c31872005c1cb405d888a1ce2022c05d0089018e39f8743016a1cba02ec739047a1114654874080ab144c13c405386260432028c539027100d62cf8034809b1d0c22c87388097002420b8c2c808b) (ReplayFast.packedGroup 6 0x1cf406580c90a1e037c036871501ca01bc54e869d15c61c6c3018599090a1f22072c26f0e5101b614a861d0c36007c1d5841501ca01cc150891108ce1cf406f83db00d903961708bb9097101b614a80730dfe0ed415082a5038a048c26c8aff14de2b7c5568ac915f603a4036815902d1037e1d58091190a0594659830d07fe2f8c1e840c992220eac37f81ff0ff6209441d884703060db418f80df03da1c54177841501ca059465a83ff096a0324091868f108503965358ad9154601b412382451721037e41d882506da1fec2a081d90fd6144c2b040cb853a318a00fc61b00e602ac150829d052a0a9449a80df0e7a003c42e8467003e106406584190b6603045e740df853a0a5415080ab054a1cf4001802f01bd032e065883b108e203412183c081bf003c42e87410197143c39580cb0e59036e394826f0e8103660ff806f0d3a1c6c06c80bd1082210c23587e481b31fe43fd846b0fb102c63f980bd106d01ce15280b1019e02d403940cf800206aa058c73d054a02c414e8c630355031e1368134817f119c2494077866e175430e854b0a8a01dc04240bb88ce0f7205bc7d30f92000c04240b5884a10845d640338a5600cc0da4077803e01da058c33708d204c2056c5cd015902be03a8498815b16cc2d781210be603dc67b40ab85261cba052c50f0149029e23380ec80c301940308b8a814b047c6cf408f987a0c5418385e281172a1c11b8ac2805724d45b48bac803309c405d400180122f44052808b014e02b400c8001195200a200cc02b0006023c3e94001815a02ac1a280190ba62ea40528bd1001217f46d480290b62318c14f84990fae000405a40ad81560d140458359003102ae00c8bd1001200a43998ca918ee08f2045cbd10e5e00645e1846701161ce200cc73b014e029400485c9015602b43958625052a2944520857708a62ffc3ab87590ea2130c15c874f19521d2c05780190e9902be04984430ea502b605580a703fe02940048289015a1f4c3ac8bff0506165c3bc8123118a1a3467786d9041a285a056c28903fe0ae405684c30d1a090c39682830e5102b605287b316321d5a055c0a7014a0024055872b051202b433a873c815b0a240c087d303b60722055c0ab0c4a15dc51787308157029c28f8a5108a6290414a818103fe02940048443015602bc05683a90e6d02be29c852f0f4e024c3e340ad863a166c27540ab8fa61efc3e482df148e1ea2053cbd10e5d02960048c3b17a200a2050c7cf05721ec2047c2b90f65022e0458ca90385022e00482570051022628e8602805730ec209802b00061cf2015c4230e7e1d0c61d8413080a00ac575873c810f0c840a783210a46151c4448c8f011234a4212811b16fd01fe615821480e70e0c039405781e6015c1a883d880ef0ecc1838d3307f6239203ac14d056901ce234849680e31d0439d872f0e6e1ccc398872b0a72060c28d831b0dea02da016c0470059005e08c891102f6005a000c0011611019600081a080c300040cf4057800235b201cc0010071014e0008d0680a30004057404b8002300201dc0010d3d00ce0008332806300042ca402f800e0082016c2a10bf100ae0128742804f00042e88911015a01641ff402588be1cda010c0c101fd007600080f5174a037a00dc2970e55006618d836b00a1005e0be8910801b0dec00640158a7e01c2003c0ab026500162a7813a80030054003800501f600045144007800e005c7004007802e001c66f40178002005400280531bf100562c4802700ae000600a800500020b0c09b848f071a00ba00ac005000213dc2778017091e00542b280190049005e6ed8086802b001c24d84d9000a123c18b8074800b26ac00082c3004204dc00b808b00360c4c1958015000e13fc277849b093a007401680f70d2610e401583b502a6018423f8ccb018e064400283f1195e092c02540058936008427784ff093a00041618007003a005400b802d003604dc18980f708720ed4045802b02a6332c063819105fa0014195803101b62e6468e89768063001c6658033033100b60038015027a00742bd8c2d18f6332a00ec00500020b0c0108137002e022c00d831306560054003801d01ee1a4c21c802b076a054c016847f0062290c1f783f11456055c4c04031800a00041618021026e0cac00d800709fe13bc24d849d09b237a40638a05032203945cc8a2c805b00041618021002e005400d832b026e0c4c00e8cbb000e1a4c0188dc31bd200b415a403187b600144cc8657087626041f88a42805b09a400380150f9200041618021002e006c09b8313011603dc015843909ee13fc28084ef093612746e184d902de37a40638ddb032200c405f827d04e600b40e987cb0f461d4c3c287650b3614745f8403182a6001465780db037900760028007000204f45ed8439003a03c44b389810786356c0cd8a4307de28aa010c0151bb6071a00ec0071b71006e00a80a10e7100566ed89ab004213dc00a801b062613bc00e8567006210946d580768063008400d801509d2007600082c309fe13bc24d849d00622e0c0c8803100020b0c1958489003a0ed409e84251656054c0328ce51b9100762c180070002163c00e83c312d203dc6a788b3080500c624484ff062600040188413004a0cc449982631a1a03ba012c007004a366a010c9ab0036001c24d84d909de)))) (q (q (ReplayFast.packedGroup 6 0x43a0801b006e1bbc5b286f102261cea01bc50f0ab601541b4872909320a8c58f40338e6600a4017801f08de004c39e853300021d04287802d08460c7c2d685cd0e6e000c25d84530bfe0404083810500a210fc00d8b7101ae1b2c01b86cd0ab601541b481670e5100be00f8001005d00761d585ad122200740ce4003800600a601487308007007c000874100061cdc233805c8007007c01683db00061cfc431846e80070f6c00f846f07b600043a0802d0a2a1684019801f075200e42a585e31b0e323c278873d098e08b439680030b662ea402f810d014e0e2424c82a30c4a0a7c03f40398b7a17641ed87330e7601f416c8bc715ea1b645d181550da21a4438485b304161cb2019c733005a15dc2e685d50ba61cdc39d82d900fa055457a4029800208ca00fc02d17861cec019801f0e6e00e42e685ad0d7e00a438987328073007c0198bc3007a00e403e8b00807b00043a085ff007a1cf40418148807b1cfc0198bc30e76155c2618a9080731cdc39d8733186e1c4a00fcbc30e7600b40008741066e31e455980390e661cf439587390a1e0db4473801f0e7d00ce0198737066e1ccc01c84570e7100e619b85d5005a0eac5e18b8108262f8c58b8b5707a100ce5e1873b00021d042e380390e7a27cc500873f050e166452880330e56050c29d83a902b500e622a87391786294402d872b0e7631d4049873f0526130c21d825d0e5d00ce0fd81ff0e5a2f9c397402d8e6a000414c402b83fe060c372400784e6001c2a2857311960a4c0cb8a00800f001c2a286e904c22ea450088b500862f245db82010a4602e40fa802b049a026c2b28d4d01cd00ae1008211056237b42468bc5007a3112014c17f186e17c200ac26b0e861cbc00a872a804f16d430140238b5a109c17183d11a4a052c69b4021835a061c070401f8a6a130c0878d9e801f106c00f85f9001e15b41c98394801f106c00f85f902ee0954438800e803f002400f85d10836002c0e685ad11ea0eac0108059004e0512010c3ab0b5a174420d801d0bf5007e0e5800b80260084005838d039a007c2e885e500460cbc23b84968047148c1908547119600e40328bb6803f007c010800b09ae135421685eb0836004c68c816b119611dc6d6402183be108c00fc32f16fd004e2e685450b1a001c2b9400b865e36c41c68499085a10ac03380e3029e148c19c842305a2002c5db400f9b8e17e2003c2a5000e003c0f681e9003e00240098171017e30b2009c287052a02ac003800f003e00240f481ed03de004c41488450fee20c42e583a500421a5c22788388043002442285af018e202a009c2a5052a0a741508007001e007c01181e903de17fc00185f90026124c30e8499005a008418a834306b6308c03040138026007a011c00918ea30b2010c5ff165e30ac092854b0ba600cc0478c77135a011c051401f800e0a4c014400f8526001c014800f000e0a8414e8295054a004c0578009085a000c2158bad105211244224013800e08d2007c00701560a8414e829505260a940ec8287002607d40f98685003e0024056817101ba133c03a8985001d007e39c844110561f84616885f087a2012009c337000e02ac14a8293054a076414380cf0002119c5e184930026106c03d80a1017a09bc3f082b90fd1004e42287eb0ff6209442181810a260c7c33b400f8162035441d400781560a8414e829505260a940ec828700e6007c5e181c5000e004c011800f1222278427684db0041008e5e181d913e60794010c0dd01b1003e5e181d9001e008c06882eb0042099c631849300da037400180bd0fed0086011800f178632cc03785cd001216b42fa80dd0006022c0ca4013800e007c5e1829500e61bfc15082a503b207bc0f68021009200ac0488265010220e410d80128093124c21284210e2900ae2bb860b0a5a16b40488081002500860f78007003e0a8415281d9122202ec4f0852d002601dc20c8126802720e44038c7d0f91001e00f8bc300e602ac150829505260a942ff80070baa244405d804b13c208142768bf5002607b40f48021019a05e2010c5b3083203040b6401383b20a1c06c8741088a030a003c02b003e2f0c0e2807301560a8414e829505260a940ec8287000e004c63184930006109421087f7107e211438a80b30179004e37f81d9009207b442e812900e200840488085072e05941868c170026013c5b88107031502165e180b7010a20e43f98837014a20ea048cbc3000632140bf806b104100865e1871519660bac010806b00062082038c5b30b9a24d45b481110b5d01265e181d9001e008c659806f001216bc00187f7107e1f9c024884480df2f0c21b80b7010a20e43f987e30cea20da015c01f178602ac14e829503b20a1c0f789f303ca036c06c401f853a007c0f2802b005f119c0d5402b8056007c039846f03e60a8414e82a5016a00bc43884988057007c30d82a101560a1c0f7802b0e5a1ca421e873e80db07fc41788410fca20242e582430b3e319c1358a8115aa1a641f486f8803f186c03980ab05420a7414a8293054a0a1c00f806d0e7a07fc00188ef00de008c42e846f0006126418a8389060e178c038406f8006076438a846f18c612641b480911a7e042c6c3821b0a1a048c2af86ed1616036c037406d803e186c30e8073015607fc150829d052a0a94143891108ce) (ReplayFast.packedGroup 5 0x1a9c0dd82430e7a0c4410187348023002c006c0010099001e0068001000d0036006872904f6063414881e1163a004408b400d9b521cb4004827705221cfc594857f1aca181c39e400b801200043a1873f0b72002c39e8521076209a464d872f05021ca46d4872d025e30ec39a80010e8602a43958579109e31cc638862f0e61002e39f80010e8614c42dc8da90e5a167c1408729098e04bc081813f007e1b3c20283691606057c24840078012018a001c05d000e00043a180030e7a112c398800b071a213c39f872b0b7200343998449063e243c39a872502a236b424887290a2e104c6b9806b09e235f2006c84f0081000e2ef8007118609a4000874308961cc400d873b097a000c39f84230926124408e837b002e004a001c44b0e6216840008743000633fc006819305860b5c62b8a1d070d006e225873100021d0c00d873f000633fc5f680248037108c2e782dd04a223d2009c73704b21cca003c05d0bbe001c39e80010026003c197842300f21262009c5df000e1cf422988c3029209a400087430e7e16e41c6884f0e56021c29f87330c22004c39481ef02e635ca009c725109e1cac1c6852304d200043a1873f0b721454138826f16621cb4397809506321804095814f097620cc03e40078bbe114c2d080010e86230c13480030e7e14c42d680070e5a09b439786010b8a07ec30887250e462e8c37c83a30026161c22283a90e721cdc00e8580802718045e080310e56173c6b0873a800f114c00087430a62001c3928b76800f114c2d088c304d2000c39f824f0b5a11b402e8097084634dc39d8147079d000e00087430a2a16e401a80d31b3a1cb439a85b30189000600f800108d2033a000c01f00021d04014802f00361cf4003872f000609bc394885708dd000e011872d000e1cbc0ff80010e82004c39f8599005e1cdc00184bb0e66009c39d8c370a720b641048ae10e2e09f40448728804f001c39781ff00021d04009873f0b32174c5d48625050e1cac28a80268047001c39780130e7e00bc39b800309761ccc0008741076e1c243818ba303661bc41438ba90e75001e00d873d0a8a004c39f802f0e6e00a400184bb0e6600043a08c99000e06242e9872d0e521cec12182710271006e39980010e82000c18f802f0e6e0ea428785330aae004c39f85bd0b3213642e9854b0c4a19f4395802b0e5d004e0178029000612ec399801f005a00043a085ff0b9a11bc133842300261cf42878533003600cc2ad8369093203e41278251023a014c01140338e5e00043a086ed0c52349c2d7872c803700cc3998029005e007c23780130e7a14cc016842304ce173439b80030976)) (q (ReplayFast.packedGroup 4 0x1c343978bdd0e5a09c400885cf0e2e1a0c38c846d0bee16b40978b0701321cd2008c0070e8200043a1800d0e7a000c3888b030e7e367401280010e86003439e80070e82000c3888b030e7e32c41438d9d001e1cec38b86a70bae018c0c7872d076e12ec2a68cfe801f00043a1800d0e7a001c3a080030e222c0c38b8b73001e1cfc2cc8114801f00442e880010e86001c3a0800d0e7a000c3888b0316e60a1c00487290e3211b4007872f031e0b243964013811a1cba008c0070e82000c00087430e222c0c0128b9c801f00043a180070e82003439e853100120234394400d80021d0c006872b000e1d04001871116062dd2006c045000e1d04225884f0e610026003874100061c4458180010e86002c003874100021d0c001871116060044397828b193e1cf429280630012078c006800f0e6e222423140118c02001c3a080030e222c0c000874304ea2dd4395829117ba078408b803b00410026003874100061c4458180010e8600245d3872e8013001c3a080010e86000c3888b030012002e5ba872a80131804003874100021d0c001871116062de430a873d050e015a003c00b0e72001c2208734800f001c58c8728800f36a439680090e5e07f4000800700220052004c01100021d0c003872b0a7e002c6d4872d00121cfc2dc86110e46) (q (ReplayFast.packedGroup 3 0x1cec0008743001a1cf4003874100121ca400187110d2a1c5c35386830e3211b42a785c50e1a1cbc5ee872d0b4609c40fd81630e7e001447f84c9099604bc583809f0032086404c809d0e6a058421480691a05004e0008743001a1cf4003874100121ca400187110d2a1c64366846d00aa1cac386872f17ba21a4396401180021d0c006873d0a62001c3a080090e52000c38c86cd08da004425d80550e5621a43968bdd00250046003874100021d0c00187111606002c0048729000e1d0400187110d2a1c5c34180010e861c343978bdd0e5a07ec0088241003100460048729000e1d04001871100021d0c007873b0d2a) (ReplayFast.packedGroup 0 0xe1d040018711160600043a1800b002612ec0088405001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19945 : (runProg 6 (evenMask 217) (s19945,get4 s19945 0) p19945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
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
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h91 h96 h109 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3973 u14 14) u15 15) u78 78) u79 79)
  have u66 := (R (R (R (R Z3974 u14 14) u15 15) u78 78) u79 79)
  have u3 := (R (R (R (R Z3975 u14 14) u15 15) u78 78) u79 79)
  have u67 := (R (R (R (R Z3976 u14 14) u15 15) u78 78) u79 79)
  have u27 := (R (R (R (R (R Z4736 u14 14) u15 15) u78 78) u79 79) u91 91)
  have u45 := (R (R (R (R (R Z4743 u14 14) u15 15) u78 78) u79 79) u109 109)
  have u50 := (R (R (R (R (R Z4745 u14 14) u15 15) u78 78) u79 79) u114 114)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s19945 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4940 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1268 121),Z6524,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2240,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z365 68),Z5276,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1541 96),Z7238,(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R u46 Z2465 46),Z3563⟩,⟨⟨Z599,Z5798,Z599,Z599⟩,⟨(R u4 Z1837 4),(R (R Z7852 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2748 117),Z3858⟩,⟨⟨(R u53 Z1032 53),Z6226,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2061,(R u121 Z2935 121),(R (R Z4816 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5008 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1326,(R (R Z6628 u64 64) u128 128),Z1326,Z1326⟩,Z2279,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z415 65),Z5375,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1637 96),Z7476,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u50 Z2576 50),Z3620⟩,⟨⟨(R u1 Z814 1),Z5982,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1900 117),(R u117 Z2781 117),Z3882⟩,⟨⟨Z1105,Z6322,Z1105,Z1105⟩,Z2082,(R u57 (R u50 Z2951 50) 57),(R (R Z4850 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5048 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1394,(R (R Z6688 u64 64) u128 128),Z1394,Z1394⟩,(R u46 (R u45 Z2349 45) 46),Z3384⟩,⟨⟨Z482,Z5571,Z482,Z482⟩,⟨Z1706,Z7586,Z1706,Z1706⟩,(R u50 Z2670 50),Z3721⟩,⟨⟨(R u27 Z926 27),Z6058,(R u27 Z926 27),(R u27 Z926 27)⟩,(R Z1975 u110 110),(R u53 Z2822 53),(R (R (R (R Z4749 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1156,Z6382,Z1156,Z1156⟩,Z2151,(R u57 Z3010 57),(R (R Z4874 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z5153,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1496,Z6934,Z1496,Z1496⟩,(R u45 Z2415 45),Z3469⟩,⟨⟨(R u4 Z560 4),Z5722,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1799,(R (R Z7753 u64 64) u128 128),Z1799,Z1799⟩,Z2717,Z3801⟩,⟨⟨(R u4 Z986 4),Z6146,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2026,(R Z2883 u64 64),(R (R Z4773 u14 14) u78 78)⟩,⟨⟨(R u96 Z1210 96),(R (R Z6448 u64 64) u128 128),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2193,(R Z3075 u64 64),(R (R Z4911 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4947 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1288,Z6546,Z1288,Z1288⟩,Z2254,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u68 Z372 68),Z5305,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1564 27),Z7259,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2485,Z3574⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z5816,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,(R u68 Z1853 68),(R u117 Z2752 117),Z3862⟩,⟨⟨(R u117 Z1058 117),Z6238,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2067,(R u121 Z2939 121),(R (R Z4822 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5017 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1336,Z6644,Z1336,Z1336⟩,Z2284,Z3331⟩,⟨⟨(R u65 Z424 65),Z5398,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1644 96),Z7486,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2623,Z3642⟩,⟨⟨Z859,Z6002,Z859,Z859⟩,(R u117 Z1913 117),(R u117 Z2788 117),(R (R (R (R Z4733 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1116,Z6342,Z1116,Z1116⟩,(R u57 (R u45 Z2095 45) 57),(R u57 Z2956 57),(R (R Z4856 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z5061,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R Z1420 u32 32),(R (R Z6710 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u46 (R u45 Z2354 45) 46),Z3413⟩,⟨⟨Z493,Z5671,Z493,Z493⟩,⟨(R Z1734 u2 2),(R (R Z7632 u64 64) u128 128),(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u50 Z2678 50),Z3729⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6090,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z1984,(R u117 Z2836 117),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z1163,(R (R Z6400 u64 64) u128 128),Z1163,Z1163⟩,Z2176,(R u57 (R u27 Z3014 27) 57),(R (R Z4886 u14 14) u78 78)⟩⟩,⟨⟨⟨Z334,Z5176,Z334,Z334⟩,⟨Z1500,(R (R Z7021 u64 64) u128 128),Z1500,Z1500⟩,Z2435,Z3489⟩,⟨⟨(R u4 Z566 4),Z5752,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1815 u67 67),Z7774,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u53 Z2729 53),Z3823⟩,⟨⟨(R u68 Z999 68),(R (R Z6166 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2030,Z2908,(R (R Z4780 u14 14) u78 78)⟩,⟨⟨(R u96 Z1219 96),Z6470,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2204,Z3088,(R (R Z4918 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4968 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1302,Z6578,Z1302,Z1302⟩,Z2268,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u68 Z379 68),Z5336,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1581 96),(R (R Z7361 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R Z2501 u110 110) u128 128),Z3582⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5868,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,(R u68 Z1860 68),(R u53 Z2756 53),Z3873⟩,⟨⟨(R u117 Z1069 117),Z6254,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2072,(R u121 Z2943 121),(R (R Z4840 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5025 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1340,Z6654,Z1340,Z1340⟩,Z2290,Z3355⟩,⟨⟨(R u65 Z431 65),Z5410,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z7530 u64 64) u128 128),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2649,Z3683⟩,⟨⟨(R Z885 u2 2),Z6022,(R Z885 u2 2),(R Z885 u2 2)⟩,(R u46 Z1942 46),(R u53 Z2808 53),(R (R (R (R Z4739 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1125,Z6354,Z1125,Z1125⟩,(R u121 Z2123 121),(R u121 Z2978 121),(R (R Z4863 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z5103,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1435,(R (R Z6805 u64 64) u128 128),Z1435,Z1435⟩,(R u46 Z2365 46),Z3420⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z5701,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7677 u64 64) u128 128),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z2700,Z3776⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z6102,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2007,(R u117 Z2846 117),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨Z1177,Z6414,Z1177,Z1177⟩,(R Z2184 u110 110),(R u121 Z3028 121),(R (R Z4896 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5192,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1518,Z7090,Z1518,Z1518⟩,(R (R Z2450 u79 79) u109 109),Z3505⟩,⟨⟨(R u68 Z581 68),Z5779,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1822 4),(R (R Z7822 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2739 117),Z3829⟩,⟨⟨(R u68 Z1008 68),Z6178,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2052,(R u57 Z2918 57),(R (R Z4790 u14 14) u78 78)⟩,⟨⟨Z1224,(R (R Z6490 u64 64) u128 128),Z1224,Z1224⟩,Z2222,(R Z3099 u128 128),(R (R Z4927 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z4978 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1313,Z6602,Z1313,Z1313⟩,Z2272,(R Z3237 u61 61)⟩,⟨⟨(R u1 Z392 1),Z5359,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z7433 u64 64) u128 128),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R (R Z2506 u110 110) u128 128),Z3593⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5966,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,Z1871,(R u53 (R u50 Z2760 50) 53),Z3877⟩,⟨⟨Z1090,Z6286,Z1090,Z1090⟩,Z2078,(R u57 Z2947 57),(R (R Z4846 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5038 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u27 Z1358 27),(R (R Z6672 u64 64) u128 128),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2294,Z3375⟩,⟨⟨(R (R Z462 u2 2) u14 14),Z5528,(R (R Z462 u2 2) u14 14),(R (R Z462 u2 2) u14 14)⟩,⟨(R u65 Z1689 65),(R (R Z7565 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2665,Z3692⟩,⟨⟨(R (R Z914 u66 66) u114 114),Z6034,(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,(R Z1971 u110 110),(R u53 Z2818 53),(R (R (R (R Z4744 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1129,Z6366,Z1129,Z1129⟩,Z2140,(R u57 Z3000 57),(R (R Z4869 u14 14) u78 78)⟩⟩,⟨⟨⟨Z281,Z5136,Z281,Z281⟩,⟨Z1450,(R (R Z6847 u64 64) u128 128),Z1450,Z1450⟩,(R u45 Z2404 45),Z3427⟩,⟨⟨(R u4 Z551 4),Z5707,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1782,(R (R Z7722 u64 64) u128 128),Z1782,Z1782⟩,(R Z2713 u114 114),Z3786⟩,⟨⟨(R u4 Z978 4),Z6118,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2012,Z2878,(R (R Z4765 u14 14) u78 78)⟩,⟨⟨Z1182,Z6430,Z1182,Z1182⟩,(R Z2188 u110 110),Z3052,(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z5228,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1533,(R (R Z7171 u64 64) u128 128),Z1533,Z1533⟩,Z2454,Z3539⟩,⟨⟨(R u68 Z589 68),Z5784,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1831 4),(R (R Z7841 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2743 117),Z3837⟩,⟨⟨(R u68 Z1015 68),Z6210,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2057,(R u121 Z2931 121),(R (R Z4796 u14 14) u78 78)⟩,⟨⟨Z1235,Z6506,Z1235,Z1235⟩,Z2236,(R Z3103 u128 128),(R (R Z4934 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4941 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1270 121),Z6526,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2241,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u68 Z366 68),Z5283,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1544,Z7242,Z1544,Z1544⟩,(R u46 Z2467 46),Z3566⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5800,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,(R u4 Z1838 4),(R u117 Z2749 117),Z3859⟩,⟨⟨(R u53 Z1038 53),(R (R Z6230 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2064,(R u121 Z2936 121),(R (R Z4817 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5009 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1328,Z6630,Z1328,Z1328⟩,Z2280,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z418 65),Z5378,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1638 96),(R (R Z7478 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u50 (R Z2581 u49 49) 50),Z3633⟩,⟨⟨(R u65 Z840 65),Z5986,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u117 Z1903 117),(R u117 Z2782 117),Z3883⟩,⟨⟨Z1113,Z6326,Z1113,Z1113⟩,Z2083,(R u57 Z2953 57),(R (R Z4852 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5049 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u27 Z1398 27),Z6702,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u46 (R u45 Z2350 45) 46),Z3386⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z5586,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨Z1712,(R (R Z7596 u64 64) u128 128),Z1712,Z1712⟩,Z2671,Z3725⟩,⟨⟨(R u27 Z935 27),Z6074,(R u27 Z935 27),(R u27 Z935 27)⟩,(R Z1976 u110 110),(R u117 Z2833 117),(R (R (R (R Z4750 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1158,Z6390,Z1158,Z1158⟩,(R u46 Z2154 46),(R u57 Z3011 57),(R (R Z4875 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z5155,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1497,Z6940,Z1497,Z1497⟩,Z2418,Z3470⟩,⟨⟨(R u4 Z561 4),Z5723,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1808,(R (R Z7758 u64 64) u128 128),Z1808,Z1808⟩,(R Z2718 u114 114),Z3803⟩,⟨⟨(R u4 Z987 4),Z6150,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2027,Z2904,(R (R Z4775 u14 14) u78 78)⟩,⟨⟨Z1212,Z6450,Z1212,Z1212⟩,Z2194,(R Z3078 u64 64),(R (R Z4914 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4948 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1290,Z6550,Z1290,Z1290⟩,Z2264,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u68 Z373 68),Z5312,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u27 Z1566 27),(R (R Z7282 u64 64) u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2487,Z3575⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5843,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u68 Z1854 68),Z2753,Z3864⟩,⟨⟨(R u117 Z1059 117),Z6242,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2068,(R u121 Z2940 121),(R (R Z4825 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5018 u15 15) u79 79),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1337,Z6646,Z1337,Z1337⟩,Z2285,Z3341⟩,⟨⟨(R u65 Z427 65),Z5401,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1646 96),(R (R Z7487 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2634 u49 49),Z3647⟩,⟨⟨Z864,Z6006,Z864,Z864⟩,Z1924,(R u117 Z2789 117),(R (R (R (R Z4734 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1118,(R (R Z6346 u64 64) u128 128),Z1118,Z1118⟩,(R u121 Z2112 121),(R u121 Z2973 121),(R (R Z4857 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z5063,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u96 Z1431 96),Z6716,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u46 (R u45 Z2356 45) 46),Z3415⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5691,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1743,Z7641,Z1743,Z1743⟩,(R u50 Z2679 50),Z3738⟩,⟨⟨(R Z966 u67 67),Z6094,(R Z966 u67 67),(R Z966 u67 67)⟩,Z1986,(R u117 Z2843 117),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨Z1165,Z6402,Z1165,Z1165⟩,Z2177,(R u57 (R u27 Z3015 27) 57),(R (R Z4887 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5185,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1505,(R (R Z7026 u64 64) u128 128),Z1505,Z1505⟩,Z2444,Z3491⟩,⟨⟨(R u68 Z574 68),Z5757,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1816 u67 67),(R (R Z7775 u64 64) u128 128),(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),Z3826⟩,⟨⟨(R u68 Z1002 68),(R (R Z6168 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2033,(R Z2909 u128 128),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨Z1221,Z6474,Z1221,Z1221⟩,Z2207,Z3092,(R (R Z4919 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z4972 u15 15) u79 79),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1305,Z6582,Z1305,Z1305⟩,Z2269,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z384,Z5338,Z384,Z384⟩,⟨(R u96 Z1583 96),(R (R Z7387 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R (R Z2503 u110 110) u128 128),Z3583⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z5954,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,(R u68 Z1862 68),(R u53 Z2757 53),Z3874⟩,⟨⟨Z1076,Z6266,Z1076,Z1076⟩,Z2073,(R u121 Z2944 121),(R (R Z4842 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5027 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u27 Z1346 27),Z6662,(R u27 Z1346 27),(R u27 Z1346 27)⟩,Z2291,Z3359⟩,⟨⟨Z436,Z5412,Z436,Z436⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z7538 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2658,Z3689⟩,⟨⟨Z895,(R (R Z6026 u64 64) u128 128),Z895,Z895⟩,Z1954,(R u53 Z2809 53),(R (R (R (R Z4740 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1126,Z6358,Z1126,Z1126⟩,(R u121 Z2125 121),(R u121 Z2979 121),(R (R Z4864 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z5105,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R u96 Z1438 96),Z6821,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2401,Z3422⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z5702,(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7686 u64 64) u128 128),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z2701,Z3778⟩,⟨⟨Z970,Z6106,Z970,Z970⟩,Z2008,(R u117 Z2847 117),(R (R Z4761 u14 14) u78 78)⟩,⟨⟨Z1178,Z6418,Z1178,Z1178⟩,(R Z2185 u110 110),(R u121 Z3036 121),(R (R Z4898 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5196,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1527 96),(R (R Z7117 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R (R Z2451 u79 79) u109 109),Z3530⟩,⟨⟨(R u68 Z583 68),Z5780,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1825 4),(R (R Z7831 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2740 117),Z3830⟩,⟨⟨(R u68 Z1010 68),Z6182,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2053,(R u57 Z2922 57),(R (R Z4792 u14 14) u78 78)⟩,⟨⟨(R u96 Z1226 96),(R (R Z6492 u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2224,(R Z3100 u128 128),(R (R Z4930 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R Z4998 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1317,Z6606,Z1317,Z1317⟩,Z2274,Z3256⟩,⟨⟨(R u1 Z395 1),Z5362,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1633 96),(R (R Z7443 u64 64) u128 128),(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3594⟩,⟨⟨(R u96 Z803 96),Z5970,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u53 Z1874 53),(R u53 Z2761 53),Z3879⟩,⟨⟨Z1093,(R (R Z6290 u64 64) u128 128),Z1093,Z1093⟩,Z2079,(R u57 (R u50 Z2948 50) 57),(R (R Z4847 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5040 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u27 Z1363 27),Z6678,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u46 (R u45 Z2299 45) 46),Z3376⟩,⟨⟨(R (R Z466 u2 2) u14 14),Z5531,(R (R Z466 u2 2) u14 14),(R (R Z466 u2 2) u14 14)⟩,⟨(R u65 Z1694 65),Z7567,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2666,Z3694⟩,⟨⟨(R (R Z915 u66 66) u114 114),Z6038,(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,(R Z1972 u110 110),(R u53 Z2819 53),(R (R (R (R Z4746 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1135,Z6368,Z1135,Z1135⟩,Z2145,(R u57 Z3001 57),(R (R Z4871 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z5137,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨(R Z1469 u61 61),(R (R Z6873 u64 64) u128 128),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2409,Z3428⟩,⟨⟨(R u4 Z554 4),Z5715,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1787 u3 3),(R (R Z7726 u64 64) u128 128),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R Z2714 u114 114),Z3787⟩,⟨⟨(R u4 Z980 4),Z6126,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2014,(R Z2880 u64 64),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z1186,Z6438,Z1186,Z1186⟩,Z2189,Z3072,(R (R Z4905 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z352 4),Z5233,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1535,(R (R Z7172 u64 64) u128 128),Z1535,Z1535⟩,(R u46 Z2455 46),Z3540⟩,⟨⟨(R u68 Z590 68),Z5785,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1833 4),(R (R Z7842 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2744 117),Z3839⟩,⟨⟨(R u68 Z1016 68),Z6214,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2058,(R u121 Z2932 121),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),Z6510,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2237,(R Z3104 u128 128),(R (R Z4935 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4942 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1271 121),(R (R Z6530 u64 64) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2242,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u68 Z367 68),Z5296,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1551 u78 78),(R (R Z7247 u64 64) u128 128),(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R u46 Z2469 46),Z3568⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z5801,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,(R u68 Z1848 68),(R u117 Z2750 117),Z3860⟩,⟨⟨(R u117 Z1053 117),(R (R Z6232 u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2065,(R u121 Z2937 121),(R (R Z4819 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5010 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1331,Z6634,Z1331,Z1331⟩,Z2281,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z421 65),Z5380,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1640 96),Z7480,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u50 (R Z2582 u49 49) 50),Z3635⟩,⟨⟨(R u65 Z849 65),Z5990,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u117 Z1907 117),(R u117 Z2783 117),Z3884⟩,⟨⟨Z1114,Z6330,Z1114,Z1114⟩,(R u57 Z2086 57),(R u57 (R u50 Z2954 50) 57),(R (R Z4854 u14 14) u78 78)⟩⟩,⟨⟨⟨Z225,(R (R Z5052 u15 15) u79 79),Z225,Z225⟩,⟨(R u27 Z1403 27),(R (R Z6706 u64 64) u128 128),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u46 (R u45 Z2351 45) 46),Z3390⟩,⟨⟨(R (R Z488 u66 66) u78 78),Z5665,(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,⟨(R u50 Z1726 50),Z7599,(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z2675,Z3726⟩,⟨⟨(R Z940 u3 3),Z6078,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1977,(R u117 Z2834 117),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨Z1160,Z6394,Z1160,Z1160⟩,Z2164,(R u57 (R u27 Z3012 27) 57),(R (R Z4884 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z330 u67 67),Z5156,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1498,Z6976,Z1498,Z1498⟩,Z2432,Z3471⟩,⟨⟨(R u4 Z563 4),Z5724,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1813 u67 67),(R (R Z7762 u64 64) u128 128),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u53 Z2721 53),Z3805⟩,⟨⟨(R u4 Z989 4),Z6158,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2028,(R Z2906 u128 128),(R (R Z4777 u14 14) u78 78)⟩,⟨⟨(R u96 Z1217 96),Z6458,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2196,Z3086,(R (R Z4916 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4950 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1299,Z6562,Z1299,Z1299⟩,Z2266,(R Z3209 u110 110)⟩,⟨⟨(R u68 Z377 68),Z5328,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1568,(R (R Z7291 u64 64) u128 128),Z1568,Z1568⟩,Z2489,Z3577⟩,⟨⟨Z758,Z5845,Z758,Z758⟩,(R u68 Z1857 68),(R u53 (R u50 Z2754 50) 53),Z3866⟩,⟨⟨(R u117 Z1064 117),Z6246,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2070,(R u121 Z2941 121),(R (R Z4838 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z5022 u15 15) u79 79),Z175,Z175⟩,⟨Z1338,(R (R Z6650 u64 64) u128 128),Z1338,Z1338⟩,Z2287,Z3352⟩,⟨⟨(R u65 Z428 65),Z5408,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1649 96),(R (R Z7488 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2635 u49 49),Z3651⟩,⟨⟨(R u50 Z879 50),Z6010,(R u50 Z879 50),(R u50 Z879 50)⟩,(R u46 Z1935 46),Z2806,(R (R (R (R Z4735 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1123,(R (R Z6348 u64 64) u128 128),Z1123,Z1123⟩,(R u121 Z2117 121),(R u121 Z2975 121),(R (R Z4859 u14 14) u78 78)⟩⟩,⟨⟨⟨Z258,Z5076,Z258,Z258⟩,⟨(R u96 Z1432 96),Z6719,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u46 Z2359 46),Z3417⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z5698,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨Z1749,(R (R Z7651 u64 64) u128 128),Z1749,Z1749⟩,(R u50 Z2680 50),Z3756⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R Z6098 u64 64) u128 128),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z1995,(R u117 Z2844 117),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z1172,Z6406,Z1172,Z1172⟩,Z2178,(R u121 Z3026 121),(R (R Z4894 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5189,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1507,(R (R Z7035 u64 64) u128 128),Z1507,Z1507⟩,(R Z2448 u109 109),Z3493⟩,⟨⟨(R u68 Z577 68),Z5759,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1817 u67 67),(R (R Z7795 u64 64) u128 128),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u117 Z2737 117),Z3827⟩,⟨⟨(R u68 Z1004 68),Z6170,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2038,(R Z2910 u128 128),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨(R u96 Z1222 96),Z6482,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2210,Z3093,(R (R Z4923 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z4975 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1310,Z6594,Z1310,Z1310⟩,Z2270,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z387,Z5353,Z387,Z387⟩,⟨(R u96 Z1588 96),(R (R Z7397 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R (R Z2504 u110 110) u128 128),Z3589⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z5958,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,(R u68 Z1863 68),(R u53 (R u50 Z2758 50) 53),Z3875⟩,⟨⟨Z1087,Z6270,Z1087,Z1087⟩,Z2076,(R u121 Z2945 121),(R (R Z4844 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5028 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u27 Z1347 27),Z6666,(R u27 Z1347 27),(R u27 Z1347 27)⟩,Z2292,Z3372⟩,⟨⟨Z440,Z5417,Z440,Z440⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7545 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2660,Z3690⟩,⟨⟨(R Z911 u66 66),(R (R Z6028 u64 64) u128 128),(R Z911 u66 66),(R Z911 u66 66)⟩,Z1963,(R u53 Z2810 53),(R (R (R (R Z4741 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1127,Z6362,Z1127,Z1127⟩,Z2136,(R u121 Z2982 121),(R (R Z4866 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z5113,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R u96 Z1439 96),Z6823,(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u45 Z2402 45),Z3424⟩,⟨⟨Z546,Z5704,Z546,Z546⟩,⟨(R (R Z1764 u66 66) u114 114),Z7690,(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,Z2709,Z3780⟩,⟨⟨(R u4 Z973 4),Z6110,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2009,(R u117 Z2848 117),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨Z1179,Z6422,Z1179,Z1179⟩,Z2186,(R u121 Z3037 121),(R (R Z4900 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z5198,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1528 96),Z7137,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R Z2452 u79 79),Z3536⟩,⟨⟨(R u68 Z586 68),Z5781,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1827 4),(R (R Z7832 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2741 117),Z3833⟩,⟨⟨(R u68 Z1012 68),Z6190,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2055,(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R Z4794 u14 14) u78 78)⟩,⟨⟨(R u96 Z1228 96),Z6494,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2233,(R Z3101 u128 128),(R (R Z4932 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5000 u15 15) u79 79),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1320,Z6622,Z1320,Z1320⟩,Z2276,Z3257⟩,⟨⟨(R u1 Z396 1),Z5368,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1634 96),(R (R Z7452 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3596⟩,⟨⟨(R u96 Z804 96),Z5974,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u53 (R u45 Z1879 45) 53),(R u53 Z2762 53),Z3880⟩,⟨⟨Z1098,Z6306,Z1098,Z1098⟩,Z2080,(R u57 Z2949 57),(R (R Z4848 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5041 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u27 Z1364 27),Z6682,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u46 (R u45 Z2302 45) 46),Z3380⟩,⟨⟨Z470,Z5547,Z470,Z470⟩,⟨(R u65 Z1698 65),Z7576,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u50 Z2667 50),Z3696⟩,⟨⟨(R (R Z916 u66 66) u114 114),Z6046,(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,Z1973,(R u53 Z2820 53),(R (R (R (R Z4747 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1146,Z6374,Z1146,Z1146⟩,(R u46 Z2147 46),(R u57 Z3002 57),(R (R Z4872 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z5139,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R Z1473 u61 61),(R (R Z6883 u64 64) u128 128),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u45 Z2412 45),Z3430⟩,⟨⟨(R u4 Z555 4),Z5718,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1788 u3 3),(R (R Z7731 u64 64) u128 128),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z2715 u114 114),Z3789⟩,⟨⟨(R u4 Z982 4),Z6130,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2024,(R Z2881 u64 64),(R (R Z4767 u14 14) u78 78)⟩,⟨⟨(R Z1203 u32 32),Z6440,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2190,(R Z3073 u64 64),(R (R Z4907 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z353 4),Z5266,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1537 96),Z7186,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u46 Z2456 46),Z3546⟩,⟨⟨(R u68 Z592 68),Z5787,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1834 4),(R (R Z7847 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2745 117),Z3841⟩,⟨⟨Z1018,Z6222,Z1018,Z1018⟩,Z2059,(R u121 Z2933 121),(R (R Z4798 u14 14) u78 78)⟩,⟨⟨(R u57 Z1242 57),Z6514,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2238,(R u121 (R u117 Z3136 117) 121),(R (R Z4936 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4945 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1282 u91 91),(R (R Z6532 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2245,(R Z3206 u128 128)⟩,⟨⟨(R u68 Z371 68),Z5297,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1553,(R (R Z7256 u64 64) u128 128),Z1553,Z1553⟩,Z2472,Z3570⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z5814,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,(R u68 Z1851 68),(R u117 Z2751 117),Z3861⟩,⟨⟨(R u117 Z1056 117),Z6234,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2066,(R u121 Z2938 121),(R (R Z4821 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5011 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1335,Z6642,Z1335,Z1335⟩,Z2282,Z3263⟩,⟨⟨(R u65 Z422 65),Z5381,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1643 96),(R (R Z7482 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u50 (R Z2585 u49 49) 50),Z3641⟩,⟨⟨(R u65 Z851 65),Z5994,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u117 Z1909 117),(R u117 Z2787 117),Z3886⟩,⟨⟨Z1115,Z6338,Z1115,Z1115⟩,(R u57 (R u45 Z2089 45) 57),(R u57 (R u50 Z2955 50) 57),(R (R Z4855 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z5054 u15 15) u79 79),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u27 Z1404 27),(R (R Z6708 u64 64) u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u46 (R u45 Z2353 45) 46),Z3412⟩,⟨⟨(R (R Z492 u66 66) u78 78),Z5670,(R (R Z492 u66 66) u78 78),(R (R Z492 u66 66) u78 78)⟩,⟨(R u50 Z1729 50),(R (R Z7631 u64 64) u128 128),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u50 Z2677 50),Z3727⟩,⟨⟨Z950,Z6082,Z950,Z950⟩,Z1982,(R u117 Z2835 117),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨Z1161,(R (R Z6398 u64 64) u128 128),Z1161,Z1161⟩,Z2166,(R u57 Z3013 57),(R (R Z4885 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),Z5161,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨Z1499,(R (R Z6981 u64 64) u128 128),Z1499,Z1499⟩,Z2433,Z3472⟩,⟨⟨(R u4 Z564 4),Z5737,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1814 u67 67),Z7771,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u53 Z2725 53),Z3806⟩,⟨⟨(R u4 Z990 4),Z6162,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2029,(R Z2907 u128 128),(R (R Z4779 u14 14) u78 78)⟩,⟨⟨Z1218,Z6466,Z1218,Z1218⟩,Z2198,Z3087,(R (R Z4917 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4967 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1300,Z6574,Z1300,Z1300⟩,Z2267,Z3211⟩,⟨⟨(R u68 Z378 68),Z5330,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1571 27),Z7305,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2498,Z3579⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z5852,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,(R u68 Z1859 68),(R u53 Z2755 53),Z3868⟩,⟨⟨(R u117 Z1067 117),Z6250,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2071,(R u121 Z2942 121),(R (R Z4839 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5024 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1339,(R (R Z6652 u64 64) u128 128),Z1339,Z1339⟩,Z2289,Z3353⟩,⟨⟨(R u65 Z430 65),Z5409,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z7511 u64 64) u128 128),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R Z2639 u49 49),Z3682⟩,⟨⟨(R u50 Z882 50),Z6018,(R u50 Z882 50),(R u50 Z882 50)⟩,(R u46 Z1939 46),(R u53 Z2807 53),(R (R (R (R Z4737 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1124,Z6350,Z1124,Z1124⟩,(R u121 Z2119 121),(R u121 Z2976 121),(R (R Z4861 u14 14) u78 78)⟩⟩,⟨⟨⟨Z264,Z5078,Z264,Z264⟩,⟨(R u96 Z1433 96),Z6781,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u46 Z2360 46),Z3418⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z5699,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7661,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z2697,Z3775⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R (R Z6100 u64 64) u128 128),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z1998,(R u117 Z2845 117),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨Z1176,Z6410,Z1176,Z1176⟩,(R Z2183 u110 110),(R u121 Z3027 121),(R (R Z4895 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5191,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1509,(R (R Z7036 u64 64) u128 128),Z1509,Z1509⟩,(R (R Z2449 u79 79) u109 109),Z3501⟩,⟨⟨(R u68 Z580 68),Z5772,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1818,(R (R Z7817 u64 64) u128 128),Z1818,Z1818⟩,(R u117 Z2738 117),Z3828⟩,⟨⟨(R u68 Z1006 68),Z6174,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2044,(R Z2911 u128 128),(R (R Z4789 u14 14) u78 78)⟩,⟨⟨(R u96 Z1223 96),Z6486,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2220,Z3098,(R (R Z4925 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z4977 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1311,(R (R Z6600 u64 64) u128 128),Z1311,Z1311⟩,Z2271,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z389 1),Z5356,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1594,Z7428,Z1594,Z1594⟩,(R Z2505 u128 128),Z3591⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5962,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u68 Z1864 68),(R u53 (R u50 Z2759 50) 53),Z3876⟩,⟨⟨Z1088,Z6274,Z1088,Z1088⟩,Z2077,Z2946,(R (R Z4845 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5037 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u27 Z1349 27),(R (R Z6670 u64 64) u128 128),(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2293,Z3373⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z5522,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u1 Z1663 1),(R (R Z7556 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2661,Z3691⟩,⟨⟨(R (R Z913 u66 66) u114 114),Z6030,(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,Z1966,(R u53 Z2817 53),(R (R (R (R Z4742 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1128,Z6364,Z1128,Z1128⟩,Z2138,Z2999,(R (R Z4867 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z5129,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1447,(R (R Z6828 u64 64) u128 128),Z1447,Z1447⟩,(R u45 Z2403 45),Z3425⟩,⟨⟨(R u4 Z548 4),Z5706,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1765,Z7699,Z1765,Z1765⟩,Z2710,Z3784⟩,⟨⟨(R u4 Z976 4),Z6114,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2010,Z2859,(R (R Z4764 u14 14) u78 78)⟩,⟨⟨Z1180,Z6426,Z1180,Z1180⟩,(R Z2187 u110 110),(R u121 Z3039 121),(R (R Z4903 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5223,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1530 96),(R (R Z7162 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R (R Z2453 u79 79) u109 109),Z3538⟩,⟨⟨(R u68 Z587 68),Z5783,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1828 4),Z7840,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2742 117),Z3835⟩,⟨⟨(R u68 Z1013 68),Z6206,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2056,(R u121 Z2930 121),(R (R Z4795 u14 14) u78 78)⟩,⟨⟨Z1231,Z6498,Z1231,Z1231⟩,Z2234,Z3102,(R (R Z4933 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z5005 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1325,(R (R Z6626 u64 64) u128 128),Z1325,Z1325⟩,Z2278,(R Z3258 u128 128)⟩,⟨⟨(R u1 Z398 1),Z5371,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1635 96),Z7474,(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3613⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5978,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,(R u53 (R u45 Z1885 45) 53),(R u53 Z2763 53),Z3881⟩,⟨⟨Z1103,Z6318,Z1103,Z1103⟩,Z2081,(R u57 Z2950 57),(R (R Z4849 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5047 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u27 Z1367 27),(R (R Z6686 u64 64) u128 128),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R (R u45 Z2321 45) u61 61),Z3382⟩,⟨⟨Z476,Z5570,Z476,Z476⟩,⟨(R u65 Z1700 65),Z7582,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u50 Z2668 50),Z3719⟩,⟨⟨Z917,Z6050,Z917,Z917⟩,(R Z1974 u110 110),(R u53 Z2821 53),(R (R (R (R Z4748 u14 14) u15 15) u78 78) u79 79)⟩,⟨⟨Z1151,Z6378,Z1151,Z1151⟩,(R u46 Z2149 46),(R u57 (R u27 Z3003 27) 57),(R (R Z4873 u14 14) u78 78)⟩⟩,⟨⟨⟨Z317,Z5146,Z317,Z317⟩,⟨Z1495,(R (R Z6916 u64 64) u128 128),Z1495,Z1495⟩,(R u45 Z2413 45),Z3443⟩,⟨⟨(R u4 Z557 4),Z5720,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1789 u3 3),(R (R Z7732 u64 64) u128 128),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R Z2716 u114 114),Z3792⟩,⟨⟨(R u4 Z984 4),Z6142,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2025,Z2882,(R (R Z4772 u14 14) u78 78)⟩,⟨⟨(R Z1208 u32 32),Z6442,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2191,(R Z3074 u64 64),(R (R Z4910 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z361 68),Z5275,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1539 96),Z7221,(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u46 Z2458 46),Z3550⟩,⟨⟨Z595,Z5788,Z595,Z595⟩,⟨(R u4 Z1836 4),(R (R Z7848 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2747 117),Z3854⟩,⟨⟨(R u53 Z1027 53),Z6224,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2060,(R u121 Z2934 121),(R (R Z4814 u14 14) u78 78)⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),Z6522,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2239,(R u121 (R u117 Z3142 117) 121),(R (R Z4938 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19945 ok19945)
